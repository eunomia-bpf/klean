"""Exercise declarative Linux fixtures using the generic extractor and solver."""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parent
ROOT = PACKAGE.parents[1]
sys.path.insert(0, str(PACKAGE / "scripts"))
sys.path.insert(0, str(PACKAGE))
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))

import compare
import verify
from cross_config import profiles
import extract as llvm_extract


def check_sequence(directory):
    root = directory / "fresh"
    profs = verify.PROFILES
    with patch.object(verify, "run") as run, patch.object(verify, "check_source"):
        builds = verify.build_profiles(root, profs, 2)
        for index, (name, build) in enumerate(zip(profs, builds, strict=True)):
            assert build == (root / "linux", root / "build", name)
            commands = [call.args for call in run.call_args_list]
            fetches = [cmd for cmd in commands if "fetch" in cmd]
            if index == 0:
                assert len(fetches) == 1 and fetches[0][-1] == verify.PIN["commit"]
            else:
                assert not fetches
            targets = [cmd[-1] for cmd in commands if cmd[0] == "make"]
            assert targets == (["mrproper"] if index else []) + [
                "tinyconfig", "olddefconfig", "bzImage"
            ]
            run.reset_mock()


def check_profiles(directory):
    header = directory / "include/generated/autoconf.h"
    header.parent.mkdir(parents=True)
    config = directory / ".config"
    for profile in compare.ORDER:
        options = {}
        for path in verify.profile_fragments(profile):
            options.update(verify.settings(path))
        if profile != "bpf-seccomp-net":
            options.pop("CONFIG_SECCOMP_FILTER", None)
        options.setdefault("CONFIG_BPF", "y")
        options.setdefault("CONFIG_NR_CPUS", "1" if options.get("CONFIG_SMP") == "n" else "2")
        options = {k: v for k, v in options.items() if v != "n"}
        config.write_text("".join(f"{k}={v}\n" for k, v in options.items()))
        header.write_text("".join(f"#define {k} {1 if v == 'y' else v}\n"
                                  for k, v in options.items()))
        assert verify.check_config(directory, profile)["profile"] == profile
        selected = profiles.selectors(options)
        assert isinstance(selected, dict)


def check_pillars(directory):
    directory.mkdir(parents=True, exist_ok=True)
    spec = tomllib.loads((HERE / "pillars.toml").read_text())

    def calls(fn):
        return [i for _, block in fn["blocks"] for i in block if i["op"] == "call"]

    for broken in (False, True):
        flags = ["-DBROKEN"] if broken else []
        cmd = ["clang", "-O1", *flags, "-c", str(HERE / "pillars.c")]
        obj = directory / "fixture.ko"
        subprocess.run([*cmd, "-o", obj], check=True)
        sections = subprocess.check_output(["readelf", "-SW", obj], text=True)
        assert ".init.text" in sections and ".exit.text" in sections
        text = subprocess.check_output([*cmd, "-S", "-emit-llvm", "-o", "-"], text=True)
        fns = {fn["name"]: fn for fn in llvm_extract.iter_functions(text)}
        module = spec["module"]
        init, exit_fn = (fns[n] for n in module["init_exit_pair"])
        register, = calls(init)
        assert register["callee"] == module["acquire"] and register["args"] == ["@device"]
        paired = [(c["callee"], c["args"]) for c in calls(exit_fn)] == [
            (module["release"], register["args"])]
        assert paired == (not broken)

        old, new = (fns[n] for n in spec["livepatch"]["pair"])
        assert (old["ptypes"], old["ret"]) == (new["ptypes"], new["ret"])
        same = llvm_extract.canon_fn(old) == llvm_extract.canon_fn(new)
        assert same == (not broken)

        kfunc = spec["kfunc"]
        take, drop = calls(fns[kfunc["caller"]])
        assert (take["callee"], drop["callee"]) == (kfunc["acquire"], kfunc["release"])
        assert (drop["args"] == [take["result"]]) == (not broken)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true", help="Unused compatibility flag")
    ap.parse_args(argv)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        check_sequence(root / "seq")
        check_profiles(root / "prof")
        check_pillars(root / "pillars")
    print("linux declarative smoke ok")


if __name__ == "__main__":
    main()
