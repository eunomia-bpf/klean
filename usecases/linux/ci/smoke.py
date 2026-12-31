"""Exercise two configurations using just Clang, Python and optionally Lean."""

import argparse
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
import compare
import verify


def check_sequence(directory):
    # Dry-run the build commands without a kernel checkout or network access.
    root = directory / "fresh"
    profiles = list(verify.PIN["fragments"])
    with patch.object(verify, "run") as run, patch.object(verify, "check_source"):
        builds = verify.build_profiles(root, profiles, 2)
        for index, (name, build) in enumerate(zip(profiles, builds, strict=True)):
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
            merge = root / "linux/scripts/kconfig/merge_config.sh"
            assert (merge, "-m", ".config", *verify.profile_fragments(name)) in commands
            assert commands[-1][-2:] == ("-d", root / "build")
            run.reset_mock()
        with unittest.TestCase().assertRaisesRegex(ValueError, "new directory"):
            next(verify.build_profiles(root, profiles, 2))
        run.assert_not_called()


def check_profiles(directory):
    header = directory / "include/generated/autoconf.h"
    header.parent.mkdir(parents=True)
    config = directory / ".config"
    checks = unittest.TestCase()
    for profile in verify.PIN["fragments"]:
        options = {}
        for path in verify.profile_fragments(profile):
            options.update(verify.settings(path))
        if profile != "bpf-seccomp-net":
            del options["CONFIG_SECCOMP_FILTER"]
        options = {k: v for k, v in options.items() if v != "n"}
        config.write_text("".join(f"{k}={v}\n" for k, v in options.items())
                          + 'CONFIG_TEST=m\nCONFIG_LABEL="test build"\nCONFIG_SIZE=10\n')
        header.write_text("".join(f"#define {k} {1 if v == 'y' else v}\n"
                                  for k, v in options.items())
                          + '#define CONFIG_TEST_MODULE 1\n#define CONFIG_LABEL "test build"\n'
                          + '#define CONFIG_SIZE 10\n')
        assert verify.check_config(directory, profile)["profile"] == profile
        if profile == "minimal-boot":
            with checks.assertRaisesRegex(ValueError, "CONFIG_NET"):
                verify.check_config(directory, "bpf-seccomp-net")
    assert verify.check_config(directory, None)["profile"] is None
    config.write_text(config.read_text().replace("CONFIG_TEST=m", "CONFIG_TEST=y"))
    with checks.assertRaisesRegex(ValueError, "CONFIG_TEST"):
        verify.check_config(directory, None)


def check_sample(directory):
    # Both runs use the same input and command, changing only the generated header.
    fixture = HERE / "locking.c"
    cmd = ["clang", "-O1", "-Iinclude", "-include", "generated/autoconf.h",
           "-c", "-o", "fixture.o", str(fixture)]
    entry = dict(directory=str(directory), file=str(fixture), command=shlex.join(cmd))
    checks = unittest.TestCase()
    with patch.object(compare, "SOURCES", (fixture.name,)):
        with checks.assertRaisesRegex(ValueError, "missing compilation"):
            compare.sample([], HERE, directory, directory)
        with checks.assertRaisesRegex(ValueError, "expected one"):
            compare.sample([entry, entry], HERE, directory, directory)
        versions = []
        for index, header in enumerate(("", "#define CONFIG_LOCK_TESTS 1\n")):
            work = directory / f"sample-{index}"
            generated = work / "include/generated"
            generated.mkdir(parents=True)
            (generated / "autoconf.h").write_text(header)
            entries = compare.sample([entry], HERE, directory, work)
            hashes = {}
            result = verify.analyze(HERE, directory, work, 1, entries=entries, hashes=hashes)
            assert result["flow"]["suspects"] == 2 * index
            assert result["jobs"] == 1 and set(result["seconds"]) == {"extract", "flow"}
            versions.append(hashes)
        assert compare.delta(*versions) == dict(added=2, removed=0, changed=0)
        assert compare.delta({"x": 0, "y": 1}, {"x": 2}) == dict(added=0, removed=1, changed=1)


def check(directory, lean):
    fixture = HERE / "locking.c"
    db = []
    for name, flags in (
        ("normal", ["-Wp,-MMD,fixture.d", "-UCONFIG_LOCK_TESTS"]),
        ("extra", ["-MMD", "-MF", "fixture.d", "-DCONFIG_LOCK_TESTS"]),
    ):
        cmd = ["clang", "-O1", *flags,
               "-c", "-o", name + ".o", str(fixture)]
        db.append(dict(directory=str(directory), file=str(fixture), command=shlex.join(cmd)))
    db.append(dict(file="entry.S"))
    (directory / "compile_commands.json").write_text(json.dumps(db))
    work = directory / "work"
    work.mkdir()
    shards = work / "shards"
    result = verify.analyze(HERE, directory, work, 2, shards)
    assert result["non_c_skipped"] == 1
    assert result["extraction"]["functions_extracted"] == 4
    assert result["extraction"]["ops_total"] > 0
    assert result["extraction"]["atomic_ops"] == 2
    assert result["flow"] == dict(total=4, ok=2, suspects=2, certificate_candidates=2,
                                  suspects_by_verdict={"release-unheld": 1, "sleep-in-atomic": 1})
    flow = json.loads((work / "flow.json").read_text())
    assert {(s["fn"], s["verdict"]) for s in flow["suspects"]} == {
        ("double_release", "release-unheld"), ("sleep_in_rcu", "sleep-in-atomic")
    }
    assert not (directory / "fixture.d").exists()
    assert not list(directory.glob("*.o"))
    shard = shards / "Shard0.lean"
    assert shard.read_text().count("theorem cert_") == 2
    if lean:
        subprocess.run(["lake", "env", "lean", shard], cwd=verify.ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check the generated certificates")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="linux smoke ") as temp:
        check_sequence(Path(temp))
        check_profiles(Path(temp))
        check_sample(Path(temp))
        check(Path(temp), args.lean)
    print("Linux smoke passed")
