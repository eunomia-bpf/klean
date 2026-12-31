"""Exercise two configurations using just Clang, Python and optionally Lean."""

import argparse
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
import verify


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
        config.write_text("".join(f"{k}=y\n" for k in options)
                          + 'CONFIG_TEST=m\nCONFIG_LABEL="test build"\nCONFIG_SIZE=10\n')
        header.write_text("".join(f"#define {k} 1\n" for k in options)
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


def check(directory, lean):
    fixture = HERE / "locking.c"
    db = []
    for name, flags in (
        ("normal", ["-Wp,-MMD,fixture.d", "-UCONFIG_EXTRA_UNLOCK"]),
        ("extra", ["-MMD", "-MF", "fixture.d", "-DCONFIG_EXTRA_UNLOCK"]),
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
    assert result["extraction"]["functions_extracted"] == 3
    assert result["extraction"]["ops_total"] > 0
    assert result["extraction"]["atomic_ops"] == 2
    assert result["flow"] == dict(total=3, ok=2, suspects=1, certificate_candidates=2)
    flow = json.loads((work / "flow.json").read_text())
    assert [(s["fn"], s["verdict"]) for s in flow["suspects"]] == [
        ("double_release", "release-unheld")
    ]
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
        check_profiles(Path(temp))
        check(Path(temp), args.lean)
    print("Linux smoke passed")
