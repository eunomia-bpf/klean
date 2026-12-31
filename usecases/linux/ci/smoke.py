"""Exercise two configurations using just Clang, Python and optionally Lean."""

import argparse
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
import verify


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
    verify.fragments()
    with tempfile.TemporaryDirectory(prefix="linux smoke ") as temp:
        check(Path(temp), args.lean)
    print("Linux smoke passed")
