"""Check independent proofs and fingerprints for same-named C files and helpers."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[3]
cli = root / ".lake/build/bin/klean"
packages = root / ".lake/packages"


def check(project):
    def run(*args, failure=None):
        result = subprocess.run(
            args, cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            env=dict(os.environ, KLEAN_ROOT=str(root),
                     KLEAN_PROOFCERT=str(packages / "compcertlean-verifier")))
        print(result.stdout, end="")
        if failure is None:
            assert result.returncode == 0
        else:
            assert result.returncode != 0 and failure in result.stdout

    # The unambiguous left_common.c keeps its short name, even though that
    # name is also the flattened path of the first translation unit.
    names = {"left/common.c": "Left_common__2", "right/common.c": "Right_common",
             "left_common.c": "Left_common"}
    entries = []
    for side in ("left", "right"):
        directory = project / side
        directory.mkdir()
        (directory / "common.c").write_text(
            "static int scale(int n) { return n * 2; }\n"
            f"int {side}(int n) {{ return scale(n); }}\n")
        entries.append(dict(directory=side, file="common.c", command="cc -c common.c"))
    (project / "left_common.c").write_text("int main(void) { return 0; }\n")
    entries.append(dict(directory=".", file="left_common.c", command="cc -c left_common.c"))
    database = project / "compile_commands.json"
    database.write_text(json.dumps(entries))
    config = project / ".klean.toml"
    config.write_text('compile_commands = "compile_commands.json"\n')
    (project / "proofs").mkdir()
    proof = project / "proofs/Contracts.lean"
    contracts = """import VerifyBundle.Left_common__2.Left_common__2Prog
import VerifyBundle.Right_common.Right_commonProg
import VerifyBundle.Left_common.Left_commonProg
open VerifyBundle
theorem left_scale : Left_common__2.Left_common__2Src.fn_scale.fnParams.length = 1 := rfl
theorem right_scale : Right_common.Right_commonSrc.fn_scale.fnParams.length = 1 := rfl
theorem left : Left_common__2.Left_common__2Src.fn_left.fnParams.length = 1 := rfl
theorem right : Right_common.Right_commonSrc.fn_right.fnParams.length = 1 := rfl
theorem entry : Left_common.Left_commonSrc.fn_main.fnParams.length = 0 := rfl
"""
    proof.write_text(contracts)
    run(cli, "verify", "--update-store")
    store = project / "proofs/ast-hashes.json"
    original = store.read_bytes()
    helpers = [f for f in json.loads(original)["functions"] if f["name"] == "scale"]
    assert len(helpers) == 2 and helpers[0]["hash"] == helpers[1]["hash"]
    assert {f["target"] for f in helpers} == {"left/common.c", "right/common.c"}
    database.write_text(json.dumps(entries[::-1]))
    run(cli, "verify")
    summary = (project / "klean-summary.md").read_text()
    for path, module in names.items():
        assert f"| {path} | VerifyBundle.{module} |" in summary

    (project / "lakefile.toml").write_text(f'''name = "same-names"
packagesDir = {json.dumps(str(packages))}
[[require]]
name = "klean"
path = {json.dumps(str(root))}
[[lean_lib]]
name = "KleanBundle"
globs = ["KleanBundle", "KleanBundle.+"]
''')
    run("lake", "update", "--keep-toolchain")
    run(cli, "onboard")
    manifest = json.loads((project / ".klean/manifest.json").read_text())
    for m in names.values():
        assert f"KleanBundle.{m}.{m}Prog" in manifest["modules"]
    keys = sorted(d["path"] for d in manifest["deps"] if d["path"].startswith("fn:"))
    assert keys == ["fn:Left_common__2.scale", "fn:Right_common.scale", "fn:left", "fn:main", "fn:right"]

    # Same name and same body cannot make one theorem cover both helpers.
    proof.write_text(contracts.replace("Right_common.Right_commonSrc.fn_scale",
                                       "Left_common__2.Left_common__2Src.fn_scale"))
    run(cli, "verify", "--update-store", failure="COVERAGE FAIL")
    proof.write_text(contracts)
    right = project / "right/common.c"
    right.write_text(right.read_text().replace("n * 2", "n * 3"))
    run(cli, "verify", failure="stale/mismatched AST for scale in right/common.c")
    config.write_text('targets = ["right/common.c", "right/common.c"]\n')
    run(cli, "verify", "--update-store", failure="duplicate C target right/common.c")
    assert store.read_bytes() == original


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
