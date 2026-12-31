"""Exercise the composite step locally with Csyntax proofs and LLVM reports."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import yaml

root = Path(__file__).resolve().parents[2]
action = yaml.safe_load((root / "action.yml").read_text())
(step,) = action["runs"]["steps"]
defaults = {key: item["default"] for key, item in action["inputs"].items()}


def run(directory, workspace=root / "examples", **inputs):
    values = defaults | inputs
    bindings = {"${{ inputs." + key + " }}": value for key, value in values.items()}
    summary = directory / "step.md"
    output = directory / "output"
    summary.write_text("")
    output.write_text("")
    env = dict(os.environ, GITHUB_WORKSPACE=str(workspace),
               GITHUB_ACTION_PATH=str(root), GITHUB_STEP_SUMMARY=str(summary),
               GITHUB_OUTPUT=str(output))
    env.pop("KLEAN_ROOT", None)
    env.pop("KLEAN_LLVM_BUILD_DIR", None)
    env.update({key: bindings[value] for key, value in step["env"].items()})
    result = subprocess.run(["bash", "-c", step["run"]], cwd=directory, env=env)
    return result.returncode, summary.read_text(), output.read_text()


def check_ring(inputs):
    inputs = inputs | {"working-directory": "ring"}
    with tempfile.TemporaryDirectory() as tmp:
        code, summary, output = run(Path(tmp), **inputs)
        assert code == 0 and "VerifyBundle.Ring" in summary
        assert output == "summary=ring/klean-summary.md\n"
        assert summary == (root / "examples/ring/klean-summary.md").read_text()

    # A failure after a successful run must never publish the old summary.
    with tempfile.TemporaryDirectory() as tmp:
        code, summary, output = run(Path(tmp), **inputs, config="missing config.toml")
        assert code != 0 and "failed" in summary
        assert "VerifyBundle.Ring" not in summary and not output


def check_pack(tmp, inputs):
    inputs = inputs | {"working-directory": "flow/queue"}
    code, summary, output = run(tmp, **inputs)
    assert code == 0 and 'Flow pack: "slots.toml"' in summary
    paths = dict(line.split("=", 1) for line in output.splitlines())
    report = root / "examples" / paths["flow"]
    rows = [json.loads(line) for line in report.read_text().splitlines()]
    assert {r["function"] for r in rows if r["verdict"] == "contract-satisfied"} == {
        "begin_write", "finish_write"}


def check_flow(tmp, inputs):
    project = tmp / "project with spaces"
    reports = project / ".klean/work/verify"
    reports.mkdir(parents=True)
    (project / ".klean.toml").write_text('backend = "llvm"\ntargets = ["unit.c"]\n')
    (project / "compile_commands.json").write_text(json.dumps([{
        "directory": ".", "file": "unit.c", "arguments": ["clang", "-c", "unit.c"]
    }]))
    inputs = inputs | {"working-directory": project.name}
    source = project / "unit.c"
    balanced = """extern void spin_lock(void *), spin_unlock(void *);
void update(void *p) { spin_lock(p); spin_unlock(p); }
"""
    unbalanced = "void drop(void *p) { spin_unlock(p); }\n"
    for extra, status in [("", 0), (unbalanced, 1)]:
        source.write_text(balanced + extra)
        code, summary, output = run(tmp, workspace=tmp, **inputs)
        assert code == status
        assert summary == (project / "klean-summary.md").read_text()
        assert ("verify failed" if status else "verify ok") in summary
        paths = dict(line.split("=", 1) for line in output.splitlines())
        assert paths == {
            "summary": f"{project.name}/klean-summary.md",
            "flow": f"{project.name}/.klean/work/verify/flow.jsonl",
            "asm": f"{project.name}/.klean/work/verify/asm.jsonl",
        }
        rows = [json.loads(line) for line in (tmp / paths["flow"]).read_text().splitlines()]
        assert len(rows) == 1 + status and rows[0]["verdict"] == "balanced"
        if status:
            assert rows[1]["verdict"].startswith("release-unheld")
        assert (tmp / paths["asm"]).read_text() == ""

    source.write_text("invalid C\n")
    code, summary, output = run(tmp, workspace=tmp, **inputs)
    assert code == 1 and "failed (exit 1)" in summary and not output
    assert "kernel-checked" not in summary
    assert not (reports / "flow.jsonl").exists()
    assert not (reports / "asm.jsonl").exists()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", help="Run the Docker step with this image instead of host")
    args = parser.parse_args()
    inputs = {}
    if args.image:
        inputs.update(platform="docker", image=args.image)
    check_ring(inputs)
    with tempfile.TemporaryDirectory() as tmp:
        check_pack(Path(tmp), inputs)
    with tempfile.TemporaryDirectory() as tmp:
        check_flow(Path(tmp), inputs)
    with tempfile.TemporaryDirectory() as tmp:
        assert run(Path(tmp), platform="unknown")[0] == 2
    print("Composite step checks passed")
