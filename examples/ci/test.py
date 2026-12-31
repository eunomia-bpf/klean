"""Exercise the composite step locally with the checked-in ring proofs."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import yaml

root = Path(__file__).resolve().parents[2]
action = yaml.safe_load((root / "action.yml").read_text())
(step,) = action["runs"]["steps"]
defaults = {key: item["default"] for key, item in action["inputs"].items()}


def run(directory, **inputs):
    values = defaults | inputs
    bindings = {"${{ inputs." + key + " }}": value for key, value in values.items()}
    summary = directory / "step.md"
    output = directory / "output"
    summary.touch()
    output.touch()
    env = dict(os.environ, GITHUB_WORKSPACE=str(root / "examples"),
               GITHUB_ACTION_PATH=str(root), GITHUB_STEP_SUMMARY=str(summary),
               GITHUB_OUTPUT=str(output))
    env.pop("KLEAN_ROOT", None)
    env.update({key: bindings[value] for key, value in step["env"].items()})
    result = subprocess.run(["bash", "-c", step["run"]], cwd=directory, env=env)
    return result.returncode, summary.read_text(), output.read_text()


def check(inputs):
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", help="Run the Docker step with this image instead of host")
    args = parser.parse_args()
    inputs = {"working-directory": "ring"}
    if args.image:
        inputs.update(platform="docker", image=args.image)
    check(inputs)
    with tempfile.TemporaryDirectory() as tmp:
        assert run(Path(tmp), platform="unknown")[0] == 2
    print("Composite step checks passed")
