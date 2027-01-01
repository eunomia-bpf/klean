#!/usr/bin/env python3
"""Run `klean-solve flow calls` on direct chains and their counterexamples.
Run from the repository root after `lake build` and `lake build klean-solve`."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]

with tempfile.TemporaryDirectory() as out:
    report = Path(out) / "calls.json"
    subprocess.run([ROOT / ".lake/build/bin/klean-solve", "flow", "calls",
                    "--work-dir", ROOT / "tests/calls/ir", "--json", report], cwd=ROOT, check=True)
    data = json.loads(report.read_text())

status = {row["name"]: row["status"] for row in data["functions"]}
expected = {
    "mix": "closed", "clamp": "closed", "chain": "closed",
    "ratio": "not-closed", "uses_ratio": "not-closed",
    "flagged": "not-closed", "uses_flagged": "not-closed",
    "even": "not-closed", "odd": "not-closed",
    "replaceable": "replaceable-definition", "uses_replaceable": "call-abi",
    "external": "external-call", "dispatch": "indirect-call", "forward": "closed", "relay": "closed",
    "wrong_width": "call-abi", "indirect": "indirect-call",
}
assert status == expected, status
assert data["coverage"]["ClosedForProperty"] == 5, data["coverage"]
assert data["closed_with_calls"] == 3 and data["closed_call_sites"] == 4, data
print("call closure ok")
