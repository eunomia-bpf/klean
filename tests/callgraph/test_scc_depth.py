"""Replay saved continuation bounds on direct, indirect and recursive imports."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class ContinuationDepthTest(unittest.TestCase):
    def test_saved_continuations(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            cmd = [sys.executable, "solver/flow/scc_summary.py", "--ir",
                   "tests/callgraph/payload.ll", "--json", report]
            subprocess.run([*cmd, "--propose-only"], cwd=ROOT, check=True, stdout=subprocess.PIPE)
            proposal = json.loads(report.read_text())
            self.assertTrue(all("step_bound" not in r for r in proposal["rows"]))

            subprocess.run(cmd, cwd=ROOT, check=True, stdout=subprocess.PIPE)
            replay = json.loads(report.read_text())

        rows = {r["name"]: r for r in replay["rows"]}
        self.assertEqual(replay["stats"]["step_bound"]["depth_theorem"],
                         "Solver.CallGraph.Budget.depthVerified")
        self.assertEqual(rows["first"]["step_bound"]["saved_continuations"], 0)
        self.assertEqual(rows["second"]["step_bound"]["saved_continuations"], 1)
        # An unrelated leaf appears after both earlier definitions.
        self.assertEqual(rows["bad"]["step_bound"]["saved_continuations"], 0)
        # The first table includes a wrapper. The second has two leaves.
        nested = rows["save_table"]["step_bound"]
        self.assertEqual(nested["saved_continuations"], 2)
        self.assertEqual(nested["limit"], 12)
        self.assertEqual(rows["reject_mixed"]["step_bound"]["saved_continuations"], 1)
        for name in ("left", "right", "save_recursive"):
            self.assertNotIn("step_bound", rows[name])


if __name__ == "__main__":
    unittest.main()
