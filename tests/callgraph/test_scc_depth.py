"""Replay saved continuation bounds on direct, indirect and recursive imports."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class ContinuationDepthTest(unittest.TestCase):
    def test_ranked_self_calls(self):
        ir = """define void @down(i32 %n) {
entry:
  %zero = icmp eq i32 %n, 0
  br i1 %zero, label %done, label %body
body:
  %smaller = add i32 %n, -1
  call void @down(i32 %smaller)
  br label %done
done:
  ret void
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "rank.ll"
            path.write_text(ir + ir.replace("@down", "@same").replace("i32 %smaller)", "i32 %n)")
                            + ir.replace("@down", "@wrap").replace("icmp eq", "icmp ne")
                            + ir.replace("@down", "@spin").replace("br label %done", "br label %body"))
            report = path.with_suffix(".json")
            proof = path.with_suffix(".lean")
            subprocess.run([sys.executable, "solver/flow/scc_summary.py", "--ir", path,
                            "--json", report, "--out-lean", proof], cwd=ROOT, stdout=subprocess.PIPE, check=True)
            # A forged proposal must fail even if the producer is bypassed.
            code = proof.read_text()
            forged = code.replace('args := [(Val.reg "smaller")]', 'args := [(Val.reg "n")]')
            self.assertNotEqual(code, forged)
            rejected = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                                      cwd=ROOT, input=forged, text=True, capture_output=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("recursive proof failed", rejected.stdout)
            result = json.loads(report.read_text())
        rows = {r["name"]: r for r in result["rows"]}
        self.assertEqual(result["stats"]["ranked"]["candidates"], 4)
        self.assertEqual(result["stats"]["ranked"]["block_bound"], 1)
        self.assertTrue(rows["down"]["ranked"]["order"])
        self.assertNotIn("ranked", rows["same"])
        self.assertNotIn("ranked", rows["wrap"])
        # Finite nesting alone cannot discharge a looping continuation.
        self.assertFalse(rows["spin"]["ranked"]["order"])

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
