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
            # Forge one ranked function at a time: the depth-only (`down`,
            # steps = true) and block-bound (`spin`, steps = false) checkers
            # must each reject their own forgery, not merely one of them.
            import re as _re
            code = proof.read_text()
            accepted = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                                      cwd=ROOT, input=code, text=True, capture_output=True)
            self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
            for name in ("down", "spin"):
                match = _re.search(r"theorem ranked\d+ : Solver\.CallGraph\.Ranked\.Verified "
                                   r"Input(\d+)\.fn_" + name + r" ", code)
                self.assertIsNotNone(match, name)
                parts = code.split("\nnamespace Input")
                segment = parts[int(match.group(1)) + 1]
                self.assertEqual(segment.count('args := [(Val.reg "smaller")]'), 1, name)
                parts[int(match.group(1)) + 1] = segment.replace(
                    'args := [(Val.reg "smaller")]', 'args := [(Val.reg "n")]', 1)
                rejected = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                                          cwd=ROOT, input="\nnamespace Input".join(parts),
                                          text=True, capture_output=True)
                self.assertNotEqual(rejected.returncode, 0, name)
                self.assertEqual(rejected.stdout.count("recursive proof failed"), 1, name)
                self.assertIn(f'Input{match.group(1)}.fn_{name}', rejected.stdout, name)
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
    def test_nondecreasing_self_call_rejected(self):
        # Forging `first` into a self-call with the same argument makes its
        # component recursive. The replay must still succeed, but no step
        # bound may be claimed for the recursive function or its caller;
        # an unchanged leaf keeps its bound as a control.
        source = (ROOT / "tests/callgraph/payload.ll").read_text()
        forged = source.replace(
            "define internal i32 @first(i32 %x) {\nentry:\n  %a = and i32 %x, 127\n  ret i32 %a",
            "define internal i32 @first(i32 %x) {\nentry:\n  %a = call i32 @first(i32 %x)\n  ret i32 %a")
        self.assertNotEqual(forged, source)
        with tempfile.TemporaryDirectory() as tmp:
            ir = Path(tmp) / "forged.ll"
            ir.write_text(forged)
            report = Path(tmp) / "report.json"
            subprocess.run([sys.executable, "solver/flow/scc_summary.py", "--ir", str(ir),
                            "--json", str(report)], cwd=ROOT, check=True, stdout=subprocess.PIPE)
            rows = {r["name"]: r for r in json.loads(report.read_text())["rows"]}
        self.assertNotIn("step_bound", rows["first"])
        self.assertNotIn("step_bound", rows["second"])
        self.assertEqual(rows["bad"]["step_bound"]["limit"], 1)


if __name__ == "__main__":
    unittest.main()
