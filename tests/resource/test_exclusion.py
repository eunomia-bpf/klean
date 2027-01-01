#!/usr/bin/env python3
"""Calls forbidden while a counter is held, through the Lean replay."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PACK = """[calls.lock]
acquire = "held"
[calls.unlock]
release = "held"
[calls.sleep]
forbid_while = ["held"]
"""


def function(name, *callees):
    return (f"define void @{name}() {{\n"
            + "".join(f"  call void @{c}()\n" for c in callees) + "  ret void\n}\n")


IR = "".join([
    function("inner", "sleep"),
    function("free", "sleep", "lock", "unlock", "sleep"),
    function("direct", "lock", "sleep", "unlock"),
    function("across", "lock", "inner", "unlock"),
    function("outer", "across"),
    function("nested", "lock", "lock", "inner", "unlock", "unlock"),
    # Releases the caller's hold before sleeping.
    function("drops", "unlock", "sleep", "lock"),
    function("caller", "lock", "drops", "unlock"),
    function("twice", "lock", "lock", "drops", "unlock", "unlock"),
    function("plain", "lock", "unlock"),
    """define void @branch(i1 %c) {
  br i1 %c, label %take, label %join
take:
  call void @lock()
  br label %join
join:
  call void @sleep()
  ret void
}
""",
])


class ExclusionTest(unittest.TestCase):
    def run_tool(self, *extra):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            (tmp / "a.ll").write_text(IR)
            (tmp / "pack.toml").write_text(PACK)
            run = subprocess.run(
                [sys.executable, ROOT / "solver/flow/resource_exclusion.py",
                 "--work-dir", tmp, "--pack", tmp / "pack.toml", "--resource", "held",
                 "--out-dir", tmp / "out", "--json", tmp / "report.json", *extra],
                capture_output=True, text=True)
            self.assertIn(run.returncode, (0, 1), run.stdout + run.stderr)
            return run.returncode, json.loads((tmp / "report.json").read_text())

    def test_findings_are_replayed(self):
        code, report = self.run_tool()
        self.assertEqual(code, 0)
        self.assertTrue(report["stats"]["replayed"])
        self.assertEqual(report["stats"]["unchecked"], {})
        # `drops` is safe for one hold, so `caller` is accepted and `twice` is not.
        self.assertEqual({f["name"]: f["held"] for f in report["findings"]},
                         {"direct": 1, "across": 1, "outer": 1, "nested": 2,
                          "twice": 1, "branch": 1})

    def test_roots(self):
        code, report = self.run_tool("--propose-only", "--root", "free",
                                     "--root", "caller", "--root", "plain")
        self.assertEqual((code, report["stats"]["rejected_roots"]), (0, []))
        code, report = self.run_tool("--propose-only", "--root", "outer",
                                     "--root", "missing")
        self.assertEqual((code, report["stats"]["rejected_roots"]),
                         (1, ["missing", "outer"]))


if __name__ == "__main__":
    unittest.main()
