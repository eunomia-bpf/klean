"""Accounting regressions for the linked counter and its shared hosts."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import check_consolidation_loc as audit


class ConsolidationTest(unittest.TestCase):
    def test_physical_lines(self):
        for data, n in ((b"", 0), (b"x", 1), (b"x\n", 1), (b"-- x\r\n\r\ny", 3)):
            self.assertEqual(audit.physical_lines(data), n)

    def test_moves_and_externalization(self):
        old = {audit.END + "LinkedBlock.lean": 80, audit.VENDOR + ".lean": 1,
               audit.VENDOR + "/Word.lean": 3, audit.VENDOR + "Source.lean": 2}
        new = {audit.SOLVER + "Certificate/LinkedBlock.lean": 60,
               audit.SOLVER + "Binary/LinkedCfg.lean": 20}
        self.assertEqual(audit.relocations(old, new), {
            audit.END + "LinkedBlock.lean": dict(destination=audit.SOLVER + "Certificate/LinkedBlock.lean",
                                                 source_loc=80, host_loc=[0, 60])})
        stats = audit.compare(old, new)
        self.assertEqual(stats["edsl"]["loc"], [6, 0])
        self.assertIsNone(stats["edsl"]["meets_25_pct"])
        self.assertEqual(stats["solver_lean"]["delta"], -6)
        self.assertEqual(stats["end_to_end"]["files"], [1, 0])
        for scope in ("solver_ex_edsl", "linked_lean", "original_eight_with_hosts"):
            self.assertEqual(stats[scope]["delta"], 0)

    def test_scope_and_threshold(self):
        path = audit.END + "LinkedGraph.lean"
        old = {path: 4, "solver/isa/linked.py": 4}
        new = {path: 3, "solver/isa/linked.py": 4, "tests/Linked.lean": 100,
               audit.END + "Nested/Extra.lean": 7}
        stats = audit.compare(old, new)
        self.assertEqual(stats["end_to_end"]["loc"], [4, 3])
        self.assertTrue(stats["linked_lean"]["meets_25_pct"])
        self.assertFalse(stats["linked_with_python"]["meets_25_pct"])
        self.assertEqual(stats["linked_with_python"]["reduction_pct"], 12.5)
        self.assertIsNone(stats["edsl"]["reduction_pct"])
        self.assertEqual(stats["solver_ex_edsl"]["delta"], 6)


if __name__ == "__main__":
    unittest.main()
