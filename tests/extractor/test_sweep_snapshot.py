"""The published IR identity must describe the bytes on disk after replay."""

from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
from sweep import check_snapshot, snapshot

IR = "define i32 @f() {\nentry:\n  ret i32 0\n}\n"
EXTRACT = dict(tus_parsed=1, atomic_ops=0, op_counts={})


class SweepSnapshot(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        (self.work / "ir").mkdir()
        self.unit = self.work / "ir/unit.ll"
        self.unit.write_text(IR)
        self.original = snapshot(self.work)

    def test_unchanged_input_is_published(self):
        self.assertEqual(1, check_snapshot(self.work, self.original, EXTRACT)["units"])

    def test_changed_body_is_rejected(self):
        # Same filename and atomic counters; only the returned value differs.
        self.unit.write_text(IR.replace("ret i32 0", "ret i32 1"))
        self.assertEqual(self.original[1], snapshot(self.work)[1])
        with self.assertRaisesRegex(ValueError, "input set changed"):
            check_snapshot(self.work, self.original, EXTRACT)


if __name__ == "__main__":
    unittest.main()
