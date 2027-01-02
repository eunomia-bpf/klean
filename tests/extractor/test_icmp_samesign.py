"""`icmp samesign` must keep its flag instead of becoming an unknown instruction."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class SameSignTest(unittest.TestCase):
    def test_integer_comparison_keeps_the_flag(self):
        ins = K.parse_one_insn("%r = icmp samesign ult i32 %a, 7")
        self.assertEqual((ins["op"], ins["pred"], ins["samesign"]), ("icmp", "ult", True))
        self.assertIn("Instr.icmpSameSign (IcmpPred.ult) 32", emit("%r = icmp samesign ult i32 %a, 7"))

    def test_plain_comparison_is_unchanged(self):
        self.assertNotIn("samesign", K.parse_one_insn("%r = icmp ult i32 %a, 7"))
        self.assertIn("Instr.icmp (IcmpPred.ult) 32", emit("%r = icmp ult i32 %a, 7"))

    def test_pointer_comparison_has_no_model(self):
        self.assertIn("unsupported comparison", emit("%r = icmp samesign ult ptr %p, %q"))


if __name__ == "__main__":
    unittest.main()
