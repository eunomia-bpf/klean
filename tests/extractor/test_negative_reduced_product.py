"""Negative soundness tests at the extractor boundary for the abstract
transfer gates pinned in `tests/llvm/NegativeReducedProduct.lean`:
flagged arithmetic whose constants violate the flag, a divisor interval
that can be zero, an `exact` division or shift that can drop a bit, and
a `disjoint` `or` with overlapping operands are preserved verbatim for
the Lean `binary` checker to reject, never masked, clamped, or
rewritten to an unflagged form. Each case is paired with the untampered
emission it was derived from."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeFlaggedConstants(unittest.TestCase):
    def test_flagged_overflow_constants_preserved(self):
        # 127 + 1 overflows `nsw` at i8; the extractor records the flag
        # and both constants, so `binary` rejects the transfer.
        self.assertIn("Instr.binop (BinOp.add) { nsw := true, nuw := false, "
                      "exact := false } 8 (Val.int 8 (127)) (Val.int 8 (1))",
                      emit("%p = add nsw i8 127, 1"))
        self.assertIn("Instr.binop (BinOp.add) { nsw := false, nuw := false, "
                      "exact := false } 8 (Val.int 8 (127)) (Val.int 8 (1))",
                      emit("%p = add i8 127, 1"))
        self.assertIn("Instr.binop (BinOp.sub) { nsw := false, nuw := true, "
                      "exact := false } 8 (Val.int 8 (0)) (Val.int 8 (1))",
                      emit("%p = sub nuw i8 0, 1"))
        self.assertIn("Instr.binop (BinOp.mul) { nsw := false, nuw := true, "
                      "exact := false } 8 (Val.int 8 (16)) (Val.int 8 (16))",
                      emit("%p = mul nuw i8 16, 16"))
        self.assertIn("Instr.binop (BinOp.mul) { nsw := false, nuw := false, "
                      "exact := false } 8 (Val.int 8 (16)) (Val.int 8 (16))",
                      emit("%p = mul i8 16, 16"))


class NegativeExactDivisionAndShift(unittest.TestCase):
    def test_exact_flag_and_operands_preserved(self):
        # 129 / 2 drops a bit, so `exact` rejects; the plain form is
        # accepted. The extractor keeps the flag and constants either way.
        self.assertIn("Instr.binop (BinOp.lshr) { nsw := false, nuw := false, "
                      "exact := true } 8 (Val.int 8 (129)) (Val.int 8 (1))",
                      emit("%p = lshr exact i8 129, 1"))
        self.assertIn("Instr.binop (BinOp.lshr) { nsw := false, nuw := false, "
                      "exact := false } 8 (Val.int 8 (129)) (Val.int 8 (1))",
                      emit("%p = lshr i8 129, 1"))
        self.assertIn("Instr.binop (BinOp.udiv) { nsw := false, nuw := false, "
                      "exact := true } 8 (Val.int 8 (5)) (Val.int 8 (2))",
                      emit("%p = udiv exact i8 5, 2"))
        self.assertIn("Instr.binop (BinOp.udiv) { nsw := false, nuw := false, "
                      "exact := true } 8 (Val.int 8 (5)) (Val.int 8 (0))",
                      emit("%p = udiv exact i8 5, 0"))
        self.assertIn("Instr.binop (BinOp.udiv) { nsw := false, nuw := false, "
                      "exact := false } 8 (Val.int 8 (5)) (Val.int 8 (2))",
                      emit("%p = udiv i8 5, 2"))


class NegativeDisjointOrConstants(unittest.TestCase):
    def test_disjoint_flag_preserved_with_overlap(self):
        # Overlapping constants keep `disjoint := true`; rejecting the
        # transfer is the checker's call, not the extractor's.
        self.assertIn("Instr.binop (BinOp.or) { nsw := false, nuw := false, "
                      "exact := false, disjoint := true } 8 (Val.int 8 (1)) "
                      "(Val.int 8 (1))", emit("%p = or disjoint i8 1, 1"))
        self.assertIn("Instr.binop (BinOp.or) { nsw := false, nuw := false, "
                      "exact := false, disjoint := true } 8 (Val.int 8 (1)) "
                      "(Val.int 8 (2))", emit("%p = or disjoint i8 1, 2"))


if __name__ == "__main__":
    unittest.main()
