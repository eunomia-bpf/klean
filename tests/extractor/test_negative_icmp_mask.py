"""Negative soundness tests for `icmp` literal masking the other
negative suites do not pin: a `true`/`false` operand is read as word
1/0 at the comparison's own width (not at width 1 when the comparison
is wider), an out-of-range integer literal is kept verbatim so the
Lean `icmp` masks it to the comparison width, and an `i1` comparison
with a literal above 1 still emits `IcmpType.int 1`. Each form is
paired with the untampered spelling it was derived from, so a
width-ignoring emission breaks one side of every pair."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeIcmpMask(unittest.TestCase):
    def test_bool_operands_take_the_comparison_width(self):
        # `true` in an `i32` comparison is `(Val.int 32 1)`, not a
        # width-1 literal: the Lean mask then applies at 32 bits.
        self.assertIn('Instr.icmp (IcmpPred.ult) 32 (Val.int 32 1) (Val.int 32 (1))',
                      emit("%c = icmp ult i32 true, 1"))
        self.assertIn('Instr.icmp (IcmpPred.ult) 32 (Val.int 32 (0)) (Val.int 32 1)',
                      emit("%c = icmp ult i32 0, true"))
        self.assertIn('Instr.icmp (IcmpPred.ult) 8 (Val.int 8 1) (Val.int 8 (1))',
                      emit("%c = icmp ult i8 true, 1"))

    def test_i1_bool_operands_stay_width_one(self):
        # The untampered `i1` form keeps width 1 on both sides.
        self.assertIn('Instr.icmp (IcmpPred.eq) 1 (Val.int 1 1) (Val.int 1 1)',
                      emit("%c = icmp eq i1 true, true"))
        self.assertIn('Instr.icmp (IcmpPred.eq) 1 (Val.int 1 1) (Val.int 1 0)',
                      emit("%c = icmp eq i1 true, false"))

    def test_out_of_range_literals_kept_verbatim(self):
        # The extractor must not pre-mask or reject: the Lean `icmp`
        # masks `.int 1 2` to word 0 and `.int 8 (-1)` to word 255.
        self.assertIn('Instr.icmp (IcmpPred.eq) 1 (Val.int 1 1) (Val.int 1 (2))',
                      emit("%c = icmp eq i1 true, 2"))
        self.assertIn('Instr.icmp (IcmpPred.eq) 1 (Val.int 1 (2)) (Val.int 1 (2))',
                      emit("%c = icmp eq i1 2, 2"))
        self.assertIn('Instr.icmp (IcmpPred.ult) 8 (Val.int 8 (-1)) (Val.int 8 (1))',
                      emit("%c = icmp ult i8 -1, 1"))
        self.assertIn('Instr.icmp (IcmpPred.slt) 8 (Val.int 8 (-1)) (Val.int 8 (1))',
                      emit("%c = icmp slt i8 -1, 1"))

    def test_poison_and_undef_kinds_kept_at_any_width(self):
        # A poison `i1` operand defers in Lean; an `undef` one takes
        # the zero witness. Neither is rewritten to a word.
        self.assertIn('Instr.icmp (IcmpPred.ult) 1 Val.poison (Val.int 1 1)',
                      emit("%c = icmp ult i1 poison, true"))
        self.assertIn('Instr.icmp (IcmpPred.ult) 1 Val.undef (Val.int 1 1)',
                      emit("%c = icmp ult i1 undef, true"))


if __name__ == "__main__":
    unittest.main()
