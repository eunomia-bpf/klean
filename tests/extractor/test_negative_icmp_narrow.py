"""Negative soundness tests for narrow-width `icmp` emission the main
suites do not pin: at widths 1 and 2 the predicate, the declared
width, and the operands must be preserved verbatim — a written
constant one past the width stays as written for the Lean `compareInt`
to mask, and a register or `inttoptr` operand keeps its kind and
width — so the kernel checker, not the extractor, decides the
verdict. Each case is paired with the same comparison at a wider
width or in the unflagged form it was derived from."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeNarrowWidths(unittest.TestCase):
    def test_width_one_and_two_preserved_verbatim(self):
        # The declared width is the width the Lean checker masks at:
        # `i1`/`i2` comparisons stay at 1/2, never widened to 32 or
        # read as an `i1` boolean.
        self.assertIn("Instr.icmp (IcmpPred.ult) 1 (Val.int 1 (3)) (Val.int 1 (1))",
                      emit("%c = icmp ult i1 3, 1"))
        self.assertIn("Instr.icmp (IcmpPred.slt) 1 (Val.int 1 (1)) (Val.int 1 (0))",
                      emit("%c = icmp slt i1 1, 0"))
        self.assertIn("Instr.icmp (IcmpPred.ne) 1 (Val.int 1 (2)) (Val.int 1 (0))",
                      emit("%c = icmp ne i1 2, 0"))
        self.assertIn("Instr.icmp (IcmpPred.ult) 2 (Val.int 2 (3)) (Val.int 2 (1))",
                      emit("%c = icmp ult i2 3, 1"))
        self.assertIn("Instr.icmp (IcmpPred.sgt) 2 (Val.int 2 (3)) (Val.int 2 (1))",
                      emit("%c = icmp sgt i2 3, 1"))
        self.assertIn("Instr.icmp (IcmpPred.eq) 2 (Val.int 2 (4)) (Val.int 2 (0))",
                      emit("%c = icmp eq i2 4, 0"))
        # Registers keep their kind at the narrow width.
        self.assertIn("Instr.icmp (IcmpPred.ult) 1 (Val.reg \"a\") (Val.reg \"b\")",
                      emit("%c = icmp ult i1 %a, %b"))

    def test_constants_above_the_width_are_not_folded(self):
        # A constant one past the width (3 at i1, 4 at i2) is kept as
        # written, so the checker masks it; folding it to its low bits
        # here would hide that the source spelled it out of range.
        self.assertIn("(Val.int 1 (3))", emit("%c = icmp ult i1 3, 1"))
        self.assertIn("(Val.int 2 (4))", emit("%c = icmp eq i2 4, 0"))
        # A wider-than-32 constant at i32 stays as written too.
        self.assertIn("Instr.icmp (IcmpPred.ult) 32 (Val.reg \"a\") "
                      "(Val.int 32 (4294967296))",
                      emit("%c = icmp ult i32 %a, 4294967296"))

    def test_width_zero_is_extram_not_a_guessed_width(self):
        # Width 0 has no sign or order in the scalar model, so the
        # emission degrades instead of falling back to 32 or 1.
        out = emit("%c = icmp ult i0 1, 2")
        self.assertIn('Instr.extram "unsupported comparison"', out)
        self.assertNotIn("Instr.icmp", out)


class NegativeNarrowSameSign(unittest.TestCase):
    def test_samesign_keeps_flag_and_narrow_width(self):
        # The `samesign` flag and the narrow width both survive; the
        # Lean `icmpSameSign` applies the masked sign test.
        self.assertIn("Instr.icmpSameSign (IcmpPred.ult) 2 (Val.int 2 (3)) "
                      "(Val.int 2 (1))",
                      emit("%c = icmp samesign ult i2 3, 1"))
        self.assertIn("Instr.icmpSameSign (IcmpPred.slt) 1 (Val.int 1 (1)) "
                      "(Val.int 1 (0))",
                      emit("%c = icmp samesign slt i1 1, 0"))
        # The unflagged form at the same width is a plain `icmp`.
        self.assertIn("Instr.icmp (IcmpPred.ult) 2 (Val.int 2 (3)) (Val.int 2 (1))",
                      emit("%c = icmp ult i2 3, 1"))
        self.assertNotIn("icmpSameSign", emit("%c = icmp ult i2 3, 1"))


class NegativeNarrowOperands(unittest.TestCase):
    def test_poison_and_undef_stay_distinct_at_narrow_widths(self):
        # `poison` and `undef` keep their kinds, so the Lean checker
        # defers the poison form and reads the `undef` form as word 0.
        self.assertIn("Instr.icmp (IcmpPred.ult) 1 Val.poison (Val.int 1 (1))",
                      emit("%c = icmp ult i1 poison, 1"))
        self.assertIn("Instr.icmp (IcmpPred.ult) 2 (Val.int 2 (1)) Val.poison",
                      emit("%c = icmp ult i2 1, poison"))
        self.assertIn("Instr.icmp (IcmpPred.ult) 8 Val.undef (Val.int 8 (1))",
                      emit("%c = icmp ult i8 undef, 1"))
        self.assertIn("Instr.icmp (IcmpPred.ult) 8 (Val.int 8 (5)) Val.poison",
                      emit("%c = icmp ult i8 5, poison"))

    def test_inttoptr_reads_modulo_source_width(self):
        # An `inttoptr` value is read modulo its source integer width,
        # so a narrow source cannot smuggle high bits into the
        # 64-bit pointer the checker compares.
        self.assertIn("Instr.icmp (IcmpPred.ult) IcmpType.ptr "
                      "(Val.int 64 (255)) (Val.reg \"b\")",
                      emit("%c = icmp ult ptr inttoptr (i8 255 to ptr), %b"))
        self.assertIn("Instr.icmp (IcmpPred.ult) IcmpType.ptr "
                      "(Val.int 64 (18446744073709551615)) (Val.reg \"b\")",
                      emit("%c = icmp ult ptr inttoptr (i64 -1 to ptr), %b"))


if __name__ == "__main__":
    unittest.main()
