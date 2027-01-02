"""Negative soundness tests for binary-operation flags the other
negative suites do not pin: a flag that an operation ignores must be
recorded verbatim for the Lean checker to dismiss (never dropped, and
never read as a rejection), a flag that applies must keep its own
field when spelled in any order or repeated, and a flag after the
type, an unknown flag word, or a surplus operand must degrade instead
of carrying a silently dropped or shifted flag. Each emission is
paired with the untampered flagless form at the same widths."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeInertFlags(unittest.TestCase):
    def test_bitwise_flags_recorded_verbatim(self):
        # `nsw`/`nuw`/`exact` on `and`/`xor`/`or` are inert: the checker
        # accepts every word under them, so dropping one here would
        # change nothing at runtime but hiding one would break the
        # pairing with the Lean negative suite that pins them.
        out = emit("%r = and nsw nuw i8 255, 255")
        self.assertIn("Instr.binop (BinOp.and) { nsw := true, nuw := true, "
                      "exact := false } 8 (Val.int 8 (255)) (Val.int 8 (255))", out)
        out = emit("%r = xor exact i8 255, 255")
        self.assertIn("Instr.binop (BinOp.xor) { nsw := false, nuw := false, "
                      "exact := true } 8 (Val.int 8 (255)) (Val.int 8 (255))", out)
        out = emit("%r = or exact i8 1, 2")
        self.assertIn("Instr.binop (BinOp.or) { nsw := false, nuw := false, "
                      "exact := true } 8 (Val.int 8 (1)) (Val.int 8 (2))", out)
        out = emit("%r = or nsw i8 1, 2")
        self.assertIn("Instr.binop (BinOp.or) { nsw := true, nuw := false, "
                      "exact := false } 8 (Val.int 8 (1)) (Val.int 8 (2))", out)

    def test_exact_on_add_sub_mul_recorded_verbatim(self):
        # `exact` is inert on `add`/`sub`/`mul` and on `shl`: the
        # emission keeps it as written so the checker, not the parser,
        # decides it promises nothing.
        for op, lhs, rhs in (("add", 1, 2), ("sub", 5, 3), ("mul", 2, 3)):
            with self.subTest(op=op):
                self.assertIn(f"Instr.binop (BinOp.{op}) {{ nsw := false, nuw := false, "
                              f"exact := true }} 8 (Val.int 8 ({lhs})) (Val.int 8 ({rhs}))",
                              emit(f"%r = {op} exact i8 {lhs}, {rhs}"))
        self.assertIn("Instr.binop (BinOp.shl) { nsw := false, nuw := false, "
                      "exact := true } 8 (Val.int 8 (1)) (Val.int 8 (1))",
                      emit("%r = shl exact i8 1, 1"))

    def test_inert_flags_on_divisions_recorded_verbatim(self):
        # `nsw`/`nuw` on a division are inert, and `disjoint` on a
        # division is inert: all three survive so the checker's
        # `exact`-only division gate sees the same flags as written.
        self.assertIn("Instr.binop (BinOp.udiv) { nsw := true, nuw := false, "
                      "exact := false } 8 (Val.int 8 (5)) (Val.int 8 (2))",
                      emit("%r = udiv nsw i8 5, 2"))
        self.assertIn("Instr.binop (BinOp.sdiv) { nsw := false, nuw := true, "
                      "exact := false } 8 (Val.int 8 (6)) (Val.int 8 (3))",
                      emit("%r = sdiv nuw i8 6, 3"))
        self.assertIn("Instr.binop (BinOp.urem) { nsw := true, nuw := true, "
                      "exact := false } 8 (Val.int 8 (7)) (Val.int 8 (3))",
                      emit("%r = urem nsw nuw i8 7, 3"))
        self.assertIn("Instr.binop (BinOp.shl) { nsw := false, nuw := false, "
                      "exact := false, disjoint := true } 8 (Val.int 8 (1)) (Val.int 8 (1))",
                      emit("%r = shl disjoint i8 1, 1"))

    def test_flagless_binary_carries_no_flags(self):
        # The untampered form: every flag field is present and false,
        # so a parser that only emitted fields it saw would break the
        # Lean record shape.
        out = emit("%r = add i8 1, 2")
        self.assertIn("Instr.binop (BinOp.add) { nsw := false, nuw := false, "
                      "exact := false } 8 (Val.int 8 (1)) (Val.int 8 (2))", out)
        self.assertNotIn("disjoint", out)
        self.assertNotIn("true", out)


class NegativeFlagIdentity(unittest.TestCase):
    def test_dual_flags_keep_their_identity_in_any_order(self):
        # `nsw` and `nuw` reject different tampered sums, so swapping
        # the fields would invert both verdicts in the checker.
        for line in ("%r = sub nuw nsw i8 5, 3", "%r = sub nsw nuw i8 5, 3"):
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn("{ nsw := true, nuw := true, exact := false } 8 "
                              "(Val.int 8 (5)) (Val.int 8 (3))", out)

    def test_repeated_flag_stays_one_flag(self):
        # A duplicated flag word is the same obligation written twice,
        # never a second flag: the emission keeps a single field.
        out = emit("%r = add nsw nsw i8 1, 2")
        self.assertIn("{ nsw := true, nuw := false, exact := false } 8 "
                      "(Val.int 8 (1)) (Val.int 8 (2))", out)
        self.assertNotIn("nuw := true", out)

    def test_disjoint_and_nsw_keep_their_fields(self):
        # `disjoint` on `or` and `nsw` on the same instruction are
        # independent obligations; both fields survive together.
        out = emit("%r = or disjoint nsw i8 1, 2")
        self.assertIn("{ nsw := true, nuw := false, exact := false, "
                      "disjoint := true } 8 (Val.int 8 (1)) (Val.int 8 (2))", out)


class NegativeFlagPosition(unittest.TestCase):
    def test_unknown_flag_word_is_extram(self):
        # An unrecognised word before the type is not a flag at all:
        # the instruction degrades rather than dropping the word and
        # emitting an unflagged operation.
        out = emit("%r = add foo i8 1, 2")
        self.assertIn('Instr.extram "other"', out)
        self.assertNotIn("Instr.binop", out)

    def test_flag_after_type_is_not_a_flag(self):
        # Flags belong before the type. A flag word after the type is
        # read as an operand, so the emission must not carry the flag
        # and must not present the word as a word.
        out = emit("%r = add i8 nsw 1, 2")
        self.assertIn("Instr.binop (BinOp.add) { nsw := false, nuw := false, "
                      "exact := false } 8", out)
        self.assertNotIn("nsw := true", out)
        self.assertNotIn("(Val.int 8 (1)) (Val.int 8 (2))", out)

    def test_surplus_or_missing_operand_is_extram(self):
        # Exactly two operands: a surplus operand must not be dropped
        # silently, and a missing one must not default to a word.
        for line in ("%r = add nsw i8 1, 2, 3", "%r = add nsw i8 1"):
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn('Instr.extram "other"', out)
                self.assertNotIn("Instr.binop", out)

    def test_signed_operand_spelling_kept_verbatim(self):
        # The Lean checker masks the written value to the width, so
        # emission must keep `-1` rather than pre-masking it to 255.
        self.assertIn("(Val.int 8 (-1)) (Val.int 8 (1))",
                      emit("%r = add nsw i8 -1, 1"))


if __name__ == "__main__":
    unittest.main()
