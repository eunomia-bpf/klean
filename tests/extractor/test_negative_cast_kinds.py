"""Negative soundness tests for cast operand kinds the flag suites do
not pin: a `poison` or `undef` operand of `trunc`, `sext`, `zext` (with
or without `nneg`) must stay `Val.poison` / `Val.undef` at emission --
never pre-defaulted to a word, which would let the Lean semantics
compute a concrete value the source never had. The widening direction
must also be preserved: a `sext`/`trunc`/`zext` spelling keeps its own
constructor, and a widening `trunc` (which the Lean semantics reads as
the identity on the masked value) must not be rewritten to `zext`.
Each emission is paired with the untampered literal neighbour."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeCastOperandKinds(unittest.TestCase):
    def test_poison_and_undef_stay_their_kind(self):
        # Only the semantics may read `undef` as word 0; the extractor
        # must not substitute a literal for either kind.
        cases = [
            ("%r = trunc i32 poison to i8", "Instr.trunc 32 8 Val.poison"),
            ("%r = trunc i32 undef to i8", "Instr.trunc 32 8 Val.undef"),
            ("%r = sext i8 poison to i32", "Instr.sext 8 32 Val.poison"),
            ("%r = sext i8 undef to i32", "Instr.sext 8 32 Val.undef"),
            ("%r = zext i8 poison to i32", "Instr.zext 8 32 Val.poison"),
            ("%r = zext i8 undef to i32", "Instr.zext 8 32 Val.undef"),
            ("%r = zext nneg i8 poison to i32", "Instr.zext 8 32 Val.poison true"),
            ("%r = zext nneg i8 undef to i32", "Instr.zext 8 32 Val.undef true"),
        ]
        for line, body in cases:
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn(body, out)
                self.assertNotIn("(Val.int", out)

    def test_flagged_trunc_of_poison_keeps_kind_and_flag(self):
        # The flag must survive on a poison operand exactly as on a
        # literal: dropping it would compute instead of deferring.
        out = emit("%r = trunc nsw nuw i32 poison to i8")
        self.assertIn("Instr.trunc 32 8 Val.poison { nsw := true, nuw := true }", out)
        self.assertNotIn("(Val.int", out)

    def test_cast_constructors_are_not_swapped(self):
        # A `sext` keeps its sign extension; a `trunc` keeps its
        # truncation, including the widening form the semantics treats
        # as the identity on the masked value.
        self.assertIn("Instr.sext 8 32 (Val.int 8 (255))",
                      emit("%r = sext i8 255 to i32"))
        self.assertIn("Instr.trunc 32 8 (Val.int 32 (300))",
                      emit("%r = trunc i32 300 to i8"))
        out = emit("%r = trunc i8 255 to i32")
        self.assertIn("Instr.trunc 8 32 (Val.int 8 (255))", out)
        self.assertNotIn("Instr.zext", out)
        self.assertNotIn("Instr.sext", out)

    def test_literal_neighbours_keep_their_values(self):
        # The untampered neighbours emit the literal at the source width
        # with the same constructors, so a refusal is attributable to
        # the operand kind, not to the cast shape.
        self.assertIn("Instr.trunc 32 8 (Val.int 32 (300)) { nuw := true }",
                      emit("%r = trunc nuw i32 300 to i8"))
        self.assertIn("Instr.zext 8 32 (Val.int 8 (128)) true",
                      emit("%r = zext nneg i8 128 to i32"))
        self.assertIn("Instr.sext 8 32 (Val.int 8 (255))",
                      emit("%r = sext i8 255 to i32"))


if __name__ == "__main__":
    unittest.main()
