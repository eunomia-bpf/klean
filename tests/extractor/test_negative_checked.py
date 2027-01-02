"""Negative soundness tests for `with.overflow` emission the main suites
do not pin: a checked intrinsic call carrying a trailing attachment or a
parameter attribute on an operand, or with an `undef` operand, must stay
a plain `Instr.call` instead of a tracked `Instr.checked` pair whose
overflow flag could be read as clean. Each rejection is paired with the
clean emission (and with the `poison` operand, which does stay checked),
so a change that widens the checked grammar breaks this file."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeCheckedTrailing(unittest.TestCase):
    def test_trailing_attachment_is_plain_call(self):
        # A bare `!dbg` attachment after the argument list is not
        # metadata the parser strips, so the call must not become a
        # tracked pair: the checked grammar admits only a bare call.
        for suffix in ("!dbg !1", "!tbaa !1"):
            line = (f"%r = call {{ i32, i1 }} @llvm.sadd.with.overflow.i32"
                    f"(i32 %a, i32 %b) {suffix}")
            out = emit(line)
            self.assertIn('Instr.call { callee := Callee.fn '
                          '"llvm.sadd.with.overflow.i32"', out, line)
            self.assertNotIn("Instr.checked", out, line)

    def test_clean_call_stays_checked(self):
        # The untampered form keeps the signedness, arithmetic and width.
        self.assertIn("Instr.checked .add true 32 (Val.reg \"a\") (Val.reg \"b\")",
                      emit("%r = call { i32, i1 } @llvm.sadd.with.overflow.i32"
                           "(i32 %a, i32 %b)"))
        self.assertIn("Instr.checked .mul false 64 (Val.reg \"a\") (Val.reg \"b\")",
                      emit("%r = call { i64, i1 } @llvm.umul.with.overflow.i64"
                           "(i64 %a, i64 %b)"))

    def test_parameter_attribute_is_plain_call(self):
        # A parameter attribute on an operand is not in the checked
        # operand grammar, so the call stays plain even though the
        # operand itself is a register.
        out = emit("%r = call { i32, i1 } @llvm.sadd.with.overflow.i32"
                   "(i32 noundef %a, i32 %b)")
        self.assertIn('Instr.call { callee := Callee.fn '
                      '"llvm.sadd.with.overflow.i32"', out)
        self.assertNotIn("Instr.checked", out)

    def test_undef_operand_is_plain_call(self):
        # `undef` is not a definable operand: the call stays plain
        # rather than binding a pair on the zero witness.
        for line in ("%r = call { i32, i1 } @llvm.sadd.with.overflow.i32"
                     "(i32 undef, i32 %b)",
                     "%r = call { i32, i1 } @llvm.sadd.with.overflow.i32"
                     "(i32 %a, i32 undef)"):
            out = emit(line)
            self.assertIn('Instr.call { callee := Callee.fn '
                          '"llvm.sadd.with.overflow.i32"', out, line)
            self.assertNotIn("Instr.checked", out, line)

    def test_poison_operand_stays_checked(self):
        # `poison` is a permitted operand kind and keeps its kind, so
        # the Lean semantics poisons both fields of the pair.
        self.assertIn("Instr.checked .add true 32 (Val.reg \"a\") Val.poison",
                      emit("%r = call { i32, i1 } @llvm.sadd.with.overflow.i32"
                           "(i32 %a, i32 poison)"))
        self.assertIn("Instr.checked .sub false 32 Val.poison (Val.int 32 (1))",
                      emit("%r = call { i32, i1 } @llvm.usub.with.overflow.i32"
                           "(i32 poison, i32 1)"))

    def test_width_one_pair_stays_checked(self):
        # The smallest pair width is still a checked pair, at its own
        # width, not normalised to a default width.
        self.assertIn("Instr.checked .add true 1 (Val.reg \"a\") (Val.reg \"b\")",
                      emit("%r = call { i1, i1 } @llvm.sadd.with.overflow.i1"
                           "(i1 %a, i1 %b)"))


if __name__ == "__main__":
    unittest.main()
