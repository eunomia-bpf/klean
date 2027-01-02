"""Negative soundness tests for the width-1 cast and special-operand axes
the other negative suites do not pin: an `i1` cast keeps only the low
bit at emission, so a sign-bit or `nneg` verdict at `i1` turns on that
one bit and a width-1 destination stays `Instr.trunc`/`Instr.zext`
instead of degrading to `extram`; and `undef`/`poison`/`null` memory
operands reach Lean verbatim as their own `Val` forms, never rewritten
to a register, a word 0, or `Val.undef`. Each emission is paired with
the ordinary-width or register-operand neighbour, so a guessed width
or a rewritten operand breaks this file."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


def emit_in_module(body):
    text = ('target datalayout = "e-p:64:64"\n'
            'define i64 @f(ptr %p, i64 %x) {\nentry:\n'
            f'{body}\n  ret i64 0\n}}\n')
    fn = K.parse_ll(text)[0]
    return K.emit_insn(fn["blocks"][0][1][0])


class NegativeWidth1Casts(unittest.TestCase):
    def test_i1_casts_keep_declared_widths(self):
        # An `i1` source or destination is a real width: the cast keeps
        # the declared `1`, never a guessed 32 or an `extram` refusal.
        cases = {
            "  %a = sext i1 %x to i64": "Instr.sext 1 64 (Val.reg \"x\")",
            "  %a = zext i1 %x to i64": "Instr.zext 1 64 (Val.reg \"x\")",
            "  %a = trunc i1 %x to i64": "Instr.trunc 1 64 (Val.reg \"x\")",
            "  %a = trunc i64 %x to i1": "Instr.trunc 64 1 (Val.reg \"x\")",
            "  %a = zext i64 %x to i1": "Instr.zext 64 1 (Val.reg \"x\")",
            "  %a = sext i64 %x to i1": "Instr.sext 64 1 (Val.reg \"x\")",
        }
        for line, want in cases.items():
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn(want, out)
                self.assertNotIn("Instr.extram", out)
        # A width-1 cast at a real width keeps its own width, not the
        # `i1` form.
        self.assertIn('Instr.trunc 32 64 (Val.reg "x")',
                      emit("  %a = trunc i32 %x to i64"))
        self.assertIn('Instr.zext 32 64 (Val.reg "x")',
                      emit("  %a = zext i32 %x to i64"))

    def test_i1_pointer_casts_keep_width_one(self):
        # The pointer-width admission keeps `i1` on both sides of a
        # pointer cast: `ptrtoint` to `i1` and `inttoptr` from `i1`
        # are modeled, not refused as degenerate.
        self.assertIn('Instr.ptrtoint 1 (Val.reg "p")',
                      emit_in_module("  %a = ptrtoint ptr %p to i1"))
        self.assertIn('Instr.zext 1 64 (Val.reg "x")',
                      emit_in_module("  %a = inttoptr i1 %x to ptr"))
        # Width 0 stays refused on both sides, as the cast-boundary
        # suite pins; `i1` is the narrowest admitted width.
        self.assertIn('Instr.extram "other"',
                      emit_in_module("  %a = ptrtoint ptr %p to i0"))
        self.assertIn('Instr.extram "other"',
                      emit_in_module("  %a = inttoptr i0 %x to ptr"))

    def test_width_zero_casts_are_verbatim_not_refused(self):
        # The Lean side collapses a width-0 source to word 0, so the
        # extractor emits the declared `0` instead of guessing a width
        # or refusing the cast.
        self.assertIn('Instr.trunc 64 0 (Val.reg "x")',
                      emit("  %a = trunc i64 %x to i0"))
        self.assertIn('Instr.zext 0 64 (Val.reg "x")',
                      emit("  %a = zext i0 %x to i64"))
        self.assertIn('Instr.sext 0 64 (Val.reg "x")',
                      emit("  %a = sext i0 %x to i64"))


class NegativeSpecialMemoryOperands(unittest.TestCase):
    def test_undef_poison_null_operands_are_verbatim(self):
        # A special value in either operand position reaches Lean as
        # its own `Val` form; rewriting it to a register or to word 0
        # would make the replay accept an address or value it must
        # reject or poison.
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") Val.undef 0',
                      emit("  store i32 undef, ptr %p"))
        self.assertIn('Instr.store (Ty.i 32) Val.undef (Val.reg "x") 0',
                      emit("  store i32 %x, ptr undef"))
        self.assertIn('Instr.store (Ty.i 32) Val.poison (Val.reg "x") 0',
                      emit("  store i32 %x, ptr poison"))
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") Val.poison 0',
                      emit("  store i32 poison, ptr %p"))
        self.assertIn('Instr.store (Ty.i 32) Val.null (Val.reg "x") 0',
                      emit("  store i32 %x, ptr null"))
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") Val.null 0',
                      emit("  store i32 null, ptr %p"))
        self.assertIn('Instr.load (Ty.i 32) Val.undef 0',
                      emit("  %a = load i32, ptr undef"))
        self.assertIn('Instr.load (Ty.i 32) Val.poison 0',
                      emit("  %a = load i32, ptr poison"))
        self.assertIn('Instr.load (Ty.i 32) Val.null 0',
                      emit("  %a = load i32, ptr null"))

    def test_register_operands_unchanged(self):
        # The ordinary register form keeps both operands, so a special
        # value above is attributable to the operand, not the shape.
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "x") 0',
                      emit("  store i32 %x, ptr %p"))
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0',
                      emit("  %a = load i32, ptr %p"))


if __name__ == "__main__":
    unittest.main()
