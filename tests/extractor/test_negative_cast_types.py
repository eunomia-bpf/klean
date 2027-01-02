"""Negative soundness tests for `zext`/`sext`/`trunc` sides that are not
integers: a floating-point or pointer side has no integer word to extend
or truncate, so the cast must stay `Instr.extram` instead of borrowing
`iw`'s default width and reading the operand as an integer word. Each
rejection is paired with the same instruction at integer widths, so a
refusal is attributable to the side type, not to the cast itself. The
Lean half of the pair lives in `tests/llvm/NegativeCastTypes.lean`."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


# Every non-integer side shape: float types, a pointer side, and a
# float destination. The pointer case includes an address space, and
# the float case includes the narrowest and widest spellings.
NON_INTEGER = (
    "%r = zext float %a to i64",
    "%r = zext half %a to i32",
    "%r = zext double %a to i64",
    "%r = sext float %a to i64",
    "%r = sext double %a to i32",
    "%r = trunc float %a to i32",
    "%r = trunc double %a to i64",
    "%r = trunc half %a to i8",
    "%r = zext i32 %x to float",
    "%r = zext i32 %x to double",
    "%r = sext i32 %x to half",
    "%r = trunc i64 %x to float",
    "%r = trunc i32 %x to double",
    "%r = zext ptr %p to i64",
    "%r = zext ptr %p to i32",
    "%r = sext ptr %p to i64",
    "%r = zext ptr addrspace(1) %p to i64",
    "%r = trunc i64 %x to ptr",
    "%r = trunc i32 %x to ptr",
    "%r = trunc i64 %x to ptr addrspace(1)",
)


class NegativeNonIntegerCasts(unittest.TestCase):
    def test_non_integer_sides_are_extram(self):
        # No non-integer side may emit a word cast, in either direction,
        # and the `nneg` flag must not rescue a float `zext` either.
        for line in NON_INTEGER:
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn('Instr.extram "non-integer cast"', out, line)
                self.assertNotIn("Instr.zext", out, line)
                self.assertNotIn("Instr.sext", out, line)
                self.assertNotIn("Instr.trunc", out, line)
        out = emit("%r = zext nneg float %a to i64")
        self.assertIn('Instr.extram "non-integer cast"', out)
        self.assertNotIn("Instr.zext", out)

    def test_integer_neighbours_still_emit(self):
        # The untampered integer neighbours keep their declared widths,
        # in both directions, so a refusal is the side type alone.
        self.assertIn('Instr.zext 32 64 (Val.reg "x")',
                      emit("%r = zext i32 %x to i64"))
        self.assertIn('Instr.sext 32 64 (Val.reg "x")',
                      emit("%r = sext i32 %x to i64"))
        self.assertIn('Instr.trunc 64 32 (Val.reg "x")',
                      emit("%r = trunc i64 %x to i32"))
        self.assertIn('Instr.zext 8 32 (Val.reg "x") true',
                      emit("%r = zext nneg i8 %x to i32"))
        self.assertIn('Instr.trunc 32 8 (Val.reg "x") { nuw := true }',
                      emit("%r = trunc nuw i32 %x to i8"))
        self.assertIn('Instr.zext 64 32 (Val.reg "x")',
                      emit("%r = zext i64 %x to i32"))


if __name__ == "__main__":
    unittest.main()
