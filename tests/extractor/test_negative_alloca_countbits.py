"""Negative soundness tests for the declared count width of `alloca`:
a non-`i64` count must carry its width as the `Instr.alloca` suffix, so
the Lean count read masks at the declared width instead of at 64. A
literal overflowing the declared width is emitted verbatim (never
normalised to the wrapped value at emission), a negative count keeps its
sign, and the suffix survives `align` tails and register counts. Each
emission is paired with the `i64` neighbour, which takes no suffix."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeAllocaCountBits(unittest.TestCase):
    def test_narrow_count_emits_width_suffix(self):
        # The width suffix is what tells the Lean read to mask at 32
        # rather than at the default 64.
        out = emit("%p = alloca i32, i32 2")
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 32 2)) 32", out)
        self.assertNotIn("Instr.alloca (Ty.i 32) (some (Val.int 32 2)) }", out)
        self.assertIn('Instr.alloca (Ty.i 32) (some (Val.reg "n")) 32',
                      emit("%p = alloca i32, i32 %n, align 8"))
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.reg \"n\")) 32",
                      emit("%p = alloca i32, i32 %n"))

    def test_i64_count_takes_no_suffix(self):
        # Width 64 is the default: no third argument is emitted.
        out = emit("%p = alloca i32, i64 2")
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 2))", out)
        self.assertNotIn("Instr.alloca (Ty.i 32) (some (Val.int 64 2)) 64", out)
        out = emit("%p = alloca i32, i64 %n")
        self.assertIn('Instr.alloca (Ty.i 32) (some (Val.reg "n"))', out)

    def test_overflowing_narrow_literal_stays_verbatim(self):
        # `2 ^ 32 + 1` at `i32` must not be normalised to 1 (or to 0 for
        # `2 ^ 32`): the Lean read masks it, so emission keeps the value.
        out = emit("%p = alloca i32, i32 4294967297")
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 32 4294967297)) 32", out)
        self.assertNotIn("(Val.int 32 1)", out)
        out = emit("%p = alloca i32, i32 4294967296")
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 32 4294967296)) 32", out)
        self.assertNotIn("(Val.int 32 0)", out)
        # The maximum 32-bit count stays a count at its own width.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 32 4294967295)) 32",
                      emit("%p = alloca i32, i32 4294967295"))

    def test_negative_and_narrow_counts_keep_sign(self):
        # `-1` is emitted as a signed literal, never as the wrapped
        # 255/4294967295 the unsigned read will compute.
        out = emit("%p = alloca i32, i8 -1")
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 8 (-1))) 8", out)
        self.assertNotIn("(Val.int 8 255)", out)
        out = emit("%p = alloca i32, i32 -1")
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 32 (-1))) 32", out)
        self.assertNotIn("(Val.int 32 4294967295)", out)
        # Width `1` counts are real widths, not degenerate `extram`s.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 1 1)) 1",
                      emit("%p = alloca i32, i1 1"))
        self.assertNotIn("Instr.extram", emit("%p = alloca i32, i1 1"))


if __name__ == "__main__":
    unittest.main()
