"""Negative soundness tests for the declared width of a `load`/`store`:
the access must keep the pointee type verbatim, so the Lean replay sizes
the access by that type and not by the value's written width. A wide
literal stored through a narrow type keeps its `i64` spelling (the Lean
store masks at the type width), a narrow type keeps its own width, an
`align` tail is dropped rather than becoming an alignment obligation,
and a non-byte-multiple type keeps its exact width. Each emission is
paired with the same access at the width that fits."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeLoadStoreWidth(unittest.TestCase):
    def test_store_keeps_pointee_width_and_wide_literal(self):
        # A wide literal through an `i8` pointee stays a wide literal:
        # masking happens in the Lean store at the type width, so
        # emission must not pre-wrap 300 to 44.
        out = emit("store i8 300, ptr %p")
        self.assertIn("Instr.store (Ty.i 8) (Val.reg \"p\") (Val.int 64 (300)) 0", out)
        self.assertNotIn("(Val.int 64 (44))", out)
        # A narrow type keeps its own width, never widened to the
        # literal's spelling.
        self.assertIn("Instr.store (Ty.i 16) (Val.reg \"p\") (Val.reg \"x\") 0",
                      emit("store i16 %x, ptr %p"))
        self.assertNotIn("Ty.i 32", emit("store i16 %x, ptr %p"))

    def test_load_keeps_pointee_width(self):
        # A non-byte-multiple load keeps its exact width: the Lean load
        # reads `typeSize` bytes and masks to the bit width.
        self.assertIn('Instr.load (Ty.i 24) (Val.reg "p") 0',
                      emit("%r = load i24, ptr %p"))
        self.assertIn('Instr.load (Ty.i 1) (Val.reg "p") 0',
                      emit("%r = load i1, ptr %p"))
        self.assertNotIn("Ty.i 32", emit("%r = load i24, ptr %p"))

    def test_align_tail_is_dropped_not_an_obligation(self):
        # An `align` tail on a load or store is dropped: the emitted
        # access carries no align argument, so a misaligned address
        # inside the block is not rejected on alignment grounds.
        out = emit("%r = load i32, ptr %p, align 8")
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0', out)
        self.assertNotIn(" 8", out.split("Instr.load", 1)[1])
        out = emit("store i32 %x, ptr %p, align 4")
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "x") 0', out)
        self.assertNotIn(" 4", out.split("Instr.store", 1)[1])

    def test_wide_neighbour_keeps_its_width(self):
        # The wide access next to the narrow ones keeps its own type,
        # so a width swap is attributable to the tampered access.
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.int 64 (300)) 0',
                      emit("store i32 300, ptr %p"))
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0',
                      emit("%r = load i32, ptr %p"))


if __name__ == "__main__":
    unittest.main()
