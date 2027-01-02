"""Negative soundness tests for `getelementptr` flags: every flag
spelling must reach the element type, so a flag-led `gep` keeps its
real element type and index instead of degrading to the unsized
`Instr.gep` a checker could not size. `inrange(lo, hi)` was missed by
the flag strip (it has arguments, so a bare-name match never fired),
and flags in a non-canonical order degraded the same way. Each
accepted spelling is paired with a tampered element type and with an
unrecognised flag, so the acceptance is attributable to the flag
strip and not to the `gep` shape."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeGepFlags(unittest.TestCase):
    def test_inrange_alone_keeps_element_type(self):
        # `inrange(0, 8)` carries arguments: stripping must consume
        # the whole parenthesised flag before reading `i8`, or the
        # element type is taken as the flag text and the `gep`
        # degrades to unsized.
        out = emit("%r = getelementptr inrange(0, 8) i8, ptr %p, i64 1")
        self.assertIn('Instr.gep (Ty.i 8) (Val.reg "p")', out)
        self.assertIn('value := (Val.int 64 (1))', out)
        self.assertNotIn("<unsized>", out)

    def test_inrange_with_inbounds_in_either_order(self):
        # Flag order is not canonical: both orders reach the element
        # type, so a single-pass strip in fixed order breaks one.
        for line in ("%r = getelementptr inbounds inrange(0, 8) i8, ptr %p, i64 1",
                     "%r = getelementptr inrange(0, 8) inbounds i8, ptr %p, i64 1"):
            out = emit(line)
            self.assertIn('Instr.gep (Ty.i 8) (Val.reg "p")', out, line)
            self.assertNotIn("<unsized>", out, line)

    def test_flags_in_any_order(self):
        # `nuw` before `inbounds`, and all four flags scrambled with a
        # signed `inrange` bound, keep the element type and index.
        out = emit("%r = getelementptr nuw inbounds i8, ptr %p, i64 1")
        self.assertIn('Instr.gep (Ty.i 8) (Val.reg "p")', out)
        self.assertNotIn("<unsized>", out)
        out = emit("%r = getelementptr nusw inrange(-4, 4) nuw inbounds i16, ptr %p, i32 2")
        self.assertIn('Instr.gep (Ty.i 16) (Val.reg "p")', out)
        self.assertIn('value := (Val.int 32 (2))', out)
        self.assertNotIn("<unsized>", out)

    def test_tampered_element_type_changes_emission(self):
        # Swapping the element type after the flags changes the
        # emitted type, so acceptance above is not a flag-blind
        # fallback to `i8`.
        out = emit("%r = getelementptr inbounds inrange(0, 8) i32, ptr %p, i32 1")
        self.assertIn('Instr.gep (Ty.i 32) (Val.reg "p")', out)
        self.assertNotIn("(Ty.i 8)", out)

    def test_unrecognised_flag_degrades_not_guessed(self):
        # A flag the strip does not know is not skipped: the element
        # type is read as flag text and the `gep` degrades to unsized
        # rather than being modelled under a guessed type.
        out = emit("%r = getelementptr bogus i8, ptr %p, i64 1")
        self.assertIn("(Val.reg \"<unsized>\")", out)
        self.assertNotIn('(Val.reg "p")', out)


if __name__ == "__main__":
    unittest.main()
