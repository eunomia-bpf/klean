"""Negative soundness tests for the flag axes of `zext`/`trunc`:
`nneg` must survive emission as the `true` argument (the Lean `zext`
tests the source sign bit, so dropping it would accept 128 at `i8`),
each `trunc` flag must survive as its own field (swapping `nsw`/`nuw`
would poison 128 and accept 256), both flags keep both fields, and a
flag written after the target type is not a flag at all — the
instruction degrades to `extram` rather than carrying a stray flag.
Each emission is paired with the flagless cast at the same widths."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeCastFlags(unittest.TestCase):
    def test_nneg_survives_as_true(self):
        # `nneg` is the third argument: dropping it would make the Lean
        # `zext` accept a sign-bit source instead of poisoning it.
        out = emit("%r = zext nneg i8 128 to i32")
        self.assertIn('Instr.zext 8 32 (Val.int 8 (128)) true', out)
        self.assertNotIn('Instr.zext 8 32 (Val.int 8 (128)) false', out)
        # A non-negative source keeps the same flag spelling.
        self.assertIn('Instr.zext 32 64 (Val.int 32 (2147483647)) true',
                      emit("%r = zext nneg i32 2147483647 to i64"))

    def test_flagless_zext_carries_no_flag(self):
        # Without `nneg` the emission has no flag argument at all, so the
        # Lean `zext` reads the source width and never poisons on sign.
        out = emit("%r = zext i8 128 to i32")
        self.assertIn('Instr.zext 8 32 (Val.int 8 (128))', out)
        self.assertNotIn(" true", out)

    def test_trunc_flags_keep_their_identity(self):
        # `nsw` and `nuw` are distinct obligations: 128 poisons only
        # under `nsw`, 256 only under `nuw`, so swapping the fields
        # would invert both verdicts.
        out = emit("%r = trunc nsw i32 300 to i8")
        self.assertIn('Instr.trunc 32 8 (Val.int 32 (300)) { nsw := true }', out)
        self.assertNotIn("nuw", out)
        out = emit("%r = trunc nuw i32 300 to i8")
        self.assertIn('Instr.trunc 32 8 (Val.int 32 (300)) { nuw := true }', out)
        self.assertNotIn("nsw", out)

    def test_both_flags_keep_both_fields(self):
        out = emit("%r = trunc nsw nuw i32 300 to i8")
        self.assertIn('{ nsw := true, nuw := true }', out)
        out = emit("%r = trunc nuw nsw i32 300 to i8")
        self.assertIn('{ nsw := true, nuw := true }', out)

    def test_flagless_trunc_carries_no_flags(self):
        out = emit("%r = trunc i32 300 to i8")
        self.assertIn('Instr.trunc 32 8 (Val.int 32 (300))', out)
        self.assertNotIn("nsw", out)
        self.assertNotIn("nuw", out)

    def test_flag_after_target_type_is_extram(self):
        # Flags belong before the source type; a trailing flag is not
        # parsed as one and the instruction must not be emitted with a
        # silently dropped or shifted flag.
        for line in ("%r = trunc i32 300 to i8, nuw",
                     "%r = zext i8 128 to i32, nneg"):
            out = emit(line)
            self.assertIn('Instr.extram "other"', out, line)
            self.assertNotIn("Instr.trunc", out, line)
            self.assertNotIn("Instr.zext", out, line)

    def test_signed_operand_spelling_kept_verbatim(self):
        # The Lean cast masks the written value to the source width, so
        # emission must keep `-1` rather than pre-masking it to 255.
        self.assertIn('Instr.zext 8 32 (Val.int 8 (-1)) true',
                      emit("%r = zext nneg i8 -1 to i32"))
        self.assertIn('Instr.trunc 32 8 (Val.int 32 (-1)) { nuw := true }',
                      emit("%r = trunc nuw i32 -1 to i8"))


if __name__ == "__main__":
    unittest.main()
