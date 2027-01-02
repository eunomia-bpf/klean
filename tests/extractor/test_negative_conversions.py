"""Negative soundness tests for conversion emission the main negative
suites do not pin: a conversion without a `to` destination, and a
`freeze` of a non-scalar type, must not be guessed into a typed
instruction; a narrowing `sext`/`zext` and a plain `trunc` keep their
declared widths and flags rather than being dropped or normalised.
Each rejection is paired with the well-formed emission."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeConversionEmission(unittest.TestCase):
    def test_missing_destination_is_extram(self):
        # A `sext` without a `to` has no destination width: it must not
        # be emitted at a guessed width.
        for kw in ("sext", "zext", "trunc"):
            fn = parse(f"  %v = {kw} i32 %x\n  ret i32 %v")
            self.assertEqual(fn["blocks"][0][1][0]["op"], "extram", kw)
            self.assertIn('Instr.extram "other"', emit(fn), kw)

    def test_narrowing_sext_keeps_declared_widths(self):
        # A `sext` to a narrower type keeps both widths verbatim; the
        # evaluator masks to the source width before extending.
        out = emit(parse("  %v = sext i32 %x to i8\n  ret i32 %v"))
        self.assertIn("Instr.sext 32 8 (Val.reg \"x\")", out)

    def test_identity_sext_is_not_dropped(self):
        out = emit(parse("  %v = sext i32 %x to i32\n  ret i32 %v"))
        self.assertIn("Instr.sext 32 32 (Val.reg \"x\")", out)

    def test_nneg_and_plain_zext_keep_flag(self):
        self.assertIn("Instr.zext 8 32 (Val.reg \"x\") true",
                      emit(parse("  %v = zext nneg i8 %x to i32\n  ret i32 %v")))
        out = emit(parse("  %v = zext i8 %x to i32\n  ret i32 %v"))
        self.assertIn("Instr.zext 8 32 (Val.reg \"x\")", out)
        self.assertNotIn("Instr.zext 8 32 (Val.reg \"x\") true", out)

    def test_nuw_trunc_keeps_flag(self):
        self.assertIn("Instr.trunc 32 8 (Val.reg \"x\") { nuw := true }",
                      emit(parse("  %v = trunc nuw i32 %x to i8\n  ret i32 %v")))
        out = emit(parse("  %v = trunc i32 %x to i8\n  ret i32 %v"))
        self.assertIn("Instr.trunc 32 8 (Val.reg \"x\")", out)
        self.assertNotIn("{ nuw := true }", out)

    def test_freeze_of_vector_type_falls_back_to_pointer(self):
        # A vector type has no scalar width in the model: it falls back
        # to the pointer tag, never a guessed integer width.
        out = emit(parse("  %v = freeze <4 x i32> %x\n  ret i32 %v"))
        self.assertIn("Instr.freeze Ty.ptr (Val.reg \"x\")", out)
        out = emit(parse("  %v = freeze i32 %x\n  ret i32 %v"))
        self.assertIn("Instr.freeze (Ty.i 32) (Val.reg \"x\")", out)


if __name__ == "__main__":
    unittest.main()
