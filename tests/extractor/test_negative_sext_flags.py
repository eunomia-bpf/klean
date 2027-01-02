"""Negative soundness tests for flag words on casts that carry no flags:
the Lean `sext` constructor has no flag field, so a flag word (`nneg`,
`nsw`, `nuw`) in the source-type position must degrade the instruction
to `extram` rather than be read as a guessed 32-bit source width with
the flag dropped; the same flag words on `zext` (which carries only
`nneg`) likewise degrade. Each rejection is paired with the flagless
emission, and with the legitimate flag form (`zext nneg`, `trunc nsw`)
that keeps its flag. The flagless `sext` and `zext` must keep their
declared widths verbatim, never be normalised."""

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


class NegativeSextFlags(unittest.TestCase):
    def test_flagged_sext_is_extram(self):
        # `sext` has no flag axis in the model: any flag word in the
        # source-type position is unmodelled, not a 32-bit guess.
        for flag in ("nneg", "nsw", "nuw"):
            fn = parse(f"  %v = sext {flag} i8 %x to i32\n  ret i32 %v")
            self.assertEqual(fn["blocks"][0][1][0]["op"], "extram", flag)
            out = emit(fn)
            self.assertIn('Instr.extram "other"', out, flag)
            self.assertNotIn("Instr.sext", out, flag)

    def test_flagless_sext_keeps_declared_widths(self):
        # The flagless form keeps both widths verbatim: 8 to 32, and a
        # narrowing form keeps its declared direction too.
        self.assertIn("Instr.sext 8 32 (Val.reg \"x\")",
                      emit(parse("  %v = sext i8 %x to i32\n  ret i32 %v")))
        self.assertIn("Instr.sext 32 8 (Val.reg \"x\")",
                      emit(parse("  %v = sext i32 %x to i8\n  ret i32 %v")))

    def test_flag_word_after_source_type_is_extram(self):
        # A flag written after the source type is not parsed as one
        # either: the instruction degrades rather than shifting widths.
        fn = parse("  %v = sext i8 nneg %x to i32\n  ret i32 %v")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")
        self.assertNotIn("Instr.sext", emit(fn))


class NegativeZextNonNnegFlags(unittest.TestCase):
    def test_nsw_and_nuw_on_zext_are_extram(self):
        # `zext` carries only `nneg`: `nsw`/`nuw` in the flag position
        # must not be dropped into a flagless extension.
        for flag in ("nsw", "nuw"):
            fn = parse(f"  %v = zext {flag} i8 %x to i32\n  ret i32 %v")
            self.assertEqual(fn["blocks"][0][1][0]["op"], "extram", flag)
            out = emit(fn)
            self.assertIn('Instr.extram "other"', out, flag)
            self.assertNotIn("Instr.zext", out, flag)

    def test_nneg_zext_keeps_flag(self):
        # The legitimate flag form keeps `nneg` as the flag argument.
        self.assertIn('Instr.zext 8 32 (Val.reg "x") true',
                      emit(parse("  %v = zext nneg i8 %x to i32\n  ret i32 %v")))
        out = emit(parse("  %v = zext i8 %x to i32\n  ret i32 %v"))
        self.assertIn('Instr.zext 8 32 (Val.reg "x")', out)
        self.assertNotIn('Instr.zext 8 32 (Val.reg "x") true', out)

    def test_trunc_flags_unaffected(self):
        # The `nsw`/`nuw` flag loop belongs to `trunc` alone and still
        # emits its fields after the fix.
        self.assertIn('Instr.trunc 32 8 (Val.reg "x") { nsw := true }',
                      emit(parse("  %v = trunc nsw i32 %x to i8\n  ret i32 %v")))


if __name__ == "__main__":
    unittest.main()
