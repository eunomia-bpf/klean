"""Negative soundness tests for `ptrtoint (ptr @g to i64)` the other
suites do not pin: only the `i64` form of the constant expression emits
`Val.globAddr`, so a tagged global address can never be read as an
integer through a widened or narrowed spelling — every other width, a
trailing displacement, or an address-space-qualified pointer drops to
the `<unsupported>` register instead of guessing a flat address. The
`i64` form keeps its spelling with or without the closing parenthesis.
Each rejection is paired with the untampered `i64` form, so a change
that widens `lean_val`'s match breaks this file."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def emit(body, decl="define i64 @f(i64 %x)"):
    mod = f'target datalayout = "e-p:64:64-i64:64"\n{decl} {{\nentry:\n{body}\n}}\n'
    out = StringIO()
    for fn in K.iter_functions(mod):
        K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeGlobAddr(unittest.TestCase):
    def test_only_the_i64_form_emits_glob_addr(self):
        # The evaluator's address refusal is keyed on the `i64` spelling:
        # a width the semantics never reads must not be emitted as one.
        for spelling in ("ptrtoint (ptr @g to i32)", "ptrtoint (ptr @g to i128)",
                         "ptrtoint (ptr @g to i8)"):
            with self.subTest(spelling=spelling):
                self.assertEqual(K.lean_val(spelling), K.UNSUPPORTED, spelling)

    def test_trailing_displacement_or_addrspace_is_unsupported(self):
        # A displacement after the conversion, or an addrspace-qualified
        # pointer, is a different constant expression: it drops whole
        # instead of emitting the bare address of the global.
        for spelling in ("ptrtoint (ptr @g to i64) , i64 8",
                         "ptrtoint (ptr @g to i64) + 1",
                         "ptrtoint (ptr addrspace(1) @g to i64)"):
            with self.subTest(spelling=spelling):
                self.assertEqual(K.lean_val(spelling), K.UNSUPPORTED, spelling)

    def test_missing_closing_parenthesis_still_emits_glob_addr(self):
        # Operand splitting may drop the closing parenthesis; the `i64`
        # form still emits, never the unsupported register.
        for spelling in ("ptrtoint (ptr @g to i64", "ptrtoint (ptr @g to i64)"):
            with self.subTest(spelling=spelling):
                self.assertEqual(K.lean_val(spelling), '(Val.globAddr "g")')

    def test_emitted_uses_keep_the_address_form(self):
        # The address form is emitted in arithmetic and in `icmp`, where
        # the semantics rejects a tagged global address.
        self.assertIn('(Val.globAddr "g")', emit(
            "  %r = add i64 %x, ptrtoint (ptr @g to i64)\n  ret i64 %r"))
        self.assertIn('Instr.icmp (IcmpPred.eq) 64 (Val.globAddr "g") (Val.globAddr "h")',
                      emit("  %r = icmp eq i64 ptrtoint (ptr @g to i64), "
                           "ptrtoint (ptr @h to i64)\n  ret i64 %r"))

    def test_other_widths_emit_the_unsupported_register(self):
        # End to end, a narrowed `ptrtoint` in a body emits the
        # unsupported register, never `Val.globAddr` at the wrong width.
        out = emit("  %r = add i64 %x, ptrtoint (ptr @g to i32)\n  ret i64 %r")
        self.assertNotIn("(Val.globAddr", out)
        self.assertIn('(Val.reg "<unsupported>")', out)


if __name__ == "__main__":
    unittest.main()
