"""Negative soundness tests for `getelementptr` flag spellings the other
negative suites do not pin: `inbounds` alone was already accepted, but
`inrange(lo, hi)` -- the only spelling LLVM allows for a bounded index --
was never stripped, so the element type read back as `inrange(-1, 10) i32`
and the emit fell back to an unsized `Instr.gep (Ty.i 8) "<unsized>" []`
that drops the base, the element width and every index.  Flags in any
order, combined flags, and `inrange` beside another flag must all emit the
same checked `Instr.gep` as the flag-less form.  A malformed `inrange`
(non-integer bounds, or glued to the element type) must keep degrading to
the unsized fallback instead of being accepted as a flag.  Each positive
case is paired with the flag-less spelling so a flag that changes the
element type, the base or an index breaks this file."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def parse(gep):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      "define ptr @f(ptr %p) {\nentry:\n"
                      f"  %q = {gep}\n"
                      "  ret ptr %q\n"
                      "}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def body(gep):
    return emit(parse(gep))


PLAIN = 'body := Instr.gep (Ty.i 32) (Val.reg "p") ' \
        '[{ ty := (Ty.i 64), value := (Val.int 64 (1)) }]'


class NegativeGepFlags(unittest.TestCase):
    def test_plain_gep_is_checked(self):
        self.assertIn(PLAIN, body("getelementptr i32, ptr %p, i64 1"))

    def test_single_flags_match_plain(self):
        for gep in ("getelementptr inbounds i32, ptr %p, i64 1",
                    "getelementptr nuw i32, ptr %p, i64 1",
                    "getelementptr nusw i32, ptr %p, i64 1",
                    "getelementptr inrange(0, 4) i32, ptr %p, i64 1",
                    "getelementptr inrange(-1, 10) i32, ptr %p, i64 1",
                    "getelementptr inrange(0,4) i32, ptr %p, i64 1"):
            with self.subTest(gep=gep):
                self.assertIn(PLAIN, body(gep), gep)

    def test_combined_flags_in_any_order_match_plain(self):
        # The flag strip ran once per named flag, so `nuw inbounds` read
        # the element type as `inbounds i32` and degraded.
        for gep in ("getelementptr inbounds nuw i32, ptr %p, i64 1",
                    "getelementptr nuw inbounds i32, ptr %p, i64 1",
                    "getelementptr inbounds nusw i32, ptr %p, i64 1",
                    "getelementptr nusw inbounds i32, ptr %p, i64 1",
                    "getelementptr nuw nusw i32, ptr %p, i64 1",
                    "getelementptr inbounds inrange(0, 4) i32, ptr %p, i64 1",
                    "getelementptr inrange(0, 4) inbounds i32, ptr %p, i64 1",
                    "getelementptr inrange(-1, 10) nuw i32, ptr %p, i64 1",
                    "getelementptr nuw inrange(-1,10) nusw i32, ptr %p, i64 1"):
            with self.subTest(gep=gep):
                self.assertIn(PLAIN, body(gep), gep)

    def test_inrange_keeps_element_type_and_indices(self):
        # A two-step `inrange` GEP must keep both steps and the `i8`
        # element type, not fall back to a single unsized GEP.
        out = body("getelementptr inrange(0, 4) i8, ptr %p, i64 3, i32 1")
        self.assertIn('body := Instr.gep (Ty.i 8) (Val.reg "p") '
                      '[{ ty := (Ty.i 64), value := (Val.int 64 (3)) }, '
                      '{ ty := (Ty.i 32), value := (Val.int 32 (1)) }]',
                      out)

    def test_malformed_inrange_degrades(self):
        # A non-integer bound or a missing separator is not a flag: the
        # element type is unrecognised and the emit must stay the unsized
        # fallback rather than a guessed checked GEP.
        for gep in ("getelementptr inrange(x, 4) i32, ptr %p, i64 1",
                    "getelementptr inrange(0, y) i32, ptr %p, i64 1",
                    "getelementptr inrange(0, 4)i32, ptr %p, i64 1",
                    "getelementptr inrange(0) i32, ptr %p, i64 1"):
            with self.subTest(gep=gep):
                out = body(gep)
                self.assertIn('Instr.gep (Ty.i 8) (Val.reg "<unsized>") []',
                              out, gep)
                self.assertNotIn('(Ty.i 32) (Val.reg "p")', out, gep)

    def test_flag_does_not_leak_into_element_type(self):
        # The parsed element type must be the bare type, so downstream
        # layout resolution sees `i32`, not a flag-prefixed spelling.
        fn = parse("getelementptr inrange(-1, 10) i32, ptr %p, i64 1")
        self.assertEqual(fn["blocks"][0][1][0]["elem"], "i32")
        self.assertEqual(fn["blocks"][0][1][0]["steps"], [("i64", "1")])


if __name__ == "__main__":
    unittest.main()
