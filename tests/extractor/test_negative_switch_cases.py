"""Negative soundness tests for tampered `switch` case tables the other
negative suites do not pin: a case table that drops an arm, duplicates a
case value (including one that only duplicates after masking), names a
case in a different integer type than the selector, uses a selector
wider than the 64-bit comparison width, or carries trailing junk after
the table must never be lowered to a `Term.switch` whose dispatch the
checker could accept. Each degrades to `Instr.extram` with
`Term.unreachable`, exactly as a well-formed switch does not. Each
rejection is paired with the well-formed table it was tampered from, so
a refusal is attributable to the tampering, not to `switch` being
unmodelled."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def first_op(fn):
    return fn["blocks"][0][1][0]["op"]


def assert_extram(test, body, decl="define i32 @f(i32 %x)"):
    with test.subTest(body=body):
        fn = parse(body, decl)
        test.assertEqual(first_op(fn), "extram")
        out = emit(fn)
        test.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
        test.assertIn("Term.unreachable", out)
        test.assertNotIn("Term.switch", out)


class NegativeSwitchCaseTable(unittest.TestCase):
    def test_well_formed_switch_stays_a_switch(self):
        # The untampered table: two distinct cases, one default, all
        # in the selector's type.
        fn = parse("  switch i32 %x, label %d [ i32 1, label %a "
                   "i32 2, label %b ]\n"
                   "d:\n  ret i32 0\na:\n  ret i32 1\nb:\n  ret i32 2")
        self.assertEqual(first_op(fn), "switch")
        self.assertEqual(fn["blocks"][0][1][0]["cases"],
                         [(1, "%a"), (2, "%b")])
        self.assertIn('Term.switch (Val.reg "#switch.entry") "d"',
                      emit(fn))

    def test_duplicate_case_value_is_extram(self):
        # Two cases for the same value: the dispatch would be
        # ambiguous, so the whole terminator is refused.
        assert_extram(self,
                      "  switch i32 %x, label %d [ i32 1, label %a "
                      "i32 1, label %b ]\n"
                      "d:\n  ret i32 0\na:\n  ret i32 1\nb:\n  ret i32 2")

    def test_duplicate_only_after_masking_is_extram(self):
        # `i8 1` and `i8 257` are distinct tokens but the same word
        # after masking to 8 bits: the duplicate check runs on the
        # masked value, not the token.
        assert_extram(self,
                      "  switch i8 %b, label %d [ i8 1, label %a "
                      "i8 257, label %b ]\n"
                      "d:\n  ret i32 0\na:\n  ret i32 1\nb:\n  ret i32 2",
                      decl="define i32 @f(i8 %b)")

    def test_case_in_wrong_type_is_extram(self):
        # A case named in a different integer type than the selector
        # cannot be compared at the selector's width.
        assert_extram(self,
                      "  switch i32 %x, label %d [ i8 1, label %a ]\n"
                      "d:\n  ret i32 0\na:\n  ret i32 1")
        assert_extram(self,
                      "  switch i8 %b, label %d [ i32 1, label %a ]\n"
                      "d:\n  ret i32 0\na:\n  ret i32 1",
                      decl="define i32 @f(i8 %b)")

    def test_selector_wider_than_64_is_extram(self):
        # `Term.switch` compares 64-bit words: an `i128` selector (or
        # case) has no width in the model, so it is refused outright.
        assert_extram(self,
                      "  switch i128 %x, label %d [ i128 1, label %a ]\n"
                      "d:\n  ret i32 0\na:\n  ret i32 1",
                      decl="define i32 @f(i128 %x)")
        assert_extram(self,
                      "  switch i128 1, label %d [ i128 1, label %a ]\n"
                      "d:\n  ret i32 0\na:\n  ret i32 1")

    def test_trailing_junk_after_table_is_extram(self):
        # Junk after the closing bracket is not part of the table:
        # the whole terminator is refused rather than truncated.
        assert_extram(self,
                      "  switch i32 %x, label %d [ i32 1, label %a ] junk\n"
                      "d:\n  ret i32 0\na:\n  ret i32 1")

    def test_missing_default_is_extram(self):
        # A switch with cases but no default label has no fallthrough
        # edge for unmatched selectors.
        assert_extram(self,
                      "  switch i32 %x [ i32 1, label %a ]\n"
                      "d:\n  ret i32 0\na:\n  ret i32 1")


if __name__ == "__main__":
    unittest.main()
