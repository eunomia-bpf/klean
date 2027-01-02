"""Negative soundness tests for duplicate `switch` cases written in
different spellings, the masked-duplicate axis the other negative
suites do not pin: `parse_switch` masks every case value to its
declared width before recording it, and a second spelling of the same
masked value (`i8 256` and `i8 0`, `i8 -1` and `i8 255`, `i1 true`
and `i1 1`, `i32 -1` and `i32 4294967295`) must be refused the same
way a verbatim duplicate is, rather than kept as a second case that
first-match dispatch can never reach. A lone oversized case is still
accepted masked, so the refusal is attributable to the duplicate, not
to the spelling."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define void @f(i32 %x)"):
    return K.parse_ll(f"{decl} {{\nentry:\n  {body}\n}}\n")[0]


def term(body, decl="define void @f(i32 %x)"):
    return parse(body, decl)["blocks"][0][1][0]


class NegativeSwitchDuplicateSpellings(unittest.TestCase):
    def test_masked_duplicate_is_refused(self):
        # `i8 256` masks to 0, so pairing it with `i8 0` names the
        # same case twice: the second target is unreachable under
        # first-match dispatch, and the terminator must not be kept.
        for ty, wide, plain, decl in (
                ("i8", "256", "0", "define void @f(i8 %x)"),
                ("i8", "-1", "255", "define void @f(i8 %x)"),
                ("i32", "-1", "4294967295", None),
                ("i64", "-1", "18446744073709551615",
                 "define void @f(i64 %x)")):
            with self.subTest(ty=ty, wide=wide):
                t = term(f"switch {ty} %x, label %d "
                         f"[ {ty} {wide}, label %a {ty} {plain}, label %b ]",
                         decl or "define void @f(i32 %x)")
                self.assertEqual(t["op"], "extram")

    def test_boolean_spelling_duplicate_is_refused(self):
        # At `i1`, `true` is 1 and `false` is 0: a boolean case paired
        # with its numeric spelling is a duplicate, not a distinct case.
        for wide, plain in (("true", "1"), ("false", "0")):
            with self.subTest(wide=wide):
                t = term(f"switch i1 %x, label %d "
                         f"[ i1 {wide}, label %a i1 {plain}, label %b ]",
                         "define void @f(i1 %x)")
                self.assertEqual(t["op"], "extram")

    def test_verbatim_duplicate_is_still_refused(self):
        # The baseline the masked cases must match: the same literal
        # twice is refused, so masking cannot be the only way to hide
        # a duplicate.
        t = term("switch i32 %x, label %d "
                 "[ i32 1, label %a i32 1, label %b ]")
        self.assertEqual(t["op"], "extram")

    def test_lone_oversized_case_is_masked_not_refused(self):
        # A single case written past its width is sound once masked:
        # the refusal above comes from the second case, not the width.
        t = term("switch i8 %x, label %d [ i8 256, label %a ]",
                 "define void @f(i8 %x)")
        self.assertEqual(t["op"], "switch")
        self.assertEqual(t["cases"], [(0, "%a")])
        t = term("switch i8 %x, label %d [ i8 -1, label %a ]",
                 "define void @f(i8 %x)")
        self.assertEqual(t["op"], "switch")
        self.assertEqual(t["cases"], [(255, "%a")])

    def test_distinct_cases_are_accepted_in_written_order(self):
        # Distinct values keep their order, including a shared target
        # for two different values: only the value decides a duplicate.
        t = term("switch i32 %x, label %d "
                 "[ i32 2, label %a i32 1, label %b ]")
        self.assertEqual(t["op"], "switch")
        self.assertEqual(t["cases"], [(2, "%a"), (1, "%b")])
        t = term("switch i32 %x, label %d "
                 "[ i32 1, label %a i32 2, label %a ]")
        self.assertEqual(t["op"], "switch")
        self.assertEqual(t["cases"], [(1, "%a"), (2, "%a")])


if __name__ == "__main__":
    unittest.main()
