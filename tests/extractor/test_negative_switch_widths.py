"""Negative soundness tests for narrow `switch` widths the other negative
suites do not pin: a register selector narrower than 64 bits must be
truncated to its declared width before dispatch (never dispatched on the
stored word), an `i64` selector must not be truncated, and a constant
selector or case value past its width must be masked to that width at
emission (never kept as the oversized word or refused). Each emission is
paired with the untampered width, so a guessed narrowing or a dropped
masking breaks this file."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x, i8 %b, i1 %c)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeSwitchNarrowing(unittest.TestCase):
    def test_narrow_register_selector_is_truncated_before_dispatch(self):
        # The evaluator compares 64-bit words, so a register selector
        # narrower than 64 bits is narrowed immediately before dispatch:
        # a stored word of 256 must read as 0 at `i8`, not as 256.
        for ty, reg, bits, case in (("i1", "%c", 1, 1), ("i8", "%b", 8, 255),
                                    ("i32", "%x", 32, 1)):
            with self.subTest(ty=ty):
                fn = parse(f"  switch {ty} {reg}, label %d [ {ty} {case}, label %one ]\n"
                           "d:\n  ret i32 0\none:\n  ret i32 1")
                self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
                self.assertIn(f'body := Instr.trunc 64 {bits} (Val.reg "{reg[1:]}")',
                              emit(fn))
                self.assertIn('Term.switch (Val.reg "#switch.entry")', emit(fn))

    def test_i64_register_selector_is_not_truncated(self):
        # An `i64` selector already compares at the evaluator's width:
        # narrowing it would make a word past 32 bits read as its low
        # bits, so no trunc step is emitted for it.
        fn = parse("  switch i64 %x, label %d [ i64 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1",
                   decl="define i32 @f(i64 %x)")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
        self.assertNotIn("Instr.trunc", emit(fn))
        self.assertIn('Term.switch (Val.reg "x") "d"', emit(fn))

    def test_constant_selectors_are_masked_not_truncated(self):
        # A constant selector needs no narrowing step: it is masked to
        # its declared width at parse time, so `i8 256` is word 0 and
        # `i8 -1` is word 255, never the oversized literal.
        for ty, token, word in (("i1", "1", 1), ("i8", "256", 0),
                                ("i8", "-1", 255), ("i32", "-1", 4294967295),
                                ("i64", "-1", 18446744073709551615)):
            bits = int(ty[1:])
            with self.subTest(ty=ty, token=token):
                fn = parse(f"  switch {ty} {token}, label %d [ {ty} {token}, label %hit ]\n"
                           "d:\n  ret i32 0\nhit:\n  ret i32 1")
                self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
                self.assertEqual(fn["blocks"][0][1][0]["v"], str(word))
                self.assertEqual(fn["blocks"][0][1][0]["cases"],
                                 [(word, "%hit")])
                self.assertNotIn("Instr.trunc", emit(fn))
                self.assertIn(f'Term.switch (Val.int {bits} ({word}))', emit(fn))

    def test_case_values_are_masked_to_their_width(self):
        # A case value past its width masks to the same word as the
        # masked selector, so `i8 256` and `i1 2` are case 0, not cases
        # a selector could never read as.
        for ty, reg, case, word in (("i8", "%b", "256", 0), ("i1", "%c", "2", 0),
                                    ("i8", "%b", "-1", 255), ("i32", "%x", "-1", 4294967295)):
            with self.subTest(ty=ty, case=case):
                fn = parse(f"  switch {ty} {reg}, label %d [ {ty} {case}, label %hit ]\n"
                           "d:\n  ret i32 0\nhit:\n  ret i32 1")
                self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
                self.assertEqual(fn["blocks"][0][1][0]["cases"], [(word, "%hit")])
                self.assertIn(f"{{ value := {word}, target := \"hit\" }}", emit(fn))

    def test_empty_case_table_takes_the_default(self):
        # An empty table has no case to match: the switch stays a switch
        # on the default edge, never a refusal that drops the block.
        fn = parse("  switch i32 %x, label %d []\nd:\n  ret i32 0")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
        self.assertEqual(fn["blocks"][0][1][0]["cases"], [])
        self.assertIn('Term.switch (Val.reg "#switch.entry") "d" []', emit(fn))


if __name__ == "__main__":
    unittest.main()
