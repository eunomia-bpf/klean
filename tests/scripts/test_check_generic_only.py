"""Regression tests for the Lean comment/string tracking in check_generic_only.

The guard must report a forbidden construct exactly where it appears in real
code: nested block comments keep their depth, and delimiters inside string
literals or line comments must not change the comment state.
"""

import ast
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import importlib.util

_spec = importlib.util.spec_from_file_location(
    "check_generic_only", ROOT / "scripts" / "check_generic_only.py")
# Loading the module runs its checks over the tree; it exits non-zero on any
# failure, so a successful import also proves the tree itself is clean.
check_generic_only = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(check_generic_only)

BAD_KW = re.compile(
    r'\b(sorry|admit|native_decide|bv_decide|partial\s+def|unsafe\s+def|'
    r'unsafe\s+theorem|implemented_by|@\[extern)\b|^\s*(axiom|opaque)\b')


def flagged(lines):
    return [lineno for lineno, code in check_generic_only.lean_code_lines(lines)
            if BAD_KW.search(code)]


class LeanCodeLinesTest(unittest.TestCase):
    def test_nested_block_comment_keeps_depth(self):
        self.assertEqual(
            flagged(["/- outer", "/- inner", "-/", "def x := sorry", "-/"]), [])
        self.assertEqual(
            flagged(["/- outer", "/- inner", "-/", "def ok := 1", "-/",
                     "def x := sorry"]), [6])

    def test_delimiter_in_string_does_not_open_comment(self):
        self.assertEqual(flagged(['def s := "/-"', "def x := sorry"]), [2])
        self.assertEqual(flagged(['def s := "--"', "def x := sorry"]), [2])
        self.assertEqual(flagged([r'def s := "a\" /-"', "def x := sorry"]), [2])

    def test_delimiter_in_string_does_not_close_comment(self):
        # Inside a block comment, `-/` still closes it (Lean has no string
        # awareness in comments), so the following line is real code.
        self.assertEqual(
            flagged(["/- comment", 'def s := "-/"', "def x := sorry", "-/"]), [3])

    def test_line_comment_delimiters_are_ignored(self):
        self.assertEqual(flagged(["-- note /-", "def x := sorry"]), [2])
        self.assertEqual(flagged(["-- sorry here", "def ok := 1"]), [])

    def test_open_and_close_on_one_line(self):
        self.assertEqual(flagged(["/- doc -/ def ok := 1", "def x := sorry"]), [2])
        self.assertEqual(flagged(["/- doc -/ def x := sorry"]), [1])
        self.assertEqual(flagged(["/- sorry -/", "def ok := 1"]), [])

    def test_forbidden_words_in_strings_and_comments_are_not_code(self):
        self.assertEqual(flagged(['def s := "sorry"', "def ok := 1"]), [])
        self.assertEqual(flagged(["partial def f := 1"]), [1])


if __name__ == "__main__":
    unittest.main()
