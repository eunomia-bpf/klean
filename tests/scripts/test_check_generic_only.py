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

    def test_char_literal_quote_does_not_open_string(self):
        # A `"` inside a char literal is not a string opener: the rest of
        # the line is still code and must be scanned.
        self.assertEqual(flagged(["def c : Char := '\"' def x := sorry"]), [1])
        self.assertEqual(flagged(["def c : Char := '\"'", "def x := sorry"]), [2])
        self.assertEqual(flagged([r"def c : Char := '\'' def x := sorry"]), [1])
        self.assertEqual(flagged([r"def c : Char := '\\' def x := sorry"]), [1])
        self.assertEqual(flagged(["def c : Char := 'a' def x := sorry"]), [1])
        self.assertEqual(flagged(["def c : Char := '\"' def ok := 1"]), [])


class KeepStringsTest(unittest.TestCase):
    """The kernel-hardcoding scan keeps string contents: a target-specific
    name inside a string literal is still a reference in the source."""

    HARDCODE = re.compile(
        r'\b(task_struct|mm_struct|vmlinux|printk)\b', re.IGNORECASE)

    def hardcode(self, lines):
        return [lineno for lineno, code in
                check_generic_only.lean_code_lines(lines, keep_strings=True)
                if self.HARDCODE.search(code)]

    def test_name_in_string_is_flagged(self):
        self.assertEqual(self.hardcode(['def s := "task_struct"']), [1])
        self.assertEqual(self.hardcode([r'def s := "a\" vmlinux"']), [1])

    def test_name_in_comment_is_not_flagged(self):
        self.assertEqual(self.hardcode(['-- task_struct', 'def s := "ok"']), [])
        self.assertEqual(self.hardcode(['/- mm_struct -/', 'def ok := 1']), [])
        self.assertEqual(
            self.hardcode(['/- outer', '/- inner', '-/', 'def ok := 1', '-/']), [])

    def test_delimiter_in_string_does_not_open_comment(self):
        self.assertEqual(self.hardcode(['def s := "/-"', 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode(['def s := "--"', 'def x := "printk"']), [2])

    def test_char_literal_quote_does_not_open_string(self):
        self.assertEqual(
            self.hardcode(["def c : Char := '\"' def s := \"vmlinux\""]), [1])
        self.assertEqual(
            self.hardcode(["def c : Char := '\"'", 'def s := "vmlinux"']), [2])
        self.assertEqual(self.hardcode([r"def c : Char := '\'' def s := \"ok\""]), [])


if __name__ == "__main__":
    unittest.main()
