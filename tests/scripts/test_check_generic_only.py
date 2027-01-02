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
    r'\b(sorry|admit|sorryAx|native_decide|bv_decide|partial\s+def|unsafe\s+def|'
    r'unsafe\s+theorem|implemented_by|@\[extern)\b|^\s*(axiom|opaque)\b')


def flagged(lines):
    return [lineno for lineno, code in check_generic_only.lean_code_lines(lines)
            if BAD_KW.search(code)]


class LayerTest(unittest.TestCase):
    def test_lower_layers(self):
        for layer in check_generic_only.LOWER:
            for code in ("import Solver.EndToEnd", "public import Solver.EndToEnd.Dispatch",
                         "import all\n Solver.EndToEnd.LinkedPointer"):
                self.assertTrue(list(check_generic_only.check_layer(f"{layer}/New", code)))

    def test_no_endtoend_import_allowlist(self):
        check = check_generic_only.check_layer
        edge = "import Solver.EndToEnd.ReadOnly"
        self.assertTrue(list(check("CallGraph/ReadOnly", edge)))
        self.assertTrue(list(check("Llvm/ReducedProduct", "import Solver.EndToEnd.SSA")))
        self.assertTrue(list(check("CallGraph/Linked", "import Solver.EndToEnd.LinkedPointer")))
        self.assertFalse(list(check("CallGraph/ReadOnly", "import Solver.Flow.ReadOnly")))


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

    def test_char_literal_does_not_open_string(self):
        self.assertEqual(flagged(["def c := '\"'", "def x := sorry"]), [2])
        self.assertEqual(flagged(["def c := '\\''", "def x := sorry"]), [2])
        self.assertEqual(flagged(["def c := '\\\\'", "def x := sorry"]), [2])
        self.assertEqual(flagged([r"def c := '\u0022'", "def x := sorry"]), [2])
        self.assertEqual(flagged([r"def c := '\x22'", "def x := sorry"]), [2])
        self.assertEqual(flagged(["def c := 'a'", "def x := sorry"]), [2])
        # A forbidden construct after a char literal on the same line is code.
        self.assertEqual(flagged(["def c := '\"'; def x := sorry"]), [1])
        self.assertEqual(flagged(["def c := 'a' -- sorry", "def ok := 1"]), [])

    def test_prime_identifier_does_not_swallow_rest_of_line(self):
        # `h'` ends an identifier; the following `--`, string, and block
        # comment delimiters must still take effect.
        self.assertEqual(flagged(["have h' := x -- sorry"]), [])
        self.assertEqual(flagged(["have h' := x -- sorry", "def x := sorry"]), [2])
        self.assertEqual(flagged(['have h\' := "sorry"']), [])
        self.assertEqual(flagged(['have h\' := "sorry"', "def x := sorry"]), [2])
        self.assertEqual(flagged(["have h' := /- sorry -/ 1"]), [])
        self.assertEqual(flagged(["have h' := /- outer /- inner -/ -/ def x := sorry"]), [1])
        self.assertEqual(
            flagged(["have h' := /- outer", "/- inner", "-/", "def ok := 1",
                     "-/", "def x := sorry"]), [6])
        self.assertEqual(flagged(["let x' := 1 -- sorry"]), [])

    def test_forbidden_words_in_strings_and_comments_are_not_code(self):
        self.assertEqual(flagged(['def s := "sorry"', "def ok := 1"]), [])
        self.assertEqual(flagged(["partial def f := 1"]), [1])

    def test_sorryAx_axiom_reference_is_forbidden(self):
        # `sorryAx` is the axiom `sorry` elaborates to: naming it directly
        # bypasses a `sorry`-only textual check while still depending on a
        # non-standard axiom, so the guard must flag it as code.
        self.assertEqual(flagged(["example : True := sorryAx"]), [1])
        self.assertEqual(flagged(["theorem t : True := sorryAx True"]), [1])
        self.assertEqual(flagged(['def s := "sorryAx"']), [])
        self.assertEqual(flagged(["-- sorryAx in a comment"]), [])
        self.assertEqual(flagged(["/- sorryAx in a comment -/"]), [])
        self.assertEqual(flagged(["def mySorryAx := 1"]), [])
        self.assertEqual(flagged(["def sorryAx2 := 1"]), [])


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

    def test_char_literal_does_not_open_string(self):
        self.assertEqual(self.hardcode(["def c := '\"'", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode(["def c := '\\''", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode(["def c := '\\\\'", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode([r"def c := '\u0022'", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode([r"def c := '\x22'", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode(["def c := 'a'", 'def x := "vmlinux"']), [2])

    def test_prime_identifier_keeps_string_and_comment_state(self):
        self.assertEqual(self.hardcode(["let x' := \"vmlinux\""]), [1])
        self.assertEqual(self.hardcode(["have h' := x -- vmlinux"]), [])
        self.assertEqual(self.hardcode(["have h' := \"vmlinux\""]), [1])
        self.assertEqual(self.hardcode(["have h' := /- vmlinux -/ 1"]), [])


if __name__ == "__main__":
    unittest.main()
