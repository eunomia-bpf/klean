#!/usr/bin/env python3
"""A trailing comment on a `define` header names no parameters.

The header is parsed from comment-stripped text, so a comment carrying a
phantom parameter, a brace, or a closing parenthesis cannot widen the
formal list or move the return type. Semicolons inside quoted names stay
data, and a header that never opened is still rejected.
"""
from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def parse(header):
    module = header + "\nentry:\n  ret i64 0\n}\n"
    return next(K.iter_functions(module))


def emit(header):
    out = StringIO()
    K.emit_lean_fn(out, parse(header))
    return out.getvalue()


HEADER = "define dso_local noundef i64 @strlen(ptr noundef %s) local_unnamed_addr #0 {"


class DefineHeaderCommentTest(unittest.TestCase):
    def test_phantom_parameter_comment(self):
        fn = parse(HEADER + " ; , i32 %unused)")
        self.assertEqual((fn["name"], fn["ret"], fn["ptypes"], fn["pnames"]),
                         ("strlen", "i64", ["ptr"], ["%s"]))
        self.assertEqual(emit(HEADER + " ; , i32 %unused)"), emit(HEADER))

    def test_comment_brace_and_paren(self):
        fn = parse("define i64 @f(i32 %a, i32 %b) { ; } ) , i64 %ghost")
        self.assertEqual((fn["name"], fn["ret"], fn["ptypes"], fn["pnames"]),
                         ("f", "i64", ["i32", "i32"], ["%a", "%b"]))

    def test_semicolon_in_quoted_name(self):
        fn = parse('define i64 @"weird;name"(i32 %a) { ; , i32 %unused)')
        self.assertEqual((fn["name"], fn["ptypes"], fn["pnames"]),
                         ('"weird;name"', ["i32"], ["%a"]))

    def test_comment_brace_and_phantom_in_fallback(self):
        # With the brace inside the comment the header takes the
        # params-spanning fallback; it must still read the stripped
        # signature, not the phantom parameter in the comment.
        fn = parse("define i64 @f(i32 %a) ; { , i32 %ghost")
        self.assertEqual((fn["name"], fn["ret"], fn["ptypes"], fn["pnames"]),
                         ("f", "i64", ["i32"], ["%a"]))


if __name__ == "__main__":
    unittest.main()
