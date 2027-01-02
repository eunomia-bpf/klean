"""Trailing comments must not decide instruction continuation.

`parse_fn_body` joins physical lines while brackets are unbalanced.
Counting brackets inside a `;` comment made the `add` below swallow
the `store` and `ret`, leaving a function with only the store (and
`read_only` plans). The comment-free spelling parsed correctly, so
the two spellings disagreed.
"""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(body):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     f"define i32 @f(ptr %p) {{\n{body}\n}}\n")
    return fn


def ops(fn):
    return [i["op"] for _, ins in fn["blocks"] for i in ins]


COMMENTED = """\
start:
  %x = add i32 0, 0 ; (
  store i32 1, ptr %p ; )
  ret i32 7
"""

PLAIN = """\
start:
  %x = add i32 0, 0
  store i32 1, ptr %p
  ret i32 7
"""


class CommentContinuation(unittest.TestCase):
    def test_comment_brackets_do_not_swallow_next_line(self):
        self.assertEqual(ops(parse(COMMENTED)), ["add", "store", "ret"])

    def test_commented_and_plain_spellings_agree(self):
        self.assertEqual(parse(COMMENTED)["blocks"], parse(PLAIN)["blocks"])
        self.assertNotIn("read_only", ssa.plans(parse(COMMENTED)))

    def test_quoted_semicolon_survives(self):
        # A semicolon inside a quoted metadata name is data, not a comment.
        fn = parse("""\
entry:
  %v = call i32 @ext(i32 1, metadata !"a;b")
  store i32 %v, ptr %p
  ret i32 %v
""")
        self.assertEqual(ops(fn), ["call", "store", "ret"])
        self.assertEqual(fn["blocks"][0][1][0]["args"][1], 'metadata !"a;b"')

    def test_genuine_multiline_instruction_still_joins(self):
        fn = parse("""\
entry:
  %v = call i32 @ext(i32 1,
    i32 2)
  ret i32 %v
""")
        self.assertEqual(ops(fn), ["call", "ret"])
        self.assertEqual(fn["blocks"][0][1][0]["args"], ["1", "2"])

    def test_multiline_instruction_with_comment_brackets(self):
        # Unbalanced brackets from a comment must not extend a joined call
        # past its real end, and a trailing comma inside a comment is not
        # a continuation either.
        fn = parse("""\
entry:
  %v = call i32 @ext(i32 1, ; [
    i32 2) ; ,
  ret i32 %v
""")
        self.assertEqual(ops(fn), ["call", "ret"])
        self.assertEqual(fn["blocks"][0][1][0]["args"], ["1", "2"])


if __name__ == "__main__":
    unittest.main()
