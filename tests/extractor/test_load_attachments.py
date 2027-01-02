"""Keep semantic load attachments visible to the translation validator."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import extract
import tv


def load(suffix, ty="i32", result="i32"):
    ir = (f"define {result} @f(ptr %p) {{\nentry:\n  %v = load {ty}, ptr %p, align 4{suffix}\n"
          f"  ret {ty} %v\n}}\n")
    return next(extract.iter_functions(ir))


class LoadAttachments(unittest.TestCase):
    def test_plain_and_diagnostic(self):
        for suffix in ("", ", !dbg !1", ", !annotation !2, !dbg !1", ",\n  !dbg !1",
                       "\n  , !dbg !1"):
            with self.subTest(suffix=suffix):
                fn = load(suffix)
                self.assertNotIn("attachments", fn["blocks"][0][1][0])
                if ",\n" not in suffix:
                    self.assertEqual(tv.direct_load(fn), "%p")

    def test_semantic(self):
        for name in ("range", "noundef", "nonnull", "align", "dereferenceable", "unknown-kind"):
            for suffix in (f", !{name} !0", f", !dbg !1, !{name} !0", f"\n  , !{name} !0"):
                with self.subTest(suffix=suffix):
                    fn = load(suffix)
                    self.assertEqual(fn["blocks"][0][1][0]["attachments"], [name])
                    self.assertIsNone(tv.direct_load(fn))

    def test_inline_and_split_nodes(self):
        for suffix in (", !noundef !{}", ",\n  !range !0"):
            with self.subTest(suffix=suffix):
                self.assertIsNone(tv.direct_load(load(suffix)))

    def test_quoted_operand(self):
        ir = 'define i32 @f() {\nentry:\n  %v = load i32, ptr @"a, !range !0"\n  ret i32 %v\n}\n'
        self.assertNotIn("attachments", next(extract.iter_functions(ir))["blocks"][0][1][0])


if __name__ == "__main__":
    unittest.main()
