"""Negative soundness tests for memory-intrinsic name dispatch at the
extractor boundary: the Lean checker rejects a memory intrinsic by
name, so the extractor must emit the tampered callee verbatim and never
normalise it to a parseable overload.

The untampered `p0`/`i32`/`i64` forms (`.inline` included) emit the
same four-argument call the checker parses; a `p1` address space, a
`p0.p1` pair, a non-byte width, a trailing suffix or a lookalike
`llvm.memsetx` name stays exactly as written, so
`MemIntrinsic.parse` rejects it and `isMemName` keeps it out of the
void-call fallthrough. A returning `memmove` keeps its return type.
"""

import sys
import unittest
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K


def parse(body, decl="define void @f(ptr %p, ptr %q)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def call_line(text, callee):
    for line in text.splitlines():
        if callee in line:
            return line.strip()
    raise AssertionError(f"no emitted call to {callee} in:\n{text}")


class NegativeMemDispatch(unittest.TestCase):
    def test_parseable_overloads_emit_verbatim(self):
        good = [
            ("llvm.memset.p0.i32", "call void @llvm.memset.p0.i32(ptr %p, i8 65, i32 4, i1 false)"),
            ("llvm.memset.inline.p0.i64", "call void @llvm.memset.inline.p0.i64(ptr %p, i8 65, i64 4, i1 false)"),
            ("llvm.memcpy.p0.p0.i64", "call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 8, i1 false)"),
            ("llvm.memcpy.inline.p0.p0.i32", "call void @llvm.memcpy.inline.p0.p0.i32(ptr %q, ptr %p, i32 4, i1 false)"),
            ("llvm.memmove.p0.p0.i32", "call void @llvm.memmove.p0.p0.i32(ptr %q, ptr %p, i32 4, i1 false)"),
        ]
        for callee, call in good:
            with self.subTest(callee=callee):
                line = call_line(emit(parse(f"{call}\n  ret void")), callee)
                self.assertIn(f'Callee.fn "{callee}"', line)
                self.assertEqual(line.count("(Val."), 4, line)

    def test_unparsed_names_are_not_normalised(self):
        bad = [
            "llvm.memset.p1.i32",
            "llvm.memcpy.p0.p1.i32",
            "llvm.memset.p0.i16",
            "llvm.memcpy.p0.p0.i8",
            "llvm.memset.p0.i32.extra",
            "llvm.memsetx.p0.i32",
            "llvm.memmove.inline.p0.p0.i32",
        ]
        for callee in bad:
            with self.subTest(callee=callee):
                decl = "define void @f(ptr %p, ptr %q)"
                if callee.startswith("llvm.memcpy") or callee.startswith("llvm.memmove"):
                    call = f"call void @{callee}(ptr %q, ptr %p, i32 4, i1 false)"
                elif callee == "llvm.memset.p0.i16":
                    call = f"call void @{callee}(ptr %p, i8 65, i16 4, i1 false)"
                elif callee == "llvm.memcpy.p0.p0.i8":
                    call = f"call void @{callee}(ptr %q, ptr %p, i8 4, i1 false)"
                else:
                    call = f"call void @{callee}(ptr %p, i8 65, i32 4, i1 false)"
                line = call_line(emit(parse(f"{call}\n  ret void", decl)), callee)
                # The tampered name reaches the checker unchanged: it is
                # not rewritten to a `p0`/`i32`/`i64` overload.
                self.assertIn(f'Callee.fn "{callee}"', line)
                self.assertNotIn('Callee.fn "llvm.memset.p0.i32"', line)
                self.assertNotIn('Callee.fn "llvm.memcpy.p0.p0.i32"', line)
                self.assertNotIn('Callee.fn "llvm.memmove.p0.p0.i32"', line)

    def test_returning_memmove_keeps_return_type(self):
        line = call_line(emit(parse(
            "  %v = call i32 @llvm.memmove.p0.p0.i32(ptr %q, ptr %p, i32 4, i1 false)\n"
            "  ret void")), "llvm.memmove.p0.p0.i32")
        self.assertIn("ret := some (Ty.i 32)", line)


if __name__ == "__main__":
    unittest.main()
