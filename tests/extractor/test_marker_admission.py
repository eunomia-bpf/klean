"""Lifetime and `assume` markers are void calls that stay inside the function."""

from pathlib import Path
from io import StringIO
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(call):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define void @run(ptr %p) {\nentry:\n"
                     f"  {call}\n  ret void\n}}\n")
    return fn


def emitted(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue()


class MarkerAdmission(unittest.TestCase):
    def test_markers_are_local(self):
        for call in ("call void @llvm.lifetime.start.p0(i64 8, ptr %p)",
                     "call void @llvm.lifetime.end.p0(i64 8, ptr %p)",
                     "call void @llvm.assume(i1 true)"):
            with self.subTest(call=call):
                fn = parse(call)
                self.assertIn("ret := none", emitted(fn))
                self.assertIn("read_only", ssa.plans(fn))
                self.assertFalse(ssa.calls_out(fn))

    def test_memory_intrinsic_is_not_a_marker(self):
        fn = parse("call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 8, i1 false)")
        self.assertIn("ret := some", emitted(fn))
        self.assertNotIn("read_only", ssa.plans(fn))
        self.assertNotIn("returning_read_only", ssa.returning_plans(fn))


if __name__ == "__main__":
    unittest.main()
