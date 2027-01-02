"""`llvm.assume` is emitted as a step which changes nothing."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import forward
import ssa
import extract as K


def parse(callee):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define i64 @run(ptr %p, i64 %x) {\nentry:\n"
                     "  %c = icmp ult i64 %x, 8\n"
                     f"  call void @{callee}(i1 %c)\n"
                     "  %v = load i64, ptr %p, align 8\n"
                     "  ret i64 %v\n}\n")
    return fn


class Assume(unittest.TestCase):
    def test_local_step_checks(self):
        fn = parse("llvm.assume")
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        self.assertNotIn("llvm.assume", definition)
        call = fn["blocks"][0][1][1]
        self.assertTrue(forward.intrinsic(call))
        plans = ssa.plans(fn)
        self.assertIn("read_only", plans)
        self.assertIn("step_bounds", plans)
        ssa.check([(dict(name=fn["name"]), definition, plans)])

    def test_other_intrinsics_stay_calls(self):
        out = StringIO()
        K.emit_lean_fn(out, parse("llvm.other"))
        self.assertIn('Callee.fn "llvm.other"', out.getvalue())


if __name__ == "__main__":
    unittest.main()
