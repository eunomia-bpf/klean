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

    def test_malformed_assume_is_extram(self):
        # `llvm.assume` models a fact only as a result-free `void (i1)`
        # call with exactly one fully consumed operand. Every other
        # spelling is malformed IR, so it stays `extram` instead of
        # dropping to the no-op step.
        for call in ("call void @llvm.assume()",
                     "call void @llvm.assume(i1 true, i1 false)",
                     "call void @llvm.assume(i1 true false)",
                     "call void @llvm.assume(i8 %x)",
                     "call void @llvm.assume(i1 range(i1 0, 1) true)",
                     "%r = call void @llvm.assume(i1 %c)",
                     "call i1 @llvm.assume(i1 %c)"):
            with self.subTest(call=call):
                fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                                 "define i64 @run(ptr %p, i64 %x) {\nentry:\n"
                                 "  %c = icmp ult i64 %x, 8\n"
                                 f"  {call}\n"
                                 "  %v = load i64, ptr %p, align 8\n"
                                 "  ret i64 %v\n}\n")
                out = StringIO()
                K.emit_lean_fn(out, fn)
                definition = out.getvalue().partition("\ndef asmSites_")[0]
                self.assertNotIn("Instr.binop .add {} 32 (Val.int 32 0) (Val.int 32 0)", definition)
                self.assertNotIn("llvm.assume", definition)
                self.assertEqual(fn["blocks"][0][1][1]["op"], "extram")

    def test_range_constrained_assume_is_refused(self):
        # A declaration-carried `range` on the operand is recorded as
        # `call_ranges`; the no-op step would admit executions the
        # constraint excludes, so the call is refused instead.
        fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                         "declare void @llvm.assume(i1 range(i1 0, 1))\n"
                         "define i64 @run(ptr %p, i64 %x) {\nentry:\n"
                         "  %c = icmp ult i64 %x, 8\n"
                         "  call void @llvm.assume(i1 true) #1\n"
                         "  %v = load i64, ptr %p, align 8\n"
                         "  ret i64 %v\n}\n")
        call = fn["blocks"][0][1][1]
        self.assertTrue(call["call_ranges"])
        self.assertFalse(forward.intrinsic(call))
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        self.assertIn('Instr.extram "assume operand constraint"', definition)
        self.assertNotIn("Instr.binop .add {} 32 (Val.int 32 0) (Val.int 32 0)", definition)

    def test_other_intrinsics_stay_calls(self):
        out = StringIO()
        K.emit_lean_fn(out, parse("llvm.other"))
        self.assertIn('Callee.fn "llvm.other"', out.getvalue())


if __name__ == "__main__":
    unittest.main()
