"""The whole-build SSA replay checks step budgets for counted loops."""

from io import StringIO
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(bound):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define void @count(ptr %p) {\nentry:\n"
                     "  %n = load i32, ptr %p, align 4\n"
                     "  br label %loop\n"
                     "loop:\n"
                     "  %i = phi i32 [ 0, %entry ], [ %next, %loop ]\n"
                     "  %next = add nuw i32 %i, 1\n"
                     f"  %more = icmp ult i32 %next, {bound}\n"
                     "  br i1 %more, label %loop, label %done\n"
                     "done:\n"
                     "  ret void\n}\n")
    return fn


class LoopStepSweep(unittest.TestCase):
    def test_counted_loop_is_checked(self):
        # The limit may come from memory: the counter itself ranks the loop.
        for bound in ("8", "%n"):
            with self.subTest(bound=bound):
                fn = parse(bound)
                plans = ssa.plans(fn)
                self.assertNotIn("step_bounds", plans)
                plan = plans[ssa.LOOPS]
                out = StringIO()
                K.emit_lean_fn(out, fn)
                definition = out.getvalue().partition("\ndef asmSites_")[0]
                row = dict(name=fn["name"])
                ssa.check([(row, definition, {ssa.LOOPS: plan})])
                with self.assertRaises(subprocess.CalledProcessError):
                    ssa.check([(row, definition, {ssa.LOOPS: dict(plan, limit=1)})])

    def test_counted_loop_with_calls_is_checked(self):
        fn, = K.parse_ll("declare i32 @get()\n"
                         "define void @count() {\nentry:\n  br label %loop\n"
                         "loop:\n  %i = phi i32 [ 0, %entry ], [ %next, %loop ]\n"
                         "  %v = call i32 @get()\n"
                         "  %next = add nuw i32 %i, 1\n"
                         "  %more = icmp ult i32 %next, %v\n"
                         "  br i1 %more, label %loop, label %done\n"
                         "done:\n  ret void\n}\n")
        self.assertNotIn(ssa.LOOPS, ssa.plans(fn))
        plan = ssa.returning_plans(fn)[ssa.RETURNING_LOOPS]
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        row = dict(name=fn["name"])
        ssa.check([(row, definition, {ssa.RETURNING_LOOPS: plan})])
        with self.assertRaises(subprocess.CalledProcessError):
            ssa.check([(row, definition, {ssa.RETURNING_LOOPS: dict(plan, limit=1)})])

    def test_counted_loop_with_assembly_is_checked(self):
        # No calls: the statement alone puts the loop on the returning machine.
        fn, = K.parse_ll("define void @count() {\nentry:\n  br label %loop\n"
                         "loop:\n  %i = phi i32 [ 0, %entry ], [ %next, %loop ]\n"
                         '  call void asm sideeffect "mfence", "~{memory}"()\n'
                         "  %next = add nuw i32 %i, 1\n"
                         "  %more = icmp ult i32 %next, 8\n"
                         "  br i1 %more, label %loop, label %done\n"
                         "done:\n  ret void\n}\n")
        self.assertNotIn(ssa.LOOPS, ssa.plans(fn))
        plan = ssa.returning_plans(fn)[ssa.RETURNING_LOOPS]
        self.assertTrue(plan["assembly"])
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        row = dict(name=fn["name"])
        ssa.check([(row, definition, {ssa.RETURNING_LOOPS: plan})])
        with self.assertRaises(subprocess.CalledProcessError):
            ssa.check([(row, definition, {ssa.RETURNING_LOOPS: dict(plan, limit=1)})])

    def test_uncounted_loop_has_no_proposal(self):
        fn, = K.parse_ll("define void @spin(ptr %p) {\nentry:\n  br label %loop\n"
                         "loop:\n  %v = load volatile i32, ptr %p\n"
                         "  %more = icmp ne i32 %v, 0\n"
                         "  br i1 %more, label %loop, label %done\n"
                         "done:\n  ret void\n}\n")
        self.assertNotIn(ssa.LOOPS, ssa.plans(fn))


if __name__ == "__main__":
    unittest.main()
