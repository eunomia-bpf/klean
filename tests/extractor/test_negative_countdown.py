"""Negative soundness tests for descending (`sgt` / `sub`) loops, which
the other negative suites do not pin: every loop there counts up from
zero under an unsigned guard. The untampered countdown is proposed a
`loop_step_bounds` plan, while flipping the guard to `ult` or widening
it to `sge`, or stepping by two, drops that plan entirely. Each
rejection is paired with the untampered proposal it was derived from."""

from io import StringIO
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def module_text(body, decl="define i32 @down(i32 %n)"):
    return ('target datalayout = "e-p:64:64-i64:64"\n'
            f"{decl} {{\nentry:\n{body}\n}}\n")


def parse(body, decl="define i32 @down(i32 %n)"):
    return K.parse_ll(module_text(body, decl))[0]


def llvm_asm():
    for name in ("clang", "clang-19"):
        if (path := shutil.which(name)):
            return path
    return None


def assert_valid_ir(case, text):
    clang = llvm_asm()
    if clang is None:
        case.skipTest("no clang available to verify the fixture")
    result = subprocess.run([clang, "-x", "ir", "-c", "-", "-o", os.devnull],
                            input=text, capture_output=True, text=True)
    if result.returncode != 0:
        case.fail(f"fixture is not valid LLVM IR ({clang} -x ir):\n"
                  f"{result.stderr.strip()}\n--- fixture ---\n{text}")


def valid_parse(case, body, decl="define i32 @down(i32 %n)"):
    text = module_text(body, decl)
    assert_valid_ir(case, text)
    return K.parse_ll(text)[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


BODY = """  br label %head
head:
  %i = phi i32 [ %n, %entry ], [ %next, %body ]
  %c = icmp sgt i32 %i, 0
  br i1 %c, label %body, label %done
body:
  %next = sub i32 %i, 1
  br label %head
done:
  ret i32 %i"""


class NegativeCountdown(unittest.TestCase):
    def test_untampered_countdown_is_proposed(self):
        # The signed `sgt` guard against zero with a step of one is a
        # rankable countdown: the proposer must keep its plan.
        fn = valid_parse(self, BODY)
        self.assertIn("loop_step_bounds", ssa.plans(fn))
        self.assertIn("Instr.icmp (IcmpPred.sgt) 32", emit(fn))

    def test_flipped_guard_drops_loop_plan(self):
        # An `ult` guard on a countdown is an ascending shape whose
        # start is never below zero: no loop plan may be proposed for
        # it, while the untampered form above keeps one.
        fn = valid_parse(self, BODY.replace("icmp sgt", "icmp ult"))
        self.assertNotIn("loop_step_bounds", ssa.plans(fn))

    def test_widened_guard_drops_loop_plan(self):
        # `sge` steps below zero and wraps, so the bound is not
        # re-established: the proposer must refuse the widened guard.
        fn = valid_parse(self, BODY.replace("icmp sgt", "icmp sge"))
        self.assertNotIn("loop_step_bounds", ssa.plans(fn))

    def test_step_two_drops_loop_plan(self):
        # A step of two overshoots an odd start into the signed-negative
        # word, so the stride no longer lands on the bound.
        fn = valid_parse(self, BODY.replace("sub i32 %i, 1", "sub i32 %i, 2"))
        self.assertNotIn("loop_step_bounds", ssa.plans(fn))

if __name__ == "__main__":
    unittest.main()
