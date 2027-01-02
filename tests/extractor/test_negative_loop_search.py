"""Negative soundness tests for the cyclic step-bound search
(`Solver.Certificate.LoopBound.bound`) the other negative suites do
not pin: the `digits` loop in `test_negative_loop_bound.py` exercises
the inductive-bound checker, but the worklist search that issues a
peak for a loop it can unroll exactly is never tampered here. The
counting loop below (0, then +1 while `next < 10`) gets a peak of
52 from the search at fuel 22; one visit of fuel short, a zero step,
a signed guard that is already false, or a tampered recurrence or
limit must make the Lean checker refuse the honest peak, while the
untampered loop at the honest fuel is accepted. The witness form
(`= some 52` / `= none` by kernel-checked decide) keeps a process
failure from passing as a rejection."""

import sys
import unittest
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K
import cache
import reduced_product as rp


def parse(step=1, guard="ult", limit=10):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      "define i8 @count() {\nentry:\n"
                      "  br label %head\nhead:\n"
                      "  %i = phi i8 [ 0, %entry ], [ %next, %body ]\n"
                      "  br label %body\nbody:\n"
                      f"  %next = add i8 %i, {step}\n"
                      f"  %again = icmp {guard} i8 %next, {limit}\n"
                      "  br i1 %again, label %head, label %exit\n"
                      "exit:\n  ret i8 %next\n}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def witness(fn, fuel, rhs):
    code = ["import Solver.Certificate.LoopBound\n", rp.HEADER,
            f"namespace Input0\n{emit(fn)}\nend Input0\n",
            f"theorem cert_0 : Solver.Certificate.LoopBound.bound "
            f"Input0.fn_{K.lean_symbol(fn['name'])} {fuel} = {rhs} "
            f" := by decide +kernel\n"]
    cache.run_lean("".join(code), 1, cache.MEMORY_MIB)


def accept(fn, fuel, rhs="some 52"):
    witness(fn, fuel, rhs)


def reject(fn, fuel):
    witness(fn, fuel, "none")


class NegativeLoopSearch(unittest.TestCase):
    def test_honest_loop_accepts(self):
        fn = parse()
        accept(fn, 22)
        accept(fn, 30)

    def test_fuel_one_short_is_rejected(self):
        # The worklist needs one more visit than 21 to price the exit
        # visit; below the threshold no bound is issued at all.
        fn = parse()
        reject(fn, 21)
        reject(fn, 0)

    def test_zero_step_is_rejected(self):
        # A zero step never leaves the guard true, so the worklist
        # never reaches the exit and no fuel suffices.
        reject(parse(step=0), 30)

    def test_signed_guard_already_false_accepts_shorter_peak(self):
        # `sgt` against 10 is false on the first visit, so the search
        # prices only the entry path: a shorter peak, not none.
        accept(parse(guard="sgt"), 4, "some 7")
        reject(parse(guard="sgt"), 3)

    def test_recurrence_tamper_changes_the_peak(self):
        # Doubling the step halves the iterations: the honest peak
        # 52 is not a sound claim about the tampered loop, and fuel
        # 22 still prices it at 27.
        accept(parse(step=2), 22, "some 27")

    def test_limit_tamper_changes_the_peak(self):
        # One more iteration of limit exhausts the fuel that was
        # exact for the honest loop; with more fuel the peak grows.
        reject(parse(limit=11), 22)
        accept(parse(limit=11), 40, "some 57")
        accept(parse(limit=9), 20, "some 47")


if __name__ == "__main__":
    unittest.main()
