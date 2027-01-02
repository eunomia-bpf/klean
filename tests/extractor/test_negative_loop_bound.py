"""Negative soundness tests for inductive loop bounds the other
negative suites do not pin: the `digits` loop (divide by 10 until the
quotient is zero) gets a plan from the search, but a tampered guard or
recurrence must make the Lean checker reject the *untampered* plan
against the tampered function, and a tampered row (split, rank key,
budget, row index) must reject against the untampered function. The
guard tamper `%q != 0` -> `%i != 0` is the sharp case: the search
proposes a different plan for it, but the plan issued for the honest
guard does not check. The witness form (`= true` / `= false` by
kernel-checked decide, as in `test_negative_step_bound_ranks.py`)
keeps a process failure from passing as a rejection."""

import subprocess
import sys
import unittest
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K
import cache
import reduced_product as rp


def parse(op="udiv", rhs="10", guard="ne", lhs="%q", rhs2="0"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      "define i8 @digits(i64 %input) {\nentry:\n"
                      "  %seed = trunc i64 %input to i8\n  br label %loop\n"
                      "loop:\n"
                      "  %i = phi i8 [ %seed, %entry ], [ %q, %loop ]\n"
                      f"  %q = {op} i8 %i, {rhs}\n"
                      f"  %again = icmp {guard} i8 {lhs}, {rhs2}\n"
                      "  br i1 %again, label %loop, label %exit\n"
                      "exit:\n  ret i8 %q\n}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def witness(fn, plan, expect):
    code = ["import Solver.Certificate.InductiveBound\n", rp.HEADER,
            f"namespace Input0\n{emit(fn)}\nend Input0\n",
            f"theorem cert_0 : Solver.Certificate.InductiveBound.check "
            f"Input0.fn_{K.lean_symbol(fn['name'])} "
            f"({plan['rows']}) {plan['limit']} = {expect} := by decide +kernel\n"]
    cache.run_lean("".join(code), 1, cache.MEMORY_MIB)


def accept(fn, plan):
    witness(fn, plan, "true")


def reject(fn, plan):
    witness(fn, plan, "false")


class NegativeLoopBound(unittest.TestCase):
    def test_honest_digits_accepts(self):
        fn = parse()
        accept(fn, ssa.plans(fn)["loop_step_bounds"])

    def test_tampered_guard_rejected_by_honest_plan(self):
        # The search proposes a different (valid) plan for the tampered
        # guard, but the honest plan's bands are about the quotient.
        good = parse()
        plan = ssa.plans(good)["loop_step_bounds"]
        for kwargs in (dict(lhs="%i"), dict(guard="eq"), dict(guard="ult"),
                       dict(rhs2="1"), dict(op="sdiv"), dict(rhs="1")):
            with self.subTest(**kwargs):
                bad = parse(**kwargs)
                self.assertNotEqual(ssa.plans(bad).get("loop_step_bounds"), plan)
                reject(bad, plan)

    def test_tampered_rows_rejected(self):
        fn = parse()
        good = ssa.plans(fn)["loop_step_bounds"]
        rows = good["rows"]
        for tampered in (
            rows.replace('some ("q", [3])', 'some ("seed", [3])'),  # wrong rank key
            rows.replace('some ("q", [3])', 'none'),                 # rank dropped
            rows.replace('some ("q", [3])', 'some ("q", [2])'),      # split off by one
            rows.replace('⟨⟨"", "entry", [("input", none)]⟩, 15,',
                         '⟨⟨"", "entry", [("input", none)]⟩, 14,'),   # entry budget short
            rows.replace('⟨"loop", "loop", [("q", some ⟨1, 25⟩), '
                         '("seed", some ⟨0, 255⟩)]⟩, 9,',
                         '⟨"loop", "loop", [("q", some ⟨1, 25⟩), '
                         '("seed", some ⟨0, 255⟩)]⟩, 8,'),            # back-edge limit short
            rows.replace('⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, 2, 3',
                         '⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, 3, 2'),  # yes/no swap
        ):
            with self.subTest(rows=tampered):
                self.assertNotEqual(tampered, rows)
                reject(fn, {**good, "rows": tampered})

    def test_limit_short_by_one_is_rejected(self):
        fn = parse()
        good = ssa.plans(fn)["loop_step_bounds"]
        reject(fn, {**good, "limit": good["limit"] - 1})


if __name__ == "__main__":
    unittest.main()
