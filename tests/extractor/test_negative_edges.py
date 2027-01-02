"""Negative soundness tests for edges the main negative suite does not pin:
atomic, compare-exchange and landingpad instructions must yield no plan at
all (plain or returning), poison/undef-defined stores must drop
`defined_stores`, and tampered step-bound limits, ranks and store operands
must be rejected by the Lean checkers.

Each rejection is paired with the untampered proposal or check it was
derived from, so the failure is attributable to the tampering.
"""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeUnmodelledOps(unittest.TestCase):
    def test_atomic_load_drops_all_plans(self):
        fn = parse("  %v = atomic load i32, ptr %p seq_cst, align 4\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        self.assertEqual(ssa.plans(fn), {})
        self.assertEqual(ssa.returning_plans(fn), {})

    def test_atomicrmw_and_cmpxchg_drop_all_plans(self):
        for body in ("  %r = atomicrmw add ptr %p, i32 1 seq_cst\n  ret i32 0",
                     "  %r = cmpxchg ptr %p, i32 0, i32 1 seq_cst seq_cst\n  ret i32 0"):
            fn = parse(body, decl="define i32 @f(ptr %p)")
            self.assertEqual(ssa.plans(fn), {}, body)
            self.assertEqual(ssa.returning_plans(fn), {}, body)

    def test_landingpad_drops_all_plans(self):
        fn = parse("  %lp = landingpad { i8*, i32 } cleanup\n  ret i32 0")
        self.assertEqual(ssa.plans(fn), {})
        self.assertEqual(ssa.returning_plans(fn), {})


class NegativeDefinedSources(unittest.TestCase):
    def test_poison_defined_store_drops_defined_stores(self):
        # A flagged-free `add` of poison is not a defined source, while the
        # same store of the parameter is.
        self.assertIn("defined_stores", ssa.plans(parse(
            "  store i32 %x, ptr %p\n  ret i32 %x", decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %y = add i32 poison, 1\n  store i32 %y, ptr %p\n  ret i32 %y",
            decl="define i32 @f(ptr %p)")))

    def test_undef_defined_store_drops_defined_stores(self):
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %y = add i32 undef, 1\n  store i32 %y, ptr %p\n  ret i32 %y",
            decl="define i32 @f(ptr %p)")))


class NegativeCheckerEdges(unittest.TestCase):
    def test_tampered_step_bound_rank_rejected(self):
        # Ranks are exact: inventing a rank for the entry block breaks the
        # longest-path budget the plan was built for.
        fn = parse("  %y = add i32 %x, 1\n  %z = mul i32 %y, 2\n  ret i32 %z")
        good = ssa.plans(fn)["step_bounds"]
        ssa.check([(dict(name=fn["name"]), emit(fn), {"step_bounds": good})])
        with self.assertRaises(Exception):
            ssa.check([(dict(name=fn["name"]), emit(fn),
                        {"step_bounds": {**good, "ranks": {"entry": 1}}})])

    def test_tampered_defined_stores_param_operand_rejected(self):
        # Storing a parameter instead of the loaded value must not satisfy
        # the defined-stores certificate proposed for the loaded version.
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        good = ssa.plans(fn)["defined_stores"]
        ssa.check([(dict(name=fn["name"]), emit(fn), {"defined_stores": good})])
        tampered = parse("  %v = load i32, ptr %p\n  store i32 %x, ptr %p\n  ret i32 %v",
                         decl="define i32 @f(ptr %p, i32 %x)")
        with self.assertRaises(Exception):
            ssa.check([(dict(name=fn["name"]), emit(tampered), {"defined_stores": good})])


if __name__ == "__main__":
    unittest.main()
