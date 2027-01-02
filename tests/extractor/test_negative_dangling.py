"""Negative soundness tests for dangling control-flow targets.

A `br`, `cbr` or `switch` naming a label no block defines still parses
verbatim (it is not demoted to `extram`), but the scalar searches must
propose no `step_bounds` for it: a budget over a jump that can never be
taken is not a bound on anything. Each rejection is paired with the
untampered target, which does get a budget. The fixtures are invalid
LLVM IR (dangling labels), so they stay on the plain `parse` path like
the other deliberately malformed fixtures.
"""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def module_text(body, decl="define i32 @f(i32 %x)"):
    return ('target datalayout = "e-p:64:64-i64:64"\n'
            f"{decl} {{\nentry:\n{body}\n}}\n")


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll(module_text(body, decl))[0]


class NegativeDanglingTargets(unittest.TestCase):
    def test_br_to_missing_label_kept_but_unbounded(self):
        fn = parse("  br label %nowhere")
        self.assertEqual(fn["blocks"][0][1][0], {"result": None, "op": "br",
                                                 "target": "%nowhere"})
        self.assertNotIn("step_bounds", ssa.plans(fn))
        self.assertEqual(ssa.returning_plans(fn), {})
        self.assertIn("step_bounds", ssa.plans(parse(
            "  br label %done\ndone:\n  ret i32 %x")))

    def test_cbr_arm_to_missing_label_unbounded(self):
        fn = parse("  br i1 %x, label %nowhere, label %done\ndone:\n  ret i32 %x")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "cbr")
        self.assertEqual(fn["blocks"][0][1][0]["t"], "%nowhere")
        self.assertNotIn("step_bounds", ssa.plans(fn))
        self.assertIn("step_bounds", ssa.plans(parse(
            "  br i1 %x, label %done, label %done\ndone:\n  ret i32 %x")))

    def test_switch_case_to_missing_label_unbounded(self):
        fn = parse("  switch i32 %x, label %done [ i32 1, label %nowhere ]\ndone:\n  ret i32 %x")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
        self.assertEqual(fn["blocks"][0][1][0]["cases"], [(1, "%nowhere")])
        self.assertNotIn("step_bounds", ssa.plans(fn))
        self.assertIn("step_bounds", ssa.plans(parse(
            "  switch i32 %x, label %done [ i32 1, label %done ]\ndone:\n  ret i32 %x")))

    def test_switch_default_to_missing_label_unbounded(self):
        fn = parse("  switch i32 %x, label %nowhere [ i32 1, label %done ]\ndone:\n  ret i32 %x")
        self.assertEqual(fn["blocks"][0][1][0]["default"], "%nowhere")
        self.assertNotIn("step_bounds", ssa.plans(fn))


if __name__ == "__main__":
    unittest.main()
