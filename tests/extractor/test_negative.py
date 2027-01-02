"""Negative soundness tests: tampered instructions, operands, returns,
loop bounds and locks must be rejected by the plan proposers and by the
Lean checkers, never silently accepted.

Each test pins a pair (untampered accepted, tampered rejected) so the
rejection is attributable to the tampering, not to a wholesale refusal.
"""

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


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativePlanProposals(unittest.TestCase):
    def test_store_drops_read_only(self):
        self.assertIn("read_only", ssa.plans(parse("  %v = load i32, ptr %p\n  ret i32 %v",
                                                    decl="define i32 @f(ptr %p)")))
        self.assertNotIn("read_only", ssa.plans(parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                                                      decl="define i32 @f(ptr %p)")))

    def test_external_call_drops_plain_plans(self):
        self.assertIn("step_bounds", ssa.plans(parse("  %y = add i32 %x, 1\n  ret i32 %y")))
        self.assertEqual(ssa.plans(parse("  %r = call i32 @ext(i32 %x)\n  ret i32 %r")), {})
        self.assertIn("returning_read_only", ssa.returning_plans(parse("  %r = call i32 @ext(i32 %x)\n  ret i32 %r")))

    def test_poison_store_drops_defined_stores(self):
        self.assertIn("defined_stores", ssa.plans(parse("  store i32 %x, ptr %p\n  ret i32 %x",
                                                        decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertNotIn("defined_stores", ssa.plans(parse("  store i32 poison, ptr %p\n  ret i32 0",
                                                           decl="define i32 @f(ptr %p)")))

    def test_load_after_store_drops_access_order(self):
        # A load before any store is ordered; a load after a store is not
        # proved independent of the store, so the plan must disappear.
        self.assertIn("access_order", ssa.plans(parse("  %v = load i32, ptr %p\n  store i32 %x, ptr %p\n  ret i32 %v",
                                                      decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertNotIn("access_order", ssa.plans(parse("  store i32 %x, ptr %p\n  %v = load i32, ptr %p\n  ret i32 %v",
                                                         decl="define i32 @f(ptr %p, i32 %x)")))

    def test_non_entry_first_block_drops_all_plans(self):
        fn = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                        "define i32 @g(i32 %x) {\nstart:\n  ret i32 %x\n}\n")[0]
        self.assertEqual(ssa.plans(fn), {})

    def test_call_between_store_and_load_drops_plain_plans(self):
        self.assertIn("defined_stores", ssa.plans(parse("  store i32 %x, ptr %p\n  %v = load i32, ptr %p\n  ret i32 %v",
                                                        decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertEqual(ssa.plans(parse("  store i32 %x, ptr %p\n  %r = call i32 @ext(i32 %x)\n  %v = load i32, ptr %p\n  ret i32 %v",
                                         decl="define i32 @f(ptr %p, i32 %x)")), {})

    def test_barrier_template_rejected(self):
        fn = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                        'define i32 @f(ptr %p) {\nentry:\n'
                        '  call void asm sideeffect "mfence", "~{memory}"()\n'
                        '  %v = load i32, ptr %p\n  ret i32 %v\n}\n')[0]
        self.assertEqual(ssa.plans(fn), {})
        # Only the step bound counts an assembly statement; no memory claim admits it.
        self.assertEqual(set(ssa.returning_plans(fn)), {"returning_step_bounds"})


class NegativeLeanChecks(unittest.TestCase):
    def test_tampered_step_bound_limit_rejected(self):
        fn = parse("  %y = add i32 %x, 1\n  ret i32 %y")
        good = ssa.plans(fn)["step_bounds"]
        ssa.check([(dict(name=fn["name"]), emit(fn), {"step_bounds": good})])
        with self.assertRaises(Exception):
            ssa.check([(dict(name=fn["name"]), emit(fn),
                        {"step_bounds": {**good, "limit": good["limit"] - 1}})])

    def test_tampered_defined_stores_key_rejected(self):
        fn = parse("  store i32 %x, ptr %p\n  ret i32 %x", decl="define i32 @f(ptr %p, i32 %x)")
        good = ssa.plans(fn)["defined_stores"]
        ssa.check([(dict(name=fn["name"]), emit(fn), {"defined_stores": good})])
        with self.assertRaises(Exception):
            ssa.check([(dict(name=fn["name"]), emit(fn),
                        {"defined_stores": {**good, "registers": ["z"]}})])

    def test_tampered_residual_rejected(self):
        # Dropping the load premise (`residual`) must not satisfy the
        # defined-stores certificate proposed for the load version.
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        good = ssa.plans(fn)["defined_stores"]
        ssa.check([(dict(name=fn["name"]), emit(fn), {"defined_stores": good})])
        with self.assertRaises(Exception):
            ssa.check([(dict(name=fn["name"]), emit(fn),
                        {"defined_stores": {**good, "residual": []}})])

    def test_tampered_store_operand_rejected(self):
        # Storing an undefined operand must not satisfy the defined-stores
        # certificate proposed for the version storing the loaded value.
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        good = ssa.plans(fn)["defined_stores"]
        tampered = parse("  %v = load i32, ptr %p\n  store i32 %x, ptr %p\n  ret i32 %v",
                         decl="define i32 @f(ptr %p)")
        with self.assertRaises(Exception):
            ssa.check([(dict(name=fn["name"]), emit(tampered), {"defined_stores": good})])


if __name__ == "__main__":
    unittest.main()
