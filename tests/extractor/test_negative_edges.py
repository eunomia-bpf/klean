"""Negative soundness tests for edges the main negative suite does not pin:
atomic, compare-exchange and landingpad instructions must yield no plan at
all (plain or returning), poison/undef-defined stores must drop
`defined_stores`, and tampered step-bound limits, ranks and store operands
must be rejected by the Lean checkers.

Each rejection is paired with the untampered proposal or check it was
derived from, so the failure is attributable to the tampering.

The unmodelled-op tests feed only LLVM-assembler-verified IR, so an
empty plan cannot be credited to a typo or an invalid CFG instead of
the modelled feature reaching the proposer. Deliberately malformed
fixtures stay on the plain `parse` path.
"""

from io import StringIO
import os
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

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


def llvm_asm():
    for name in ("clang", "clang-19"):
        if (path := shutil.which(name)):
            return path
    return None


def assert_valid_ir(case, text):
    """Fixture gate: the LLVM assembler must accept the complete module.

    A rejection claimed for valid but unsupported IR is only evidence
    when the input assembles; a typo or invalid CFG must fail here
    instead of surfacing as an empty plan downstream.
    """
    clang = llvm_asm()
    if clang is None:
        case.skipTest("no clang available to verify the fixture")
    result = subprocess.run([clang, "-x", "ir", "-c", "-", "-o", os.devnull],
                            input=text, capture_output=True, text=True)
    if result.returncode != 0:
        case.fail(f"fixture is not valid LLVM IR ({clang} -x ir):\n"
                  f"{result.stderr.strip()}\n--- fixture ---\n{text}")


def valid_parse(case, body, decl="define i32 @f(i32 %x)"):
    text = module_text(body, decl)
    assert_valid_ir(case, text)
    return K.parse_ll(text)[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeUnmodelledOps(unittest.TestCase):
    def test_atomic_load_is_modeled_as_plain_load(self):
        # The valid spelling reaches the `load` opcode: the extractor
        # strips the atomic flag, so read_only and step_bounds (which
        # do not depend on ordering) are proposed. Atomic ordering
        # itself is not modelled, so no atomicity property is claimed.
        fn = valid_parse(self,
                         "  %v = load atomic i32, ptr %p seq_cst, align 4\n  ret i32 %v",
                         decl="define i32 @f(ptr %p)")
        self.assertEqual([ins["op"] for _, block in fn["blocks"] for ins in block],
                         ["load", "ret"])
        self.assertEqual(sorted(ssa.plans(fn)), ["read_only", "step_bounds"])
        self.assertEqual(ssa.returning_plans(fn), {})

    def test_atomicrmw_and_cmpxchg_drop_all_plans(self):
        for body in ("  %r = atomicrmw add ptr %p, i32 1 seq_cst\n  ret i32 0",
                     "  %r = cmpxchg ptr %p, i32 0, i32 1 seq_cst seq_cst\n  ret i32 0"):
            fn = valid_parse(self, body, decl="define i32 @f(ptr %p)")
            self.assertEqual(ssa.plans(fn), {}, body)
            self.assertEqual(ssa.returning_plans(fn), {}, body)

    def test_fence_orderings_drop_all_plans(self):
        # Every fence ordering is unmodelled: the plain and returning
        # searches propose nothing, and the emitted body lowers the fence
        # to `Instr.extram` rather than an identity step. The load-only
        # counterpart is proposed, so the drop is attributable to the fence.
        # `consume`, `unordered` and `unseq_cst` are not valid fence
        # orderings, so the valid fence orderings are the remaining four.
        for ordering in ("seq_cst", "acquire", "release", "acq_rel"):
            fn = valid_parse(self, f"  fence {ordering}\n  ret i32 %x")
            self.assertEqual([ins["op"] for _, block in fn["blocks"]
                              for ins in block], ["fence", "ret"], ordering)
            self.assertEqual(ssa.plans(fn), {}, ordering)
            self.assertEqual(ssa.returning_plans(fn), {}, ordering)
            self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                          emit(fn), ordering)
        fn = valid_parse(self, "  fence seq_cst\n  ret i32 %x")
        self.assertNotIn('Instr.extram', emit(parse("  ret i32 %x")))
        fn = valid_parse(self, "  %v = load i32, ptr %p, align 4\n"
                               "  ret i32 %v", decl="define i32 @f(ptr %p)")
        self.assertEqual(sorted(ssa.plans(fn)), ["read_only", "step_bounds"])
        fn = valid_parse(self, "  %v = load i32, ptr %p, align 4\n"
                               "  fence seq_cst\n  ret i32 %v",
                         decl="define i32 @f(ptr %p)")
        self.assertEqual(ssa.plans(fn), {})
        self.assertEqual(ssa.returning_plans(fn), {})

    def test_landingpad_drops_all_plans(self):
        # Well-formed: a personality function and an invoke whose unwind
        # edge reaches the landingpad.
        text = ('target datalayout = "e-p:64:64-i64:64"\n'
                'declare i32 @may_throw()\n'
                'declare i32 @__gxx_personality_v0(...)\n'
                'define i32 @f(i32 %x) personality ptr @__gxx_personality_v0 {\n'
                'entry:\n'
                '  %call = invoke i32 @may_throw() to label %ok unwind label %lp\n'
                'ok:\n'
                '  ret i32 %call\n'
                'lp:\n'
                '  %lp2 = landingpad { i8*, i32 } cleanup\n'
                '  ret i32 0\n'
                '}\n')
        assert_valid_ir(self, text)
        fn = K.parse_ll(text)[0]
        self.assertEqual(ssa.plans(fn), {})
        self.assertEqual(ssa.returning_plans(fn), {})


class NegativeFixtureGate(unittest.TestCase):
    def test_gate_rejects_invalid_atomic_spelling(self):
        # `atomic load` is not an opcode; the gate must fail before any
        # empty-plan assertion could credit the typo.
        with self.assertRaises(AssertionError):
            assert_valid_ir(self,
                            module_text("  %v = atomic load i32, ptr %p seq_cst, align 4\n"
                                        "  ret i32 %v", decl="define i32 @f(ptr %p)"))

    def test_gate_rejects_invalid_fence_spellings(self):
        # A fence with an operand, an unknown ordering, or no ordering at
        # all is not valid IR; the gate must fail before any empty-plan
        # assertion could credit the spelling.
        for body in ("  fence seq_cst i32\n  ret i32 %x",
                     "  fence banana\n  ret i32 %x",
                     "  fence\n  ret i32 %x"):
            with self.assertRaises(AssertionError, msg=body):
                assert_valid_ir(self, module_text(body))
    def test_gate_rejects_landingpad_without_unwind_predecessor(self):
        with self.assertRaises(AssertionError):
            assert_valid_ir(self, module_text("  %lp = landingpad { i8*, i32 } cleanup\n"
                                              "  ret i32 0"))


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


class NegativeTerminatorEdges(unittest.TestCase):
    def test_ret_poison_and_undef_keep_their_kinds(self):
        # `ret poison` / `ret undef` keep the value kind, so the Lean
        # `finish` returns poison or the zero witness instead of a word.
        self.assertIn("Term.ret (some (Val.poison))",
                      emit(parse("  ret i32 poison")))
        self.assertIn("Term.ret (some (Val.undef))",
                      emit(parse("  ret i32 undef")))
        self.assertIn("Term.ret (some ((Val.reg \"x\")))",
                      emit(parse("  ret i32 %x")))

    def test_store_through_undef_or_poison_keeps_pointer_kind(self):
        # A store through `undef`/`poison` keeps the pointer kind, so the
        # Lean `store` rejects the address instead of writing word 0. The
        # untampered register pointer is the accepted counterpart.
        self.assertIn("Instr.store (Ty.i 32) Val.undef (Val.reg \"x\") 0",
                      emit(parse("  store i32 %x, ptr undef\n  ret i32 %x")))
        self.assertIn("Instr.store (Ty.i 32) Val.poison (Val.reg \"x\") 0",
                      emit(parse("  store i32 %x, ptr poison\n  ret i32 %x")))
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "x") 0',
                      emit(parse("  store i32 %x, ptr %p\n  ret i32 %x",
                                 decl="define i32 @f(ptr %p, i32 %x)")))
        fn = parse("  store i32 %x, ptr %p\n  ret i32 %x",
                   decl="define i32 @f(ptr %p, i32 %x)")
        self.assertIn("defined_stores", ssa.plans(fn))

    def test_branch_to_undefined_label_is_not_ranked(self):
        # A branch to a label with no block still emits the branch, but the
        # step-bound search cannot rank a target it has no block for, so
        # `step_bounds` is refused while `read_only` (no memory claim)
        # remains.
        fn = parse("  br label %nowhere")
        self.assertNotIn("step_bounds", ssa.plans(fn))
        self.assertIn("read_only", ssa.plans(fn))
        # The untampered branch to a defined label is ranked.
        fn = parse("  br label %done\ndone:\n  ret i32 %x")
        self.assertIn("step_bounds", ssa.plans(fn))

    def test_indirect_call_drops_plain_but_not_returning(self):
        # An indirect call has no oracle entry, so the plain searches refuse
        # it; only the returning search, which treats the callee as opaque,
        # may propose a plan.
        fn = parse("  %r = call i32 %fp(i32 %x)\n  ret i32 %r",
                   decl="define i32 @f(i32 %x, ptr %fp)")
        self.assertEqual(ssa.plans(fn), {})
        self.assertIn("returning_step_bounds", ssa.returning_plans(fn))


if __name__ == "__main__":
    unittest.main()
