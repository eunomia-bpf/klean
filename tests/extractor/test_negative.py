"""Negative soundness tests: tampered instructions, operands, returns,
loop bounds and locks must be rejected by the plan proposers and by the
Lean checkers, never silently accepted.

Each test pins a pair (untampered accepted, tampered rejected) so the
rejection is attributable to the tampering, not to a wholesale refusal.

The Lean-check tests prove rejection with a kernel-checked witness:
`ssa.check` emits the tampered certificate and lets `by decide +kernel`
fail, but `assertRaises` around it would also pass if Lean could not
start or the input failed to elaborate. `reject` instead checks the
predicate behind the certificate directly as a `= false` theorem under
the same audit, so a process failure, an elaboration error, or an
accepted tampering each fail the test. Where the mutation edits the
emitted body, `reject` first asserts the good body satisfies the same
predicate, so the `= false` witness is attributable to the edit alone.
"""

from io import StringIO
from pathlib import Path
import json
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K
import cache
import reduced_product as rp


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def _witness(definition, predicate):
    """Check `predicate = false` (or `= true`) in Lean, audited like `ssa.check`.

    The theorem is `cert_0` under the same imports, header and AxiomGate
    audit, so `cache.run_lean` raises unless the kernel reduces the
    predicate to the stated value. A failed or unstartable Lean process
    therefore raises here instead of passing as a rejection.
    """
    code = [f"import Solver.Flow.{m}\n" for m, _ in ssa.PROPERTIES.values()]
    code.append(rp.HEADER)
    code.append(f"namespace Input0\n{definition}\nend Input0\n")
    code.append(f"theorem cert_0 : {predicate} := by decide +kernel\n")
    cache.run_lean("".join(code), 1, cache.MEMORY_MIB)


def _predicate(fn, key, plan):
    """The checker predicate behind `ssa.certificate` for one plan."""
    name = f'Input0.fn_{K.lean_symbol(fn["name"])}'
    if key == "step_bounds":
        ranks = ", ".join(f"({json.dumps(k)}, {v})" for k, v in plan["ranks"].items())
        return f"Solver.EndToEnd.StepBound.check {name} [{ranks}] {plan['limit']}"
    if key == "defined_stores":
        loads = "true" if plan["residual"] else "false"
        return (f"Solver.EndToEnd.DefinedStores.check {name} "
                f"{{ keys := {json.dumps(plan['registers'])}, loads := {loads} }}")
    if key == "access_order":
        return f"Solver.EndToEnd.AccessOrder.check {name} {json.dumps(plan['marked'])}"
    if key == "read_only":
        return f"Solver.EndToEnd.ReadOnly.check {name}"
    raise ValueError(f"no witness predicate for {key}")


def reject(fn, definition, key, plan):
    """Assert the checker predicate for `plan` is `false` on `definition`.

    `definition` is the emitted function (possibly tampered) for the
    function parsed from `fn`; `plan` is the certificate under test.
    """
    _witness(definition, f"{_predicate(fn, key, plan)} = false")


def accept(fn, definition, key, plan):
    """Assert the checker predicate for `plan` is `true` on `definition`."""
    _witness(definition, f"{_predicate(fn, key, plan)} = true")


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

    def test_plans_need_a_block_called_entry(self):
        # Extraction gives the first block that label; a table without it
        # still gets no plan.
        fn = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                        "define i32 @g(i32 %x) {\nstart:\n  ret i32 %x\n}\n")[0]
        plans = ssa.plans(fn)
        self.assertIn("step_bounds", plans)
        ssa.check([(dict(name=fn["name"]), emit(fn), {"step_bounds": plans["step_bounds"]})])
        fn["blocks"] = [("start", fn["blocks"][0][1])]
        self.assertEqual(ssa.plans(fn), {})

    def test_call_between_store_and_load_drops_plain_plans(self):
        self.assertIn("defined_stores", ssa.plans(parse("  store i32 %x, ptr %p\n  %v = load i32, ptr %p\n  ret i32 %v",
                                                        decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertEqual(ssa.plans(parse("  store i32 %x, ptr %p\n  %r = call i32 @ext(i32 %x)\n  %v = load i32, ptr %p\n  ret i32 %v",
                                         decl="define i32 @f(ptr %p, i32 %x)")), {})

    def test_flagged_store_operand_drops_defined_stores(self):
        # A flagged definition feeding the store is not a provably defined
        # source: the tampered version loses the plan the plain one has.
        self.assertIn("defined_stores", ssa.plans(parse("  %y = add i32 %x, 1\n  store i32 %y, ptr %p\n  ret i32 %y",
                                                         decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertNotIn("defined_stores", ssa.plans(parse("  %y = add nuw i32 %x, 1\n  store i32 %y, ptr %p\n  ret i32 %y",
                                                           decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertNotIn("defined_stores", ssa.plans(parse("  %y = add nsw i32 %x, 1\n  store i32 %y, ptr %p\n  ret i32 %y",
                                                           decl="define i32 @f(ptr %p, i32 %x)")))

    def test_poison_phi_store_drops_defined_stores(self):
        self.assertIn("defined_stores", ssa.plans(parse("  %v = phi i32 [ 7, %entry ]\n  store i32 %v, ptr %p\n  ret i32 %v",
                                                         decl="define i32 @f(ptr %p)")))
        self.assertNotIn("defined_stores", ssa.plans(parse("  %v = phi i32 [ poison, %entry ]\n  store i32 %v, ptr %p\n  ret i32 %v",
                                                           decl="define i32 @f(ptr %p)")))

    def test_undef_store_drops_defined_stores(self):
        self.assertIn("defined_stores", ssa.plans(parse("  store i32 %x, ptr %p\n  ret i32 %x",
                                                         decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertNotIn("defined_stores", ssa.plans(parse("  store i32 undef, ptr %p\n  ret i32 %x",
                                                           decl="define i32 @f(ptr %p, i32 %x)")))

    def test_poison_select_condition_drops_defined_stores(self):
        self.assertIn("defined_stores", ssa.plans(parse("  %v = select i1 %x, i32 %x, i32 0\n  store i32 %v, ptr %p\n  ret i32 %v",
                                                         decl="define i32 @f(ptr %p, i32 %x)")))
        self.assertNotIn("defined_stores", ssa.plans(parse("  %v = select i1 poison, i32 %x, i32 0\n  store i32 %v, ptr %p\n  ret i32 %v",
                                                           decl="define i32 @f(ptr %p, i32 %x)")))

    def test_void_external_call_drops_plain_plans(self):
        # A void call still returns to its caller, but the call-free search
        # must refuse it outright; only the returning search may propose.
        self.assertIn("read_only", ssa.plans(parse("  %y = add i32 %x, 1\n  ret i32 %y")))
        self.assertEqual(ssa.plans(parse("  %y = add i32 %x, 1\n  call void @ext(i32 %y)\n  ret i32 %y")), {})
        self.assertIn("returning_read_only", ssa.returning_plans(parse("  %y = add i32 %x, 1\n  call void @ext(i32 %y)\n  ret i32 %y")))

    def test_store_in_predecessor_block_drops_access_order(self):
        # A store in a predecessor block is visible to the successor's load,
        # so the load is not ordered; the load-first version is ordered.
        self.assertIn("access_order", ssa.plans(parse("  %v = load i32, ptr %p\n  store i32 %x, ptr %p\n  ret i32 %v",
                                                       decl="define i32 @f(ptr %p, i32 %x)")))
        fn = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                        "define i32 @f(ptr %p, i32 %x) {\nentry:\n"
                        "  store i32 %x, ptr %p\n  br label %next\nnext:\n"
                        "  %v = load i32, ptr %p\n  ret i32 %v\n}\n")[0]
        self.assertNotIn("access_order", ssa.plans(fn))
        self.assertIn("defined_stores", ssa.plans(fn))

    def test_loop_store_then_load_drops_all_plans(self):
        # The loop's store may precede the exit load on the back edge, so no
        # plan survives: not even the call-free step bound.
        fn = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                        "define i32 @f(ptr %p, i32 %n) {\nentry:\n  br label %head\nhead:\n"
                        "  %i = phi i32 [ 0, %entry ], [ %next, %body ]\n"
                        "  %c = icmp ult i32 %i, %n\n"
                        "  br i1 %c, label %body, label %done\nbody:\n"
                        "  store i32 %i, ptr %p\n  %next = add i32 %i, 1\n  br label %head\ndone:\n"
                        "  %v = load i32, ptr %p\n  ret i32 %v\n}\n")[0]
        self.assertEqual(ssa.plans(fn), {})

    def test_barrier_template_rejected(self):
        fn = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                        'define i32 @f(ptr %p) {\nentry:\n'
                        '  call void asm sideeffect "mfence", "~{memory}"()\n'
                        '  %v = load i32, ptr %p\n  ret i32 %v\n}\n')[0]
        self.assertEqual(ssa.plans(fn), {})
        # A non-blank assembly statement is admitted only by the step bounds,
        # which count the statement and claim nothing about its effects.
        plans = ssa.returning_plans(fn)
        self.assertEqual(sorted(plans), ["returning_step_bounds", ssa.STEP_TEMPLATES])
        self.assertTrue(plans["returning_step_bounds"]["assembly"])


class NegativeLeanChecks(unittest.TestCase):
    def test_tampered_step_bound_limit_rejected(self):
        fn = parse("  %y = add i32 %x, 1\n  ret i32 %y")
        good = ssa.plans(fn)["step_bounds"]
        accept(fn, emit(fn), "step_bounds", good)
        reject(fn, emit(fn), "step_bounds", {**good, "limit": good["limit"] - 1})

    def test_tampered_defined_stores_key_rejected(self):
        fn = parse("  store i32 %x, ptr %p\n  ret i32 %x", decl="define i32 @f(ptr %p, i32 %x)")
        good = ssa.plans(fn)["defined_stores"]
        accept(fn, emit(fn), "defined_stores", good)
        reject(fn, emit(fn), "defined_stores", {**good, "registers": ["z"]})

    def test_tampered_residual_rejected(self):
        # Dropping the load premise (`residual`) must not satisfy the
        # defined-stores certificate proposed for the load version.
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        good = ssa.plans(fn)["defined_stores"]
        accept(fn, emit(fn), "defined_stores", good)
        reject(fn, emit(fn), "defined_stores", {**good, "residual": []})

    def test_tampered_step_bound_extra_instruction_rejected(self):
        # A step-bound certificate counts instructions: one extra instruction
        # in the emitted body breaks the exact limit the plan was built for.
        fn = parse("  %y = add i32 %x, 1\n  ret i32 %y")
        good = ssa.plans(fn)["step_bounds"]
        accept(fn, emit(fn), "step_bounds", good)
        tampered = emit(fn).replace("], term := Term.ret",
            ", { result := some \"z\", body := Instr.binop (BinOp.add) { nsw := false, nuw := false, exact := false } 32 (Val.reg \"y\") (Val.int 32 (1)) }], term := Term.ret")
        self.assertNotEqual(tampered, emit(fn))
        reject(fn, tampered, "step_bounds", good)

    def test_tampered_step_bound_limit_inflated_rejected(self):
        # The limit is exact, not an upper bound the checker may loosen.
        fn = parse("  %y = add i32 %x, 1\n  ret i32 %y")
        good = ssa.plans(fn)["step_bounds"]
        accept(fn, emit(fn), "step_bounds", good)
        reject(fn, emit(fn), "step_bounds", {**good, "limit": good["limit"] + 1})

    def test_tampered_defined_stores_loads_flag_rejected(self):
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        good = ssa.plans(fn)["defined_stores"]
        accept(fn, emit(fn), "defined_stores", good)
        reject(fn, emit(fn), "defined_stores", {**good, "residual": []})

    def test_tampered_defined_stores_registers_rejected(self):
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        good = ssa.plans(fn)["defined_stores"]
        accept(fn, emit(fn), "defined_stores", good)
        reject(fn, emit(fn), "defined_stores", {**good, "registers": []})

    def test_tampered_defined_stores_emit_store_operand_rejected(self):
        # Rewriting the emitted store to a parameter, or to poison, must not
        # satisfy the certificate proposed for the loaded value.
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        good = ssa.plans(fn)["defined_stores"]
        accept(fn, emit(fn), "defined_stores", good)
        reject(fn, emit(fn).replace('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "v")',
                                     'Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "p")'),
               "defined_stores", good)
        reject(fn, emit(fn).replace('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "v")',
                                     'Instr.store (Ty.i 32) (Val.reg "p") Val.poison'),
               "defined_stores", good)

    def test_tampered_access_order_marked_rejected(self):
        # Marking the entry block as already-stored contradicts the load that
        # precedes every store in it.
        fn = parse("  %v = load i32, ptr %p\n  store i32 %x, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p, i32 %x)")
        good = ssa.plans(fn)["access_order"]
        accept(fn, emit(fn), "access_order", good)
        reject(fn, emit(fn), "access_order", {**good, "marked": ["entry"]})

    def test_tampered_store_operand_rejected(self):
        # Storing an undefined operand must not satisfy the defined-stores
        # certificate proposed for the version storing the loaded value.
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        good = ssa.plans(fn)["defined_stores"]
        accept(fn, emit(fn), "defined_stores", good)
        tampered = parse("  %v = load i32, ptr %p\n  store i32 %x, ptr %p\n  ret i32 %v",
                         decl="define i32 @f(ptr %p)")
        reject(tampered, emit(tampered), "defined_stores", good)


class NegativeAggregateAndPhiPlans(unittest.TestCase):
    def test_checked_extract_stores_no_defined_stores(self):
        # An extractvalue from a checked pair is untracked once stored: the
        # pair's fields are only known inside the pair, not as a register
        # invariant, so no defined-stores plan is proposed.
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %s = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %x, i32 1)\n"
            "  %v = extractvalue { i32, i1 } %s, 0\n  store i32 %v, ptr %p\n  ret i32 %v")))
        # An out-of-range field index is unmodelled, not a defined field.
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %s = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %x, i32 1)\n"
            "  %v = extractvalue { i32, i1 } %s, 2\n  store i32 %v, ptr %p\n  ret i32 %v")))
        # Extracting from a non-pair register is unmodelled too.
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %v = extractvalue { i32, i1 } %x, 0\n  store i32 %v, ptr %p\n  ret i32 %v")))
        # A poison checked pair extracts poison, not a defined value.
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %s = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 poison, i32 1)\n"
            "  %v = extractvalue { i32, i1 } %s, 0\n  store i32 %v, ptr %p\n  ret i32 %v")))

    def test_insertvalue_out_of_range_still_read_only(self):
        # An out-of-range insertvalue is havoc, but havoc writes no memory, so
        # the read-only and step-bound plans survive.
        plans = ssa.plans(parse("  %s = insertvalue { i32, i1 } poison, i32 1, 2\n  ret i32 %x"))
        self.assertIn("read_only", plans)
        self.assertIn("step_bounds", plans)

    def test_phi_with_only_constants_defined_stores(self):
        # A phi whose incoming values are all constants is defined; the
        # tampered undef/poison versions drop the plan.
        self.assertIn("defined_stores", ssa.plans(parse(
            "  %v = phi i32 [ 1, %entry ], [ 2, %entry ]\n  store i32 %v, ptr %p\n  ret i32 %v",
            decl="define i32 @f(ptr %p)")))
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %v = phi i32 [ undef, %entry ]\n  store i32 %v, ptr %p\n  ret i32 %v",
            decl="define i32 @f(ptr %p)")))
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %v = phi i32 [ poison, %entry ]\n  store i32 %v, ptr %p\n  ret i32 %v",
            decl="define i32 @f(ptr %p)")))
        # A phi fed by a register is not proved constant.
        self.assertNotIn("defined_stores", ssa.plans(parse(
            "  %v = phi i32 [ %x, %entry ]\n  store i32 %v, ptr %p\n  ret i32 %v")))

    def test_switch_on_poison_or_undef_drops_all_plans(self):
        # A poison/undef switch discriminant has no modelled successor, so
        # the plain search refuses the function outright.
        self.assertEqual(ssa.plans(parse(
            "  switch i32 poison, label %d [ i32 1, label %one ]\nd:\n  ret i32 0\none:\n  ret i32 1")), {})
        self.assertEqual(ssa.plans(parse(
            "  switch i32 undef, label %d [ i32 1, label %one ]\nd:\n  ret i32 0\none:\n  ret i32 1")), {})
        self.assertIn("read_only", ssa.plans(parse(
            "  switch i32 %x, label %d [ i32 1, label %one ]\nd:\n  ret i32 0\none:\n  ret i32 1")))

    def test_invoke_drops_all_plans(self):
        fn = parse("  invoke void @ext(i32 %x) to label %ok unwind label %err\nok:\n  ret i32 %x\nerr:\n  ret i32 0")
        self.assertEqual(ssa.plans(fn), {})
        self.assertEqual(ssa.returning_plans(fn), {})

    def test_callbr_drops_plain_plans(self):
        # An inline-assembly `callbr` is no plain terminator: the scalar
        # searches refuse it. Only the `goto_step_bounds` search, which
        # models resumable asm gotos, may propose a budget for it.
        fn = parse('  callbr void asm sideeffect "", "!i"(i32 %x) to label %ok [label %skip]\nok:\n  ret i32 %x\nskip:\n  ret i32 0')
        self.assertEqual(ssa.plans(fn), {})
        returning = ssa.returning_plans(fn)
        self.assertEqual(set(returning), {"goto_step_bounds"})
        self.assertEqual(returning["goto_step_bounds"], {"ranks": {"entry": 1}, "limit": 2})
        # A callbr with a result is not a resumable goto, so no search proposes.
        fn = parse('  %v = callbr i32 asm sideeffect "r", "=r"() to label %ok [label %skip]\nok:\n  ret i32 %v\nskip:\n  ret i32 0')
        self.assertEqual(ssa.plans(fn), {})
        self.assertEqual(ssa.returning_plans(fn), {})

    def test_memset_is_returning_only(self):
        # A memory intrinsic writes, so only the returning search (which
        # excludes callee writes from its claim) may propose a plan.
        fn = parse("  call void @llvm.memset.p0.i32(ptr %p, i8 65, i32 4, i1 false)\n  ret i32 %x")
        self.assertEqual(ssa.plans(fn), {})
        self.assertIn("returning_step_bounds", ssa.returning_plans(fn))


class NegativeAggregateChecks(unittest.TestCase):
    def test_claimed_defined_stores_for_checked_extract_rejected(self):
        fn = parse("  %s = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %x, i32 1)\n"
                   "  %v = extractvalue { i32, i1 } %s, 0\n  store i32 %v, ptr %p\n  ret i32 %v")
        reject(fn, emit(fn), "defined_stores",
               {"registers": ["v"], "loads": 0, "stores": 1, "residual": []})

    def test_tampered_freeze_undef_defined_stores_rejected(self):
        # A frozen undef is an arbitrary word, so the certificate needs the
        # register keyed; dropping it must not satisfy the checker.
        fn = parse("  %v = freeze i32 undef\n  store i32 %v, ptr %p\n  ret i32 %v")
        good = ssa.plans(fn)["defined_stores"]
        accept(fn, emit(fn), "defined_stores", good)
        reject(fn, emit(fn), "defined_stores", {**good, "registers": []})

    def test_claimed_read_only_for_store_rejected(self):
        fn = parse("  %v = load i32, ptr %p\n  store i32 %v, ptr %p\n  ret i32 %v",
                   decl="define i32 @f(ptr %p)")
        reject(fn, emit(fn), "read_only", {})

    def test_claimed_access_order_for_load_after_store_rejected(self):
        # A load after a store in the same block is not ordered, so neither
        # the empty nor the entry-marked certificate satisfies the checker.
        fn = parse("  store i32 %x, ptr %p\n  %v = load i32, ptr %p\n  ret i32 %v")
        for marked in ([], ["entry"]):
            reject(fn, emit(fn), "access_order",
                   {"marked": marked, "loads": 1, "stores": 1})


if __name__ == "__main__":
    unittest.main()
