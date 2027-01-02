"""Selector proposals of the whole-build sweep, checked by the Lean kernel."""
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import dispatch
from reduced_product import declaration

llvm = dispatch.flow_summary.extract

IR = """
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare void @external()
declare i32 @status()
declare i32 @llvm.read_register.i32(metadata)

define void @guarded(i32 %mode) {
entry:
  call void @external()
  %c = icmp eq i32 %mode, 0
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @leaf(i1 %c) {
entry:
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @unguarded() {
entry:
  %r = call i32 @status()
  %c = icmp eq i32 %r, 0
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @indirect(ptr %f, ptr %p) {
entry:
  %g = load ptr, ptr %p
  %r = call i32 %g()
  %c = icmp eq i32 %r, 0
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @register() {
entry:
  %r = call i32 @llvm.read_register.i32(metadata !0)
  %c = icmp eq i32 %r, 0
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @address(ptr %p, i64 %n) {
entry:
  %slot = alloca i64
  %end = getelementptr i32, ptr %p, i64 %n
  %a = ptrtoint ptr %end to i64
  %s = lshr i64 %a, 12
  %q = inttoptr i64 %s to ptr
  %c = icmp eq ptr %q, %slot
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @overshift(i64 %n) {
entry:
  %s = shl i64 %n, 64
  %c = icmp eq i64 %s, 0
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @exact(i64 %n) {
entry:
  %s = lshr exact i64 %n, 1
  %c = icmp eq i64 %s, 0
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @unguarded_base() {
entry:
  %r = call ptr @pointer()
  %q = getelementptr i8, ptr %r, i64 4
  %c = icmp eq ptr %q, null
  br i1 %c, label %out, label %out
out:
  ret void
}

declare ptr @pointer()

!0 = !{!"rsp"}
"""

SCALARS = """
declare void @external()
declare i8 @byte()
declare i8 @llvm.ctpop.i8(i8)
declare i8 @llvm.fshl.i8(i8, i8, i8)
declare i8 @llvm.ctlz.i8(i8, i1 immarg)
declare i8 @llvm.abs.i8(i8, i1 immarg)

define void @mixed(i8 %x) {
entry:
  %r = call i8 @byte()
  %n = call i8 @llvm.ctpop.i8(i8 %x)
  %v = call i8 @llvm.fshl.i8(i8 %x, i8 %n, i8 3)
  call void @external()
  %c = icmp eq i8 %v, 0
  br i1 %c, label %yes, label %no
yes:
  ret void
no:
  ret void
}

define void @loaded(ptr %p) {
entry:
  %x = load i8, ptr %p
  %n = call i8 @llvm.ctpop.i8(i8 %x)
  switch i8 %n, label %out [ i8 0, label %zero ]
zero:
  ret void
out:
  ret void
}
"""


# The selector passes through a loop-carried phi across a returning call.
PHI = """
declare void @external()
declare i32 @status()

define void @counted() {
entry:
  %r = call i32 @status()
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %n, %loop ]
  call void @external()
  %n = add i32 %i, 1
  %c = icmp eq i32 %n, 8
  br i1 %c, label %out, label %loop
out:
  ret void
}

define void @merged(i1 %b) {
entry:
  br i1 %b, label %left, label %right
left:
  br label %join
right:
  br label %join
join:
  %v = phi i32 [ 1, %left ], [ 2, %right ]
  %c = icmp eq i32 %v, 1
  br i1 %c, label %out, label %out
out:
  ret void
}
"""

# Main's phi suite: definite inputs on every edge.
PHIS = """
declare i1 @flag()

define void @join(i1 %c, i1 %d) {
entry:
  br i1 %c, label %a, label %b
a:
  br label %m
b:
  br label %m
m:
  %p = phi i1 [ true, %a ], [ %d, %b ]
  br i1 %p, label %out, label %trap
out:
  ret void
trap:
  unreachable
}

define void @swap(i1 %c) {
entry:
  br label %loop
loop:
  %x = phi i1 [ %c, %entry ], [ %y, %loop ]
  %y = phi i1 [ false, %entry ], [ %x, %loop ]
  br i1 %x, label %loop, label %out
out:
  ret void
}

define void @count(i64 %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %0 ], [ %next, %loop ]
  %next = add i64 %i, 1
  %c = icmp ult i64 %next, %n
  br i1 %c, label %loop, label %out
out:
  ret void
}

define void @partial(i1 %c) {
entry:
  br i1 %c, label %a, label %m
a:
  %r = call i1 @flag()
  br label %m
m:
  %p = phi i1 [ false, %entry ], [ %r, %a ]
  br i1 %p, label %out, label %out
out:
  ret void
}

define void @undefined(i1 %c) {
entry:
  br i1 %c, label %a, label %m
a:
  br label %m
m:
  %p = phi i1 [ false, %entry ], [ undef, %a ]
  br i1 %p, label %out, label %out
out:
  ret void
}
"""


class SweepProposals(unittest.TestCase):
    def setUp(self):
        self.functions = {fn["name"]: fn for fn in llvm.iter_functions(IR, asm_rules={})}

    def proposal(self, name, returns_twice=False):
        return dispatch.candidate("unit.c", self.functions[name], returns_twice)

    def test_selects_the_machine_and_kernel_accepts(self):
        batch = [self.proposal("guarded"), self.proposal("leaf")]
        self.assertEqual([row["returning"] for _, row in batch], [True, False])
        dispatch.flow_cache.run_lean(dispatch.certificates(batch), len(batch),
                                     dispatch.flow_cache.MEMORY_MIB)

    def test_call_results_rest_on_a_contract(self):
        batch = [self.proposal(name) for name in ("unguarded", "unguarded_base", "indirect")]
        self.assertEqual([(row["call_results"], row["loads"]) for _, row in batch],
                         [(True, False), (True, False), (True, False)])
        self.assertTrue(all(row["residual"] == ["softwareContract"] for _, row in batch))
        code = dispatch.certificates(batch)
        self.assertEqual(code.count(": VerifiedDefinedCalls "), len(batch))
        # The same facts must fail once the call premise is removed.
        code += ('theorem cert_3 : check Dispatch0.fn_unguarded [] false = false := '
                 'by decide +kernel\n')
        dispatch.flow_cache.run_lean(code, len(batch) + 1, dispatch.flow_cache.MEMORY_MIB)

    def test_rejects_a_selector_on_an_intrinsic_result(self):
        self.assertIsNone(self.proposal("register"))
        self.assertIsNone(self.proposal("unguarded", returns_twice=True))

    def test_scalar_calls_and_load_premise(self):
        mixed, loaded = llvm.parse_ll(SCALARS)
        batch = [dispatch.candidate("unit.c", fn, False) for fn in (mixed, loaded)]
        self.assertTrue(batch[0][1]["returning"])
        self.assertEqual(batch[0][1]["incoming"], [("entry", ["x"])])
        self.assertEqual(batch[1][1]["incoming"], [])
        self.assertEqual([row["residual"] for _, row in batch], [[], ["softwareContract"]])
        self.assertIsNone(dispatch.candidate("unit.c", loaded, True))
        code = dispatch.certificates(batch)
        # The load-dependent switch must fail if the read premise is removed.
        code += "theorem cert_2 : check Dispatch1.fn_loaded [] false = false := by decide +kernel\n"
        dispatch.flow_cache.run_lean(code, len(batch) + 1, dispatch.flow_cache.MEMORY_MIB)

    def test_rejects_unsafe_scalar_calls_even_with_the_original_facts(self):
        good = "@llvm.fshl.i8(i8 %x, i8 %n, i8 3)"
        bad = (good.replace("i8 3", "i8 poison"),
               "@llvm.ctlz.i8(i8 %x, i1 true)", "@llvm.abs.i8(i8 %x, i1 true)",
               "@llvm.bswap.i8(i8 %x)")  # Invalid byte-swap width.
        self.assertEqual(SCALARS.count(good), 1)
        code = dispatch.certificates([])
        for i, call in enumerate(bad):
            with self.subTest(call=call):
                mixed, _ = llvm.parse_ll(SCALARS.replace(good, call))
                self.assertIsNone(dispatch.candidate("unit.c", mixed, False))
                code += (f"namespace Bad{i}\n{declaration(mixed)}end Bad{i}\n"
                         f'theorem cert_{i} : check Bad{i}.fn_mixed [("entry", ["x"])] false '
                         '= false := by decide +kernel\n')
        dispatch.flow_cache.run_lean(code, len(bad), dispatch.flow_cache.MEMORY_MIB)

    def test_scalar_call_over_a_callee_result_is_conditional(self):
        mixed, _ = llvm.parse_ll(SCALARS.replace("i8 %n, i8 3)", "i8 %r, i8 3)"))
        batch = [dispatch.candidate("unit.c", mixed, False)]
        self.assertTrue(batch[0][1]["call_results"])
        code = dispatch.certificates(batch)
        code += ('theorem cert_1 : check Dispatch0.fn_mixed [("entry", ["x"])] false '
                 '= false := by decide +kernel\n')
        dispatch.flow_cache.run_lean(code, 2, dispatch.flow_cache.MEMORY_MIB)

    @staticmethod
    def scalar_fn(call, decl="i8 @llvm.ctpop.i8(i8)", ty="i8"):
        fn, = llvm.parse_ll(f"""
define void @probe({ty} %x) {{
entry:
  %n = {call}
  %c = icmp eq {ty} %n, 0
  br i1 %c, label %yes, label %no
yes:
  ret void
no:
  ret void
}}
declare {decl}
attributes #0 = {{ nounwind }}
!0 = !{{i8 0, i8 4}}
""")
        return fn

    def scalar_candidate(self, *args):
        return dispatch.candidate("unit.c", self.scalar_fn(*args), False)

    def test_full_population_count_ranges(self):
        batch = [
            self.scalar_candidate("call range(i8 0, 9) i8 @llvm.ctpop.i8(i8 %x)"),
            self.scalar_candidate("tail call range(i32 0, 33) i32 @llvm.ctpop.i32(i32 noundef %x)",
                                  "i32 @llvm.ctpop.i32(i32)", "i32"),
        ]
        self.assertEqual([row["residual"] for _, row in batch], [[], []])
        dispatch.flow_cache.run_lean(dispatch.certificates(batch), len(batch),
                                     dispatch.flow_cache.MEMORY_MIB)

    def test_rejects_poisoning_ranges_before_replay(self):
        pop = "i8 @llvm.ctpop.i8(i8 %x)"
        arg = "i8 @llvm.ctpop.i8(i8 range(i8 0, 2) %x)"
        # The emitted Fn no longer contains these source constraints.
        cases = [
            ("call range(i8 0, 4) " + pop,),
            ("call range(i8 0, 8) " + pop,),
            ("call range(i8 1, 9) " + pop,),
            ("call range(i64 0, 33) i64 @llvm.ctpop.i64(i64 %x)", "i64 @llvm.ctpop.i64(i64)", "i64"),
            ("call range(i8 0, 9) i8 @llvm.bitreverse.i8(i8 %x)", "i8 @llvm.bitreverse.i8(i8)"),
            ("call " + arg,),
            ("call range(i8 0, 9) " + arg,),
            ("call i8 @llvm.umin.i8(i8 4, i8 range(i8 0, 2) %x)", "i8 @llvm.umin.i8(i8, i8)"),
            ("call " + pop + ", !range !0",),
            ("call " + pop + ", !range !{i8 0, i8 4}",),
            ("call " + pop + "\n  #0, !range !0",),
            ("call " + pop + r", !r\61nge !0",),
            ("call " + pop, "range(i8 0, 4) i8 @llvm.ctpop.i8(i8)"),
            ("call " + pop, r'range(i8 0, 4) i8 @"llvm.ctpop.i\38"(i8)'),
            ("call " + pop, "i8 @llvm.ctpop.i8(i8 range(i8 0, 2))"),
            ("call range(i8 0, 9) " + pop, "i8 @llvm.ctpop.i8(i8 range(i8 0, 2))"),
        ]
        for case in cases:
            with self.subTest(case=case):
                self.assertIsNone(self.scalar_candidate(*case))
        plain = self.scalar_fn("call " + pop)
        limited = self.scalar_fn("call " + pop, "range(i8 0, 4) i8 @llvm.ctpop.i8(i8)")
        self.assertNotEqual(llvm.canon_fn(plain), llvm.canon_fn(limited))

    def test_tracks_casts_addresses_allocations_and_shifts(self):
        batch = [self.proposal("address")]
        self.assertEqual(batch[0][1]["residual"], [])
        dispatch.flow_cache.run_lean(dispatch.certificates(batch), len(batch),
                                     dispatch.flow_cache.MEMORY_MIB)

    def test_rejects_shifts_that_can_produce_poison(self):
        self.assertIsNone(self.proposal("overshift"))
        self.assertIsNone(self.proposal("exact"))

    def test_phis_need_a_definite_input_on_every_edge(self):
        join, swap, count, partial, undefined = llvm.parse_ll(
            PHIS.replace("[ 0, %0 ]", "[ 0, %entry ]"))
        batch = [dispatch.candidate("unit.c", fn, False) for fn in (join, swap, count, partial)]
        self.assertEqual([row["residual"] for _, row in batch],
                         [[], [], [], ["softwareContract"]])
        self.assertEqual(batch[0][1]["joins"], [("m", ["p"])])
        self.assertEqual(batch[1][1]["joins"], [("loop", ["x", "y"])])
        self.assertIsNone(dispatch.candidate("unit.c", undefined, False))
        code = dispatch.certificates(batch)
        self.assertEqual(code.count("Joins (facts := "), len(batch))

        def table(rows):
            return ", ".join(f"({json.dumps(label)}, {json.dumps(xs)})" for label, xs in rows)

        # Without the promised phis the same facts fail. One edge into the
        # partial join carries a callee result, so it fails without that premise.
        rejected = [(i, "false", []) for i in range(3)]
        rejected.append((3, "false", batch[3][1]["joins"]))
        for i, (n, results, joins) in enumerate(rejected):
            row = batch[n][1]
            name = f"Dispatch{n}.fn_{llvm.lean_symbol(row['name'])}"
            code += (f"theorem cert_{len(batch) + i} : check {name} "
                     f"[{table(row['incoming'])}] false {results} [{table(joins)}] = false := "
                     "by decide +kernel\n")
        # An undefined input cannot be promised.
        code += (f"namespace Undefined\n{declaration(undefined)}end Undefined\n"
                 f'theorem cert_{len(batch) + len(rejected)} : check Undefined.fn_undefined '
                 '[("entry", ["c"])] false false [("m", ["p"])] = false := by decide +kernel\n')
        dispatch.flow_cache.run_lean(code, len(batch) + len(rejected) + 1,
                                     dispatch.flow_cache.MEMORY_MIB)

    def test_follows_phi_copies_with_interval_certificates(self):
        counted, merged = llvm.parse_ll(PHI)
        batch = [dispatch.candidate("unit.c", fn, False) for fn in (counted, merged)]
        self.assertEqual([row["returning"] for _, row in batch], [True, False])
        self.assertEqual([row["residual"] for _, row in batch], [[], []])
        # The register search now closes these through phi joins; the
        # interval fallback still covers selectors it rejects.
        self.assertEqual(batch[0][1]["joins"], [("loop", ["i"])])
        self.assertEqual(batch[1][1]["joins"], [("join", ["v"])])
        self.assertIsNone(dispatch.candidate("unit.c", counted, True))
        code = dispatch.certificates(batch)
        dispatch.flow_cache.run_lean(code, len(batch), dispatch.flow_cache.MEMORY_MIB)

    def test_interval_fallback_closes_selectors_the_register_search_rejects(self):
        fn, = llvm.parse_ll("""
define void @f(i32 %x) {
entry:
  %n = call i32 @llvm.ctlz.i32(i32 %x, i1 false)
  %c = icmp eq i32 %n, 0
  br i1 %c, label %out, label %out
out:
  ret void
}
""")
        batch = [dispatch.candidate("unit.c", fn, False)]
        self.assertTrue("cuts" in batch[0][1])
        self.assertEqual(batch[0][1]["residual"], [])
        code = dispatch.certificates(batch)
        # Neither checker may accept an empty certificate.
        code += ("theorem cert_1 : Klean.Llvm.Reduced.check Dispatch0.fn_f [] = false "
                 ":= by decide +kernel\n")
        dispatch.flow_cache.run_lean(code, len(batch) + 1, dispatch.flow_cache.MEMORY_MIB)

    def test_rejects_a_phi_that_carries_a_call_result(self):
        start = "[ 0, %entry ]"
        self.assertEqual(PHI.count(start), 1)
        counted, _ = llvm.parse_ll(PHI.replace(start, "[ %r, %entry ]"))
        # The phi carries a call result, so the certificate rests on the
        # call-result contract rather than closing unconditionally.
        batch = [dispatch.candidate("unit.c", counted, False)]
        self.assertEqual(batch[0][1]["residual"], ["softwareContract"])
        self.assertTrue(batch[0][1]["call_results"])
        self.assertIsNone(dispatch.candidate("unit.c", counted, True))

    def test_leaves_very_large_functions_to_register_facts(self):
        _, merged = llvm.parse_ll(PHI)
        limit, dispatch.MAX_INTERVAL_BLOCKS = dispatch.MAX_INTERVAL_BLOCKS, len(merged["blocks"]) - 1
        try:
            # Register facts still close the function above the interval cap.
            self.assertIsNotNone(dispatch.candidate("unit.c", merged, False))
        finally:
            dispatch.MAX_INTERVAL_BLOCKS = limit

    def test_rejects_calls_beside_returns_twice(self):
        self.assertIsNone(self.proposal("guarded", returns_twice=True))
        self.assertIsNotNone(self.proposal("leaf", returns_twice=True))


    def test_only_demanded_loads_and_arbitrary_returns(self):
        fn, = llvm.parse_ll("""
define void @sliced(ptr %p, ptr %q) {
entry:
  %dead = load i8, ptr %q
  %live = load i8, ptr %p
  call void asm sideeffect "", "~{memory}"()
  br label %test
test:
  %c = icmp eq i8 %live, 0
  br i1 %c, label %bad, label %out
bad:
  unreachable
out:
  ret void
}
""")
        batch = [dispatch.candidate("unit.c", fn, False)]
        row = batch[0][1]
        self.assertEqual(row["required_loads"], ["live"])
        self.assertTrue(row["returning"])
        self.assertIsNone(dispatch.candidate("unit.c", fn, True))
        code = dispatch.certificates(batch)
        code += ('theorem cert_1 : check Dispatch0.fn_sliced [("test", ["live"])] '
                 'true (slice := some ["dead"]) = false := by decide +kernel\n')
        dispatch.flow_cache.run_lean(code, 2, dispatch.flow_cache.MEMORY_MIB)

    def test_guarded_payload_and_clobbers(self):
        import ssa
        template = """
define void @copy(ptr %p, ptr %q, i1 %flag) {
entry:
  %x = load i8, ptr %p
  %c = icmp eq i8 %x, 0
  br i1 %c, label %out, label %write
write:
  store i8 %x, ptr %q
  br label %out
out:
  ret void
}
"""
        def parse(text):
            fn, = llvm.parse_ll(text)
            return fn

        def proposal(text):
            fn = parse(text)
            return dict(name="copy"), declaration(fn), {
                k: v for k, v in (ssa.plans(fn) | ssa.returning_plans(fn)).items()
                if k.endswith("defined_stores")}

        early = template.replace("  %c =", "  store i8 %x, ptr %q\n  %c =")
        wrong = template.replace("br i1 %c", "br i1 %flag")
        call = template.replace("write:\n", "write:\n  call void @other()\n")
        cases = [proposal(text) for text in (template, early, wrong, call)]
        self.assertEqual([r[2]["defined_stores"]["residual"] for r in cases[:3]],
                         [[], ["softwareContract"], ["softwareContract"]])
        self.assertIn("returning_defined_stores", cases[-1][2])
        self.assertEqual(proposal(call.replace("br i1 %c", "br i1 %flag"))[2], {})
        result = call.replace("call void @other()", "%y = call i8 @other()")
        self.assertEqual(proposal(result.replace("store i8 %x", "store i8 %y"))[2], {})
        ssa.check(cases)
        # A dishonest proposal cannot remove the read obligation.
        code = "import Solver.EndToEnd.DefinedStores\nopen Klean.Llvm Solver.EndToEnd.DefinedStores\n"
        for i, (_, source, _) in enumerate(cases[1:3]):
            code += (f"namespace Bad{i}\n{source}end Bad{i}\n"
                     f'theorem cert_{i} : check Bad{i}.fn_copy ⟨["x"], false⟩ = false '
                     ':= by decide +kernel\n')
        dispatch.flow_cache.run_lean(code, 2, dispatch.flow_cache.MEMORY_MIB)

    def test_private_spelling_and_shared_store_do_not_prove_stability(self):
        for ptr, setup in (("%p", ""), ("%slot", "  %slot = alloca i8\n"), ("@g", "")):
            fn, = llvm.parse_ll(f"""
@g = global i8 1
define void @reload(ptr %p) {{
entry:
{setup}  store i8 0, ptr {ptr}
  %x = load i8, ptr {ptr}
  %c = icmp eq i8 %x, 0
  br i1 %c, label %exit, label %exit
exit:
  ret void
}}
""")
            _, row = dispatch.candidate("unit.c", fn, False)
            self.assertEqual(row["required_loads"], ["x"])
            self.assertEqual(row["residual"], ["softwareContract"])


if __name__ == "__main__":
    unittest.main()
