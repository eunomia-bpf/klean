"""Selector proposals of the whole-build sweep, checked by the Lean kernel."""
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

    def test_rejects_calls_beside_returns_twice(self):
        self.assertIsNone(self.proposal("guarded", returns_twice=True))
        self.assertIsNotNone(self.proposal("leaf", returns_twice=True))


if __name__ == "__main__":
    unittest.main()
