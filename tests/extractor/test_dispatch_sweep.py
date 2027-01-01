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

    def test_rejects_a_selector_on_a_call_result(self):
        self.assertIsNone(self.proposal("unguarded"))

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
        bad = (good.replace("i8 3", "i8 poison"), good.replace("i8 %n", "i8 %r"),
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

    def test_rejects_an_address_over_an_untracked_base(self):
        self.assertIsNone(self.proposal("unguarded_base"))

    def test_follows_phi_copies_with_interval_certificates(self):
        counted, merged = llvm.parse_ll(PHI)
        batch = [dispatch.candidate("unit.c", fn, False) for fn in (counted, merged)]
        self.assertEqual([row["returning"] for _, row in batch], [True, False])
        self.assertEqual([row["residual"] for _, row in batch], [[], []])
        self.assertTrue(all("cuts" in row for _, row in batch))
        self.assertIsNone(dispatch.candidate("unit.c", counted, True))
        code = dispatch.certificates(batch)
        # Neither checker may accept an empty certificate.
        code += ("theorem cert_2 : Klean.Llvm.Reduced.check Dispatch0.fn_counted [] = false "
                 ":= by decide +kernel\n")
        dispatch.flow_cache.run_lean(code, len(batch) + 1, dispatch.flow_cache.MEMORY_MIB)

    def test_rejects_a_phi_that_carries_a_call_result(self):
        start = "[ 0, %entry ]"
        self.assertEqual(PHI.count(start), 1)
        counted, _ = llvm.parse_ll(PHI.replace(start, "[ %r, %entry ]"))
        self.assertIsNone(dispatch.candidate("unit.c", counted, False))

    def test_leaves_very_large_functions_to_register_facts(self):
        _, merged = llvm.parse_ll(PHI)
        limit, dispatch.MAX_INTERVAL_BLOCKS = dispatch.MAX_INTERVAL_BLOCKS, len(merged["blocks"]) - 1
        try:
            self.assertIsNone(dispatch.candidate("unit.c", merged, False))
        finally:
            dispatch.MAX_INTERVAL_BLOCKS = limit

    def test_rejects_calls_beside_returns_twice(self):
        self.assertIsNone(self.proposal("guarded", returns_twice=True))
        self.assertIsNotNone(self.proposal("leaf", returns_twice=True))


if __name__ == "__main__":
    unittest.main()
