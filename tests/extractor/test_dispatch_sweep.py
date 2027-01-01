"""Selector proposals of the whole-build sweep, checked by the Lean kernel."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import dispatch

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

    def test_rejects_calls_beside_returns_twice(self):
        self.assertIsNone(self.proposal("guarded", returns_twice=True))
        self.assertIsNotNone(self.proposal("leaf", returns_twice=True))


if __name__ == "__main__":
    unittest.main()
