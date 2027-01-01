import Solver.EndToEnd.AccessOrder
import Solver.EndToEnd.ReadOnly

open Klean.Llvm Solver.EndToEnd

def withCall (callee : Callee) : Fn :=
  { name := "withCall", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := none, body := .call { callee := callee, args := [], ret := none } }],
        term := .ret none }] }

/-- A call that may return adds no write or read of its caller. -/
theorem calling_excludes : ReadOnly.VerifiedReturning (withCall (.fn "external")) :=
  ReadOnly.verifiedReturning (by decide +kernel)

theorem calling_ordered : AccessOrder.VerifiedReturning (withCall (.indirect (.reg "p"))) :=
  AccessOrder.verifiedReturning (m := []) (by decide +kernel)

/- The call-free sweeps still reject the same bodies. -/
example : ReadOnly.check (withCall (.fn "external")) = false := by decide +kernel
example : AccessOrder.check (withCall (.fn "external")) [] = false := by decide +kernel

/- Intrinsics and inline assembly are effects of the caller itself. -/
example : ReadOnly.checkReturning (withCall (.fn "llvm.memcpy.p0.p0.i64")) = false := by
  decide +kernel
example : ReadOnly.checkReturning (withCall (.asm "movq $$0, (%rax)" true)) = false := by
  decide +kernel
example : AccessOrder.check (withCall (.fn "llvm.memset.p0.i64")) [] true = false := by
  decide +kernel
example : AccessOrder.check (withCall (.asm "mfence" true)) [] true = false := by decide +kernel

/-- A write before the call still forbids a later read. -/
def writeThenRead : Fn :=
  { name := "writeThenRead", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := none, body := .store (.i 8) (.reg "p") (.int 0 8) 1 },
          { result := none, body := .call { callee := .fn "external", args := [], ret := none } },
          { result := some "v", body := .load (.i 8) (.reg "p") 1 }],
        term := .ret none }] }

example : AccessOrder.check writeThenRead [] true = false := by decide +kernel
example : ReadOnly.checkReturning writeThenRead = false := by decide +kernel
