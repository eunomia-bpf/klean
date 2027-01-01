import Solver.EndToEnd.AccessOrder
import Solver.EndToEnd.ReadOnly

open Klean.Llvm Solver.EndToEnd

def marked (name : String) : Fn :=
  { name := "marked", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := none,
                   body := .call { callee := .fn name, args := [.reg "p"], ret := none } }],
        term := .ret none }] }

theorem lifetime_excludes : ReadOnly.Verified (marked "llvm.lifetime.start.p0") :=
  ReadOnly.verified (by decide +kernel)

theorem assume_excludes : ReadOnly.Verified (marked "llvm.assume") :=
  ReadOnly.verified (by decide +kernel)

theorem lifetime_ordered : AccessOrder.Verified (marked "llvm.lifetime.end.p0") :=
  AccessOrder.verified (m := []) (by decide +kernel)

/- Memory intrinsics write, so neither checker admits them. -/
example : ReadOnly.check (marked "llvm.memset.p0.i64") = false := by decide +kernel
example : ReadOnly.checkReturning (marked "llvm.memcpy.p0.p0.i64") = false := by decide +kernel
example : AccessOrder.check (marked "llvm.memmove.p0.p0.i64") [] true = false := by
  decide +kernel

/- A marker with a result is not one. -/
example : SSA.marker { callee := .fn "llvm.assume", args := [], ret := some (.i 32) } = false := by
  decide +kernel

/-- A marker does not erase an earlier write. -/
def writeMarkRead : Fn :=
  { name := "writeMarkRead", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := none, body := .store (.i 8) (.reg "p") (.int 0 8) 1 },
          { result := none,
            body := .call { callee := .fn "llvm.lifetime.end.p0", args := [.reg "p"], ret := none } },
          { result := some "v", body := .load (.i 8) (.reg "p") 1 }],
        term := .ret none }] }

example : AccessOrder.check writeMarkRead [] = false := by decide +kernel
