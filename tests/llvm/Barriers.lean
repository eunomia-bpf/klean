import Solver.EndToEnd.AccessOrder
import Solver.EndToEnd.ReadOnly

open Klean.Llvm Solver.EndToEnd

def fenced (template : String) : Fn :=
  { name := "fenced", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := none,
                   body := .call { callee := .asm template true, args := [], ret := none } }],
        term := .ret none }] }

theorem barrier_excludes : ReadOnly.VerifiedReturning (fenced "") :=
  ReadOnly.verifiedReturning (by decide +kernel)

theorem barrier_ordered : AccessOrder.VerifiedReturning (fenced " \n\t") :=
  AccessOrder.verifiedReturning (m := []) (by decide +kernel)

/- The machine without returns still rejects the call, and so does any instruction. -/
example : ReadOnly.check (fenced "") = false := by decide +kernel
example : ReadOnly.checkReturning (fenced "mfence") = false := by decide +kernel
example : AccessOrder.check (fenced "mfence") [] true = false := by decide +kernel

/-- A barrier does not erase an earlier write. -/
def writeFenceRead : Fn :=
  { name := "writeFenceRead", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := none, body := .store (.i 8) (.reg "p") (.int 0 8) 1 },
          { result := none,
            body := .call { callee := .asm "" true, args := [], ret := none } },
          { result := some "v", body := .load (.i 8) (.reg "p") 1 }],
        term := .ret none }] }

example : AccessOrder.check writeFenceRead [] true = false := by decide +kernel
