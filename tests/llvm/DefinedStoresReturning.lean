import Solver.EndToEnd.DefinedStores

open Klean.Llvm Solver.EndToEnd.DefinedStores

/-- A returning call followed by a store of the argument. -/
def publishing : Fn :=
  { name := "publishing", params := [("x", .i 32), ("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := some "status",
                   body := .call { callee := .fn "external", args := [], ret := some (.i 32) } },
                 { result := none, body := .store (.i 32) (.reg "p") (.reg "x") 4 }],
        term := .ret none }] }

theorem publishing_defined : VerifiedReturning publishing ⟨["x"], false⟩ :=
  verifiedReturning (by decide +kernel)

/-- The call-free checker still refuses the call. -/
example : check publishing ⟨["x"], false⟩ = false := by decide +kernel

/-- The callee chooses its result, so storing it is not covered. -/
def forwarding : Fn :=
  { publishing with blocks := [
      { label := "entry",
        body := [{ result := some "status",
                   body := .call { callee := .fn "external", args := [], ret := some (.i 32) } },
                 { result := none, body := .store (.i 32) (.reg "p") (.reg "status") 4 }],
        term := .ret none }] }

example : checkReturning forwarding ⟨["status"], true⟩ = false := by decide +kernel

/-- A write-free intrinsic returns without writing memory, so it counts as a
returning call for this checker. -/
def trapCall : Fn :=
  { publishing with blocks := [
      { label := "entry",
        body := [{ result := none,
                   body := .call { callee := .fn "llvm.trap", args := [], ret := none } }],
        term := .ret none }] }

theorem trapCall_defined : VerifiedReturning trapCall ⟨[], false⟩ :=
  verifiedReturning (by decide +kernel)

/-- An intrinsic that writes memory is an effect of the caller, not a
returning call. -/
def intrinsicCall : Fn :=
  { publishing with blocks := [
      { label := "entry",
        body := [{ result := none,
                   body := .call { callee := .fn "llvm.memcpy.p0.p0.i64", args := [], ret := none } }],
        term := .ret none }] }

example : checkReturning intrinsicCall ⟨[], false⟩ = false := by decide +kernel
