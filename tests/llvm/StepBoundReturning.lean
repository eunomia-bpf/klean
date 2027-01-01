import Solver.EndToEnd.StepBound

open Klean.Llvm Solver.EndToEnd.StepBound

/-- One returning call followed by a return. -/
def calling : Fn :=
  { name := "calling", params := [], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := none,
                   body := .call { callee := .fn "external", args := [], ret := none } }],
        term := .ret none }] }

/-- The call and the terminator are each one own step. -/
theorem calling_bound : VerifiedReturning calling [] 2 :=
  verifiedReturning (by decide +kernel)

example : check calling [] 1 = false := by decide +kernel

/-- A call inside a cycle has no rank. -/
def spinning : Fn :=
  { calling with blocks := [
      { label := "entry",
        body := [{ result := none,
                   body := .call { callee := .fn "external", args := [], ret := none } }],
        term := .br "entry" }] }

example : check spinning [] 2 = false := by decide +kernel
