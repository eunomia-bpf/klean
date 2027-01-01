import Solver.EndToEnd.DefinedStores

open Klean.Llvm Solver.EndToEnd.DefinedStores

/-- A loop stores its counter, which is a phi over the entry argument and
its own back edge value. -/
def counting : Fn :=
  { name := "counting", params := [("x", .i 32), ("p", .ptr)], ret := .void, blocks := [
      { label := "entry", body := [], term := .br "loop" },
      { label := "loop",
        body := [{ result := some "i",
                   body := .phi (.i 32) [(.reg "x", "entry"), (.reg "next", "loop")] },
                 { result := some "next",
                   body := .binop .add {} 32 (.reg "i") (.int 32 1) },
                 { result := none, body := .store (.i 32) (.reg "p") (.reg "i") 4 }],
        term := .br "loop" }] }

theorem counting_defined : Verified counting ⟨["x", "i", "next"], false⟩ :=
  verified (by decide +kernel)

/-- Every incoming value of a tracked phi must be tracked. -/
example : check counting ⟨["x", "i"], false⟩ = false := by decide +kernel

/-- A poison incoming value is rejected. -/
def poisoned : Fn :=
  { counting with blocks := [
      { label := "entry",
        body := [{ result := some "i", body := .phi (.i 32) [(.poison, "")] },
                 { result := none, body := .store (.i 32) (.reg "p") (.reg "i") 4 }],
        term := .ret none }] }

example : check poisoned ⟨["i"], false⟩ = false := by decide +kernel

/-- A phi must not follow another instruction. -/
def late : Fn :=
  { counting with blocks := [
      { label := "entry",
        body := [{ result := some "y",
                   body := .binop .add {} 32 (.reg "x") (.int 32 1) },
                 { result := some "i", body := .phi (.i 32) [(.reg "x", "")] },
                 { result := none, body := .store (.i 32) (.reg "p") (.reg "i") 4 }],
        term := .ret none }] }

example : check late ⟨["x", "y", "i"], false⟩ = false := by decide +kernel

/-- A returning call after the leading phis keeps the tracked registers. -/
def announcing : Fn :=
  { counting with blocks := [
      { label := "entry", body := [], term := .br "done" },
      { label := "done",
        body := [{ result := some "i", body := .phi (.i 32) [(.reg "x", "entry")] },
                 { result := none,
                   body := .call { callee := .fn "external", args := [], ret := none } },
                 { result := none, body := .store (.i 32) (.reg "p") (.reg "i") 4 }],
        term := .ret none }] }

theorem announcing_defined : VerifiedReturning announcing ⟨["x", "i"], false⟩ :=
  verifiedReturning (by decide +kernel)
