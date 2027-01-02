import Solver.Llvm.Semantics

/-! Negative soundness tests for the shared phi source: every leading phi
of a block visit reads the predecessor's register list, not the list
written by an earlier phi in the same visit. A second phi that reads the
first phi's result name therefore lags one iteration behind; a semantics
change that reads the current list would make it track the first phi
exactly and break this file. Each lagging verdict is paired with the same
loop returning the first phi's value, which gives the bound. -/

open Klean.Llvm

-- `j`'s body-edge incoming is `%i`, the first phi's result. On the
-- second visit it must read the predecessor's `%i` (1), not the `%i`
-- just written by the first phi (2), so the return lags the bound by one.
private def lag : Fn :=
  { name := "lag", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "j", .phi (.i 32) [(.int 32 0, "entry"), (.reg "i", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "j"))⟩] }

example : runEntry lag 20 [3] = some 2 := by decide
example : runEntry lag 20 [1] = some 0 := by decide
example : runEntry lag 20 [5] = some 4 := by decide
example : runEntry lag 20 [0] = some 0 := by decide
example : runEntryValue lag 20 [3] = some (.word 2) := by decide

-- The same loop returning `i` gives the bound itself, so the lag is
-- attributable to the phi source, not to the counter step.
private def lagI : Fn := { lag with blocks := lag.blocks.map fun b =>
  if b.label = "done" then ⟨"done", [], .ret (some (.reg "i"))⟩ else b }
example : runEntry lagI 20 [3] = some 3 := by decide
example : runEntry lagI 20 [1] = some 1 := by decide

