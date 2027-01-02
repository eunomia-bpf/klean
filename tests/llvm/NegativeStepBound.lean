import Solver.Flow.StepBound

/-! Negative soundness tests for `StepBound.check`, the rank checker that
`verifiedReturning` consumes: the entry cost must equal the claimed limit
exactly, every successor must cost no more than the current block's
credit, and every edge target must exist. A tampered rank, a dropped
successor, a cycle back to the entry, or an extra body instruction must
be rejected, while the untampered branching function is accepted. Each
rejection is a kernel computation paired with the untampered case, so a
checker that rejected everything (or accepted everything) fails. -/

open Klean.Llvm Solver.EndToEnd.StepBound

private def callStmt : Stmt :=
  { result := none, body := .call { callee := .fn "external", args := [], ret := none } }

private def pureStmt : Stmt :=
  { result := some "v", body := .binop .add {} 64 (.int 64 1) (.int 64 2) }

/-- Entry branches to `a` (one body instruction) and `b` (none). -/
private def branching : Fn :=
  { name := "branching", params := [("c", .i 1)], ret := .void, blocks := [
      { label := "entry", body := [], term := .cbr (.reg "c") "a" "b" },
      { label := "a", body := [pureStmt], term := .ret none },
      { label := "b", body := [], term := .ret none }] }

/-- Entry credit 2 pays for both successors: `a` costs 2, `b` costs 1. -/
example : check branching [("entry", 2), ("a", 0), ("b", 0)] 3 = true := by decide +kernel
-- The entry cost is exact: a limit above or below the cost is rejected.
example : check branching [("entry", 2), ("a", 0), ("b", 0)] 4 = false := by decide +kernel
example : check branching [("entry", 2), ("a", 0), ("b", 0)] 2 = false := by decide +kernel
-- Lowering the entry credit makes the entry cost match a smaller limit
-- but no longer pays for the expensive successor.
example : check branching [("entry", 1), ("a", 0), ("b", 0)] 2 = false := by decide +kernel
-- Raising the expensive successor's own credit inflates its cost past the
-- entry credit. The empty successor still fits: its cost rises to 2, equal
-- to the entry credit, which `≤` accepts, so only `a` is pinned here.
example : check branching [("entry", 2), ("a", 1), ("b", 0)] 3 = false := by decide +kernel
example : check branching [("entry", 2), ("a", 0), ("b", 1)] 3 = true := by decide +kernel
-- Omitting a rank leaves credit 0, so the entry cost no longer matches.
example : check branching [("a", 0), ("b", 0)] 3 = false := by decide +kernel
-- A rank for a label that is not a block does not pay for anything.
example : check branching [("ghost", 2), ("a", 0), ("b", 0)] 3 = false := by decide +kernel

-- An extra body instruction on the entry raises its cost by one.
example : check { _root_.branching with blocks := [
      { label := "entry", body := [pureStmt], term := .cbr (.reg "c") "a" "b" },
      { label := "a", body := [pureStmt], term := .ret none },
      { label := "b", body := [], term := .ret none }] }
    [("entry", 2), ("a", 0), ("b", 0)] 3 = false := by decide +kernel
-- A successor carrying an extra instruction costs more than the credit.
example : check { _root_.branching with blocks := [
      { label := "entry", body := [], term := .cbr (.reg "c") "a" "b" },
      { label := "a", body := [pureStmt, pureStmt], term := .ret none },
      { label := "b", body := [], term := .ret none }] }
    [("entry", 2), ("a", 0), ("b", 0)] 3 = false := by decide +kernel

-- Dropping a successor leaves an edge to a missing block.
example : check { _root_.branching with blocks := [
      { label := "entry", body := [], term := .cbr (.reg "c") "a" "b" },
      { label := "a", body := [pureStmt], term := .ret none }] }
    [("entry", 2), ("a", 0)] 3 = false := by decide +kernel
-- Renaming the entry leaves no block the limit is charged to.
example : check { _root_.branching with blocks := [
      { label := "start", body := [], term := .cbr (.reg "c") "a" "b" },
      { label := "a", body := [pureStmt], term := .ret none },
      { label := "b", body := [], term := .ret none }] }
    [("start", 2), ("a", 0), ("b", 0)] 3 = false := by decide +kernel
-- A successor branching back to the entry costs 3 against credit 0.
example : check { _root_.branching with blocks := [
      { label := "entry", body := [], term := .cbr (.reg "c") "a" "b" },
      { label := "a", body := [pureStmt], term := .ret none },
      { label := "b", body := [], term := .br "entry" }] }
    [("entry", 2), ("a", 0), ("b", 0)] 3 = false := by decide +kernel
-- A self-loop on the entry has no descending rank.
example : check { _root_.branching with blocks := [
      { label := "entry", body := [], term := .br "entry" },
      { label := "a", body := [pureStmt], term := .ret none },
      { label := "b", body := [], term := .ret none }] }
    [("entry", 2), ("a", 0), ("b", 0)] 3 = false := by decide +kernel

/-- A single returning call: body 1 plus terminator 1. -/
private def calling : Fn :=
  { name := "calling", params := [], ret := .void, blocks := [
      { label := "entry", body := [callStmt], term := .ret none }] }

example : check calling [] 2 = true := by decide +kernel
-- The limit is an equality, not a bound: inflating it is rejected.
example : check calling [] 3 = false := by decide +kernel
-- A spurious rank on the only block inflates its cost.
example : check calling [("entry", 1)] 2 = false := by decide +kernel
example : check calling [("entry", 1)] 3 = true := by decide +kernel
-- A call inside a cycle has no rank that descends to itself.
example : check { calling with blocks := [
      { label := "entry", body := [callStmt], term := .br "entry" }] } [] 2 = false := by
  decide +kernel
