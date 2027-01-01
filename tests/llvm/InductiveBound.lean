import Solver.Certificate.InductiveBound

open Klean.Llvm Solver.Certificate

-- One entry visit followed by at most two visits on the back edge.
-- The guard refines q to [1,25] there and to zero on exit.
private def digits (divisor : Int) : Fn :=
  { name := "digits", params := [("input", .i 64)], ret := .i 8, blocks := [
    ⟨"entry", [⟨some "seed", .trunc 64 8 (.reg "input")⟩], .br "loop"⟩,
    ⟨"loop", [
      ⟨some "i", .phi (.i 8) [(.reg "seed", "entry"), (.reg "q", "loop")]⟩,
      ⟨some "q", .binop .udiv {} 8 (.reg "i") (.int 8 divisor)⟩,
      ⟨some "again", .icmp .ne 8 (.reg "q") (.int 8 0)⟩],
      .cbr (.reg "again") "loop" "exit"⟩,
    ⟨"exit", [], .ret (some (.reg "q"))⟩] }

private def rows (dest split : Nat) : InductiveBound.Table := #[
  ⟨⟨"", "entry", [("input", none)]⟩, 15, 1, 0, none⟩,
  ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, dest, 3, none⟩,
  ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩)]⟩, 9, 2, 3, some ("q", [split])⟩,
  ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩]

example : LoopBound.Verified (digits 10) 15 :=
  InductiveBound.verified (rows := rows 2 3) (by decide +kernel)

-- Wrong predecessor, missing row, uncovered band, insufficient budget,
-- and a recurrence with no strict drop all fail independently.
example : InductiveBound.check (digits 10) (rows 1 3) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 4 3) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 2 2) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 2 3) 14 = false := by decide +kernel
example : InductiveBound.check (digits 1) (rows 2 3) 15 = false := by decide +kernel

-- Older unordered certificates can offer more than one invariant per edge.
example : Reduced.edge #[⟨"z", "l", []⟩, ⟨"a", "l", [("missing", none)]⟩,
    ⟨"a", "l", []⟩] "a" "l" [] = true := by decide +kernel
