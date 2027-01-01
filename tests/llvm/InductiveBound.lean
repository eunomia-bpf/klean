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

open InductiveBound.Linear

-- Pay the first traversal separately. Rows 3 and 5 then carry the
-- concrete rank through the header phi and the guarded latch.
private def counter (op : BinOp) (fl : Flags) (step : Int) (q : IcmpPred)
    (limit : Int) (back : String := "next") (cond : String := "again") : Fn :=
  { name := "counter", params := [], ret := .i 8, blocks := [
    ⟨"entry", [], .br "head"⟩,
    ⟨"head", [⟨some "i", .phi (.i 8) [(.int 8 8, "entry"), (.reg back, "body")]⟩], .br "body"⟩,
    ⟨"body", [
      ⟨some "next", .binop op fl 8 (.reg "i") (.int 8 step)⟩,
      ⟨some "again", .icmp q 8 (.reg "next") (.int 8 limit)⟩],
      .cbr (.reg cond) "head" "exit"⟩,
    ⟨"exit", [], .ret (some (.reg "next"))⟩] }

private def plan (k : Nat) : Plan := #[
  ⟨"", "entry", 1292, 0, "", 0, 0, 0, 1, 0⟩,
  ⟨"entry", "head", 1291, 0, "", 0, 0, 0, 2, 0⟩,
  ⟨"head", "body", 1289, 0, "", 0, 0, 0, 3, 4⟩,
  ⟨"body", "head", 6, 5, "next", 8, k, 0, 5, 0⟩,
  ⟨"body", "exit", 1, 0, "", 0, 0, 0, 0, 0⟩,
  ⟨"head", "body", 4, 5, "i", 8, k, 0, 3, 4⟩]

example : LoopBound.Verified (counter .add {nuw := true} 1 .ult 20) 1292 :=
  verified (a := plan 0) (by decide +kernel)
example : LoopBound.Verified (counter .sub {} 1 .ne 0) 1292 :=
  verified (a := plan 1) (by decide +kernel)
example : LoopBound.Verified (counter .add {} (-4) .ugt 3) 1292 :=
  verified (a := plan 4) (by decide +kernel)

-- Even steps cannot hit an odd target. A missing guard, a stale phi
-- input, a zero increment and a short stride guard each invalidate replay.
example : check (counter .add {} 2 .ne 9) (plan 0) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0 "next" "i") (plan 1) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0 "i") (plan 1) 1292 = false := by decide +kernel
example : check (counter .add {nuw := true} 0 .ult 20) (plan 0) 1292 = false := by decide +kernel
example : check (counter .sub {} 4 .ugt 2) (plan 4) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0) (plan 1) 1291 = false := by decide +kernel
