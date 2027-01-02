import Solver.Certificate.InductiveBound

/-! Negative soundness tests for the indexed inductive loop bound that the
other negative suites do not pin: a `digits` loop (divide by 10 until the
quotient is zero) whose guard, recurrence, or rank is tampered must be
rejected by the Lean checker, while the untampered loop verifies. The
tampered guard `%i != 0` is the sharpest case: the search still proposes
a (different) plan for it, but the plan issued for the `q != 0` guard
does not check against it. -/

open Klean.Llvm Solver.Certificate

private def digits (op : BinOp) (divisor : Int) (guard : IcmpPred)
    (lhs : Val) (rhs : Int) : Fn :=
  { name := "digits", params := [("input", .i 64)], ret := .i 8, blocks := [
    ⟨"entry", [⟨some "seed", .trunc 64 8 (.reg "input")⟩], .br "loop"⟩,
    ⟨"loop", [
      ⟨some "i", .phi (.i 8) [(.reg "seed", "entry"), (.reg "q", "loop")]⟩,
      ⟨some "q", .binop op {} 8 (.reg "i") (.int 8 divisor)⟩,
      ⟨some "again", .icmp guard 8 lhs (.int 8 rhs)⟩],
      .cbr (.reg "again") "loop" "exit"⟩,
    ⟨"exit", [], .ret (some (.reg "q"))⟩] }

-- The plan the search issues for `digits .udiv 10 .ne %q 0`: the back
-- edge carries q in [1,25] with a single band split at 3, and the exit
-- edge carries q in [0,0].
private def rows (dest split : Nat) : InductiveBound.Table := #[
  ⟨⟨"", "entry", [("input", none)]⟩, 15, 1, 0, none⟩,
  ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, dest, 3, none⟩,
  ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩), ("seed", some ⟨0, 255⟩)]⟩, 9, 2, 3,
    some ("q", [split])⟩,
  ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩]

example : InductiveBound.check (digits .udiv 10 .ne (.reg "q") 0) (rows 2 3) 15 = true :=
  by decide +kernel

-- The guard must test the quotient: testing the undivided input keeps
-- the loop running past the bound the plan pays for, and flipping the
-- predicate or the compared constant breaks the exit band the same way.
example : InductiveBound.check (digits .udiv 10 .ne (.reg "i") 0) (rows 2 3) 15 = false :=
  by decide +kernel
example : InductiveBound.check (digits .udiv 10 .eq (.reg "q") 0) (rows 2 3) 15 = false :=
  by decide +kernel
example : InductiveBound.check (digits .udiv 10 .ult (.reg "q") 0) (rows 2 3) 15 = false :=
  by decide +kernel
example : InductiveBound.check (digits .udiv 10 .ne (.reg "q") 1) (rows 2 3) 15 = false :=
  by decide +kernel

-- The recurrence must be the unsigned division the plan's bands were
-- derived from: a signed division admits negative quotients outside
-- the [1,25] back-edge band, and dividing by 1 never contracts.
example : InductiveBound.check (digits .sdiv 10 .ne (.reg "q") 0) (rows 2 3) 15 = false :=
  by decide +kernel
example : InductiveBound.check (digits .udiv 1 .ne (.reg "q") 0) (rows 2 3) 15 = false :=
  by decide +kernel

-- The rank names the quotient and one split: naming the seed instead,
-- dropping the split, or replacing the back-edge interval with no rank
-- at all leaves the contracting recurrence unaccounted for.
example : InductiveBound.check (digits .udiv 10 .ne (.reg "q") 0)
    #[⟨⟨"", "entry", [("input", none)]⟩, 15, 1, 0, none⟩,
      ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, 2, 3, none⟩,
      ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩), ("seed", some ⟨0, 255⟩)]⟩, 9, 2, 3,
        some ("seed", [3])⟩,
      ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩] 15 = false :=
  by decide +kernel
example : InductiveBound.check (digits .udiv 10 .ne (.reg "q") 0)
    #[⟨⟨"", "entry", [("input", none)]⟩, 15, 1, 0, none⟩,
      ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, 2, 3, none⟩,
      ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩), ("seed", some ⟨0, 255⟩)]⟩, 9, 2, 3,
        none⟩,
      ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩] 15 = false :=
  by decide +kernel
example : InductiveBound.check (digits .udiv 10 .ne (.reg "q") 0) (rows 2 2) 15 = false :=
  by decide +kernel

-- The entry budget and the back-edge limit are exact: one less in
-- either place breaks the descent chain the entry row starts.
example : InductiveBound.check (digits .udiv 10 .ne (.reg "q") 0) (rows 2 3) 14 = false :=
  by decide +kernel
example : InductiveBound.check (digits .udiv 10 .ne (.reg "q") 0)
    #[⟨⟨"", "entry", [("input", none)]⟩, 15, 1, 0, none⟩,
      ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, 2, 3, none⟩,
      ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩), ("seed", some ⟨0, 255⟩)]⟩, 8, 2, 3,
        some ("q", [3])⟩,
      ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩] 15 = false :=
  by decide +kernel

-- Swapping the yes/no row indices on the entry edge sends the first
-- visit to the exit row instead of the back-edge row.
example : InductiveBound.check (digits .udiv 10 .ne (.reg "q") 0) (rows 3 3) 15 = false :=
  by decide +kernel
