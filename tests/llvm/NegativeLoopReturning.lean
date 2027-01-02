import Solver.Certificate.InductiveBound

/-! Negative soundness tests for the returning loop-bound gates that no
other negative suite pins: `InductiveBound.checkReturning` and
`LoopBound.returningBody` accept a call that returns (unlike
`InductiveBound.check`, which refuses every non-local call), but still
reject an `extram`, a `callbr` terminator, and a tampered guard. The
acceptance is paired with the `check` rejection of the same function,
and every rejection is paired with the untampered acceptance, so a
gate that collapsed the two bodies into one fails this file. -/

open Klean.Llvm Solver.Certificate

-- The `digits` loop from the indexed-bound suite, whose row plan is
-- already pinned: the back edge carries `q` in `[1,25]` with one band
-- split at 3, and the exit edge carries `q` in `[0,0]`.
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

private def rows (dest split : Nat) : InductiveBound.Table := #[
  ⟨⟨"", "entry", [("input", none)]⟩, 15, 1, 0, none⟩,
  ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, dest, 3, none⟩,
  ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩), ("seed", some ⟨0, 255⟩)]⟩, 9, 2, 3,
    some ("q", [split])⟩,
  ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩]

-- The `digits` loop with extra statements appended to the entry block
-- (after the `seed` truncation) and a chosen exit terminator.
private def digitsEntry (extra : List Stmt) (term : Term) : Fn :=
  { name := "digits", params := [("input", .i 64)], ret := .i 8, blocks := [
    ⟨"entry", ⟨some "seed", .trunc 64 8 (.reg "input")⟩ :: extra, .br "loop"⟩,
    ⟨"loop", [
      ⟨some "i", .phi (.i 8) [(.reg "seed", "entry"), (.reg "q", "loop")]⟩,
      ⟨some "q", .binop .udiv {} 8 (.reg "i") (.int 8 10)⟩,
      ⟨some "again", .icmp .ne 8 (.reg "q") (.int 8 0)⟩],
      .cbr (.reg "again") "loop" "exit"⟩,
    ⟨"exit", [], term⟩] }

private def callStmt : List Stmt :=
  [⟨some "v", .call ⟨.fn "f", [], some (.i 8), false⟩⟩]
private def extramStmt : List Stmt :=
  [⟨some "v", .extram "other" 8 .undef .undef⟩]

private def digitsEntryCall : Fn := digitsEntry callStmt (.ret (some (.reg "q")))
private def digitsEntryExtram : Fn :=
  digitsEntry extramStmt (.ret (some (.reg "q")))
private def digitsCallbr : Fn :=
  digitsEntry [] (.callbr ⟨.fn "f", [], some (.i 8), false⟩ "loop" [])

-- The entry row with one extra unit of credit, for the two-statement
-- entry block: the entry visit now pays 16 - 3 = 13, exactly the
-- entry-to-loop row's limit.
private def rowsEntry (dest split : Nat) : InductiveBound.Table := #[
  ⟨⟨"", "entry", [("input", none)]⟩, 16, 1, 0, none⟩,
  ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, dest, 3, none⟩,
  ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩), ("seed", some ⟨0, 255⟩)]⟩, 9, 2, 3,
    some ("q", [split])⟩,
  ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩]

-- The untampered loop verifies under the returning gate, as it does
-- under `check`.
example : InductiveBound.checkReturning (digits .udiv 10 .ne (.reg "q") 0)
    (rows 2 3) 15 = true := by decide +kernel

-- A call in the entry block is a returning call: the returning gate
-- accepts it with the entry row's extra credit (and the matching
-- global limit), while `check` refuses the same function because
-- `.fn "f"` is not a local call.
example : InductiveBound.checkReturning digitsEntryCall (rowsEntry 2 3) 16 = true :=
  by decide +kernel
example : InductiveBound.check digitsEntryCall (rowsEntry 2 3) 16 = false :=
  by decide +kernel

-- An `extram` in the same entry slot is not a returning call: the
-- returning gate rejects it even though the row plan still fits the
-- two-statement body.
example : InductiveBound.checkReturning digitsEntryExtram (rowsEntry 2 3) 16 = false :=
  by decide +kernel
example : InductiveBound.check digitsEntryExtram (rowsEntry 2 3) 16 = false :=
  by decide +kernel

-- A `callbr` terminator is not a local terminator, so the returning
-- gate rejects it on the body alone, before the rows are consulted.
example : InductiveBound.checkReturning digitsCallbr (rows 2 3) 15 = false :=
  by decide +kernel
example : InductiveBound.check digitsCallbr (rows 2 3) 15 = false := by decide +kernel

-- The returning gate still consults the rows: the guard tamper that
-- `check` rejects (testing the undivided input) rejects here too.
example : InductiveBound.checkReturning (digits .udiv 10 .ne (.reg "i") 0)
    (rows 2 3) 15 = false := by decide +kernel
example : InductiveBound.checkReturning (digits .udiv 1 .ne (.reg "q") 0)
    (rows 2 3) 15 = false := by decide +kernel

-- The body gates themselves: a call passes `returningBody` and fails
-- `internalBody`, an `extram` fails both, and a `callbr` fails both.
-- A plain return passes both, so neither gate rejects everything.
private def oneBlock (body : List Stmt) (term : Term) : Fn :=
  { name := "f", params := [], ret := .i 8, blocks := [⟨"entry", body, term⟩] }

example : LoopBound.returningBody (oneBlock callStmt (.ret none)) = true := by decide
example : Cutpoint.internalBody (oneBlock callStmt (.ret none)) = false := by decide
example : LoopBound.returningBody (oneBlock extramStmt (.ret none)) = false := by decide
example : Cutpoint.internalBody (oneBlock extramStmt (.ret none)) = false := by decide
example : LoopBound.returningBody
    (oneBlock [] (.callbr ⟨.fn "f", [], some (.i 8), false⟩ "next" [])) = false := by decide
example : Cutpoint.internalBody
    (oneBlock [] (.callbr ⟨.fn "f", [], some (.i 8), false⟩ "next" [])) = false := by decide
example : LoopBound.returningBody (oneBlock [] (.ret none)) = true := by decide
example : Cutpoint.internalBody (oneBlock [] (.ret none)) = true := by decide
