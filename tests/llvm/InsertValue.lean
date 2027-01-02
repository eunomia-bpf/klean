import Solver.Llvm.Effect

/-! Pair-form `insertvalue` keeps the other field, and only pairs. -/

open Klean.Llvm

private def program (body : List Stmt) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry", body,
      .ret (some (.reg "%out"))⟩] }

private def start : Rt := { mem := { next := 1, blocks := [] } }

private def pair : Stmt := ⟨some "%p", .checked .add false 8 (.int 8 200) (.int 8 100)⟩

-- The checked pair is (44, 1). Inserting into field 1 keeps 44; inserting
-- into field 0 replaces it and keeps the flag.
#guard (runFn (program [pair, ⟨some "%q", .insertvalue (.reg "%p") (.int 64 7) 1⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 0⟩]) 3 start).map Scalar.concrete
  == some (some 44)
#guard (runFn (program [pair, ⟨some "%q", .insertvalue (.reg "%p") (.int 64 7) 1⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 1⟩]) 3 start).map Scalar.concrete
  == some (some 7)
#guard (runFn (program [pair, ⟨some "%q", .insertvalue (.reg "%p") (.int 64 9) 0⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 0⟩]) 3 start).map Scalar.concrete
  == some (some 9)
#guard (runFn (program [pair, ⟨some "%q", .insertvalue (.reg "%p") (.int 64 9) 0⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 1⟩]) 3 start).map Scalar.concrete
  == some (some 1)

-- A poisoned inserted value poisons only its field.
#guard (runFn (program [pair, ⟨some "%q", .insertvalue (.reg "%p") .poison 0⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 1⟩]) 3 start).map Scalar.concrete
  == some (some 1)
#guard (runFn (program [pair, ⟨some "%q", .insertvalue (.reg "%p") .poison 0⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 0⟩]) 3 start).map Scalar.concrete
  == some none

-- No other index, source shape, or missing pair can be updated.
#guard (runFn (program [pair, ⟨some "%q", .insertvalue (.reg "%p") (.int 64 1) 2⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 0⟩]) 3 start).isNone
#guard (runFn (program [pair, ⟨some "%q", .insertvalue (.reg "%other") (.int 64 1) 0⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 0⟩]) 3 start).isNone
#guard (runFn (program [pair, ⟨some "%q", .insertvalue .undef (.int 64 1) 0⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 0⟩]) 3 start).isNone

-- The local effect machine executes the same step.
#guard (Effect.runLocal (program [pair, ⟨some "%q", .insertvalue (.reg "%p") (.int 64 7) 1⟩,
    ⟨some "%out", .extractvalue (.reg "%q") 1⟩]) 3 start).map Scalar.concrete
  == some (some 7)
