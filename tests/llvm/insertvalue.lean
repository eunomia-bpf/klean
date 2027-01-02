import Solver.Llvm.Effect

/-! `insertvalue` into a 2-field pair: the inserted field reads back, the
other field is unchanged, and an index outside `{0, 1}` fails. -/

open Klean.Llvm

private def program (idx : Nat) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry",
      [⟨some "%pair", .checked .add false 8 (.int 64 200) (.int 64 100)⟩,
       ⟨some "%upd", .insertvalue (.reg "%pair") (.int 64 42) idx⟩,
       ⟨some "%a", .extractvalue (.reg "%upd") 0⟩,
       ⟨some "%b", .extractvalue (.reg "%upd") 1⟩],
      .ret (some (.reg "%b"))⟩] }

private def start : Rt := { mem := { next := 1, blocks := [] } }

-- `200 + 100` wraps to 44 with overflow flag 1; inserting 42 at field 0
-- keeps the flag, so the returned field 1 is still 1.
#guard (runFn (program 0) 2 start).map Scalar.concrete == some (some 1)
-- Inserting at field 1 replaces the flag, keeping field 0's wrapped sum.
#guard (runFn (program 1) 2 start).map Scalar.concrete == some (some 42)

private def field0 (idx : Nat) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry",
      [⟨some "%pair", .checked .add false 8 (.int 64 200) (.int 64 100)⟩,
       ⟨some "%upd", .insertvalue (.reg "%pair") (.int 64 42) idx⟩,
       ⟨some "%a", .extractvalue (.reg "%upd") 0⟩],
      .ret (some (.reg "%a"))⟩] }

#guard (runFn (field0 0) 2 start).map Scalar.concrete == some (some 42)
#guard (runFn (field0 1) 2 start).map Scalar.concrete == some (some 44)
#guard (runFn (field0 1) 2 start).map Scalar.concrete != some (some 42)
-- An index outside the pair is an untracked aggregate: the choice decides it.
#guard (runFn (field0 2) 2 { start with choices := fun _ => 6 }).map Scalar.concrete ==
    some (some 3)
-- Inserting into a register that holds no pair is an untracked aggregate too.
#guard (runFn (field0 0) 2 start).isSome
#guard (runFn ({ name := "g", params := [], ret := .i 64, blocks := [⟨"entry",
      [⟨some "%upd", .insertvalue (.reg "%missing") (.int 64 1) 0⟩],
      .ret (some (.reg "%upd"))⟩] } : Fn) 2 { start with choices := fun _ => 6 })
    == some (.word 3)
