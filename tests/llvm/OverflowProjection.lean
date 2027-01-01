import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

private def checked (a : State) (u v : Val) (w : Nat := 8) :=
  advance a ⟨some "p", .checked .mul false w u v⟩

private def pair := checked ⟨[], none⟩ (.int 8 255) (.int 8 2)

private def field (i : Nat) := Instr.extractvalue (.reg "p") i

-- Overflow leaves both projections defined. Read the flag first.
example : OverflowOp.mul.eval false 8 (.word 255) (.word 2) = (.word 254, .word 1) := rfl
example : inferValue pair (field 1) = some (some ⟨0, 1⟩) := rfl
example : inferValue (advance pair ⟨some "flag", field 1⟩) (field 0) =
    some (some ⟨0, 255⟩) := rfl

-- No scalar fact for the whole pair, another register or a third field.
example : lookup pair.regs "p" = none := rfl
example : inferValue pair (.extractvalue (.reg "other") 0) = none := rfl
example : inferValue pair (field 2) = none := rfl

-- A new checked statement must invalidate the old pair even when it fails
-- to establish a fresh fact. Crossing a block edge forgets the pair too.
example : inferValue (checked pair .poison (.int 8 1)) (field 0) = none := rfl
example : inferValue (checked pair (.int 8 1) .poison) (field 1) = none := rfl
example : inferValue (checked pair (.int 8 1) (.int 8 1) 0) (field 1) = none := rfl
example : inferValue (start ⟨"entry", "next", pair.regs⟩) (field 0) = none := rfl
