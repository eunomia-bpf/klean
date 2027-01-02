import Solver.Llvm.Semantics

/-! Negative soundness tests for vector-lane operations: the extractor
lowers `extractelement`, `insertelement` and `shufflevector` to
`Instr.extram`, so a vector-lane read or write must produce no state at
all — never a scalar read, a tracked pair field, or a guessed word.
Each rejection is paired with the untampered scalar and pair neighbours
in the same slot, so a relaxation of `applyInstr` or of the block
executor breaks this file without being attributable to the run shape. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A vector-lane instruction binds nothing and changes nothing, whether
-- it names a result or not, and whatever operand shape it was extracted
-- from (constant, register, `undef` or `poison` index).
#guard (applyInstr empty (some "r") (.extram "other" 0 .undef .undef)).isNone
#guard (applyInstr empty none (.extram "other" 0 .undef .undef)).isNone
#guard (applyInstr empty (some "r") (.extram "other" 32 (.int 32 1) .undef)).isNone
#guard (applyInstr empty (some "r") (.extram "other" 64 (.reg "v") (.reg "idx"))).isNone

-- The same slot accepts a scalar add, so the rejections above are
-- attributable to the vector-lane form alone.
#guard (match applyInstr empty (some "r")
    (.binop .add {} 32 (.int 32 3) (.int 32 4)) with
  | some st => st.get "r" == some (.word 7) | none => false)

-- A vector-lane instruction in the entry block rejects the whole run,
-- even with fuel to spare and a constant return behind it.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .extram "other" 0 .undef .undef⟩],
      .ret (some (.int 32 7))⟩] } 3 [] = none := by decide
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .extram "other" 0 .undef .undef⟩],
      .ret (some (.int 32 7))⟩] } 5 [] = none := by decide

-- The untampered scalar entry returns its word through the same shape.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .binop .add {} 32 (.int 32 3) (.int 32 4)⟩],
      .ret (some (.reg "r"))⟩] } 3 [] = some 7 := by decide

-- A tracked 2-field pair still reads and writes its fields: refusing
-- vector lanes must not refuse aggregate member access. The checked
-- add seeds pair `p` as `(44, 1)`, then field 1 is overwritten with 9.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "p", .checked .add false 8 (.int 64 200) (.int 64 100)⟩,
      ⟨some "u", .insertvalue (.reg "p") (.int 64 9) 1⟩,
      ⟨some "r", .extractvalue (.reg "u") 1⟩],
      .ret (some (.reg "r"))⟩] } 3 [] = some 9 := by decide
