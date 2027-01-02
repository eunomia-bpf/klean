import Solver.Llvm.Semantics

/-! Negative soundness tests for vector-lane instructions the scalar
replay does not model: `extractelement`, `insertelement` and
`shufflevector` are extracted as `Instr.extram` (see
`tests/extractor/test_negative_vector_lanes.py`), and every `extram`
shape must be rejected by `applyInstr` and by `runEntry`, regardless of
result binding, operand values, or whether the lane index is a constant
or a register. The untampered scalar neighbours — an `add` and an
`extractvalue` — still execute, so a rejection is attributable to the
vector-lane shape, not to a wholesale refusal of the block shape. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- An `extractelement` lowered to `extram` rejects with a result name
-- and with no result name, for a constant lane and for a register lane.
#guard (applyInstr empty (some "v") (.extram "other" 0 .undef .undef)).isNone
#guard (applyInstr empty none (.extram "other" 0 .undef .undef)).isNone
#guard (applyInstr empty (some "v") (.extram "other" 32 (.int 32 1) (.int 32 0))).isNone
#guard (applyInstr empty (some "v") (.extram "other" 32 (.reg "vec") (.reg "k"))).isNone
-- A non-zero width and concrete operands do not rescue an `extram`.
#guard (applyInstr empty (some "v") (.extram "other" 64 (.int 64 5) (.int 64 1))).isNone

-- A vector-lane `extram` in the entry block rejects the whole run,
-- even with fuel to spare, while the block never reaches its return.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .extram "other" 0 .undef .undef⟩],
      .ret (some (.int 32 7))⟩] } 3 [] = none := by decide
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .extram "other" 32 (.int 32 1) (.int 32 0)⟩],
      .ret (some (.int 32 7))⟩] } 5 [] = none := by decide

-- The untampered scalar neighbours still execute: an `add` returns
-- its word and an `extractvalue` reads a tracked pair field, so the
-- rejections above are attributable to the vector-lane shape.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .binop .add {} 32 (.int 32 3) (.int 32 4)⟩],
      .ret (some (.reg "r"))⟩] } 3 [] = some 7 := by decide
#guard (match applyInstr empty (some "p") (.checked .add false 8 (.int 64 200) (.int 64 100)) with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 0) with
      | some st' => st'.get "a" == some (.word 44) | none => false
  | none => false)
