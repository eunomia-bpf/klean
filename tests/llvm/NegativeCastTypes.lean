import Solver.Llvm.Semantics

/-! Negative soundness tests for non-integer `zext`/`sext`/`trunc` sides,
the Lean half of the extractor's non-integer-cast rejection (the
extractor half is `tests/extractor/test_negative_cast_types.py`): a
cast whose source or destination is a float or pointer is emitted as
`Instr.extram`, so it must produce no state at all — never a word read
at a guessed width — while the same cast at integer widths extends or
truncates the bound word normally. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A non-integer cast rejects outright, named or not, and at any width
-- the guessed default would have supplied.
#guard (applyInstr empty (some "r") (.extram "non-integer cast" 0 .undef .undef)).isNone
#guard (applyInstr empty none (.extram "non-integer cast" 0 .undef .undef)).isNone
#guard (applyInstr empty (some "r") (.extram "non-integer cast" 32 (.int 32 1) .undef)).isNone
#guard (applyInstr empty (some "r") (.extram "non-integer cast" 64 (.reg "a") (.reg "x"))).isNone

-- A non-integer cast in the entry block rejects the whole run, even
-- with fuel to spare and a constant return behind it.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .extram "non-integer cast" 0 .undef .undef⟩],
      .ret (some (.int 32 7))⟩] } 3 [] = none := by decide

-- The untampered integer neighbours compute: a `zext` keeps the low
-- word, a `sext` sign-extends it, and a `trunc` drops the high bits.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 255) false) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 255)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 1)) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 300) {}) with
  | some st => st.get "v" == some (.word 44) | none => false)

-- The same integer entry returns its extended word through the same
-- shape the rejected cast would have taken.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .zext 8 32 (.int 8 255) false⟩],
      .ret (some (.reg "r"))⟩] } 3 [] = some 255 := by decide
