import Solver.Llvm.Semantics

/-! Negative soundness tests for `Instr.checked` at the widths and operand
kinds the main checked suite does not pin: a width-`0` checked instruction
is refused outright (there is no width to mask or overflow at), an
unbound operand rejects instead of defaulting to word 0, width-`1` signed
and unsigned boundaries split at the single representable sign bit, and a
poison operand poisons the whole pair end to end through `extractvalue`
while an `undef` operand computes on the zero witness. Each rejection is
paired with the untampered pair at the same width. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

private def pair (op : OverflowOp) (signed : Bool) (w : Nat) (a b : Val) :
    Option (Scalar × Scalar) :=
  (applyInstr empty (some "p") (.checked op signed w a b)).bind
    fun st => st.pairs[0]?.map Prod.snd

-- Width `0` has no overflow test: the guard refuses the instruction
-- whatever the operands, rather than masking both to zero and reporting
-- a clean pair.
#guard (applyInstr empty (some "p") (.checked .add false 0 (.int 0 1) (.int 0 1))).isNone
#guard (applyInstr empty (some "p") (.checked .mul true 0 .undef .null)).isNone
#guard (applyInstr empty (some "p") (.checked .sub false 0 .poison .poison)).isNone
-- The same instruction at width 1 computes.
#guard pair .add false 1 (.int 1 1) (.int 1 1) = some (.word 0, .word 1)
#guard pair .add false 1 (.int 1 1) (.int 1 0) = some (.word 1, .word 0)

-- An unbound operand rejects the whole pair; it is not word 0, and a
-- poison operand in the same slot poisons both fields instead.
#guard (applyInstr empty (some "p") (.checked .add false 8 (.reg "missing") (.int 8 1))).isNone
#guard (applyInstr empty (some "p") (.checked .add false 8 (.int 8 1) (.reg "missing"))).isNone
#guard pair .add false 8 (.int 8 1) .poison = some (.poison, .poison)
#guard pair .add false 8 .poison (.int 8 1) = some (.poison, .poison)
-- `undef` and `null` read as word 0, so the pair is computed on that
-- witness even in the slot an unbound register would have rejected.
#guard pair .add false 8 (.int 8 255) .undef = some (.word 255, .word 0)
#guard pair .sub false 8 .null (.int 8 1) = some (.word 255, .word 1)

-- Width `1` signed range is `[-1, 0]`: `1 + 1` overflows signed and
-- unsigned alike, `0 + 1` is clean signed, and `-1 + -1` overflows.
#guard pair .add true 1 (.int 1 0) (.int 1 1) = some (.word 1, .word 0)
#guard pair .add true 1 (.int 1 1) (.int 1 1) = some (.word 0, .word 1)
#guard pair .add true 1 (.int 1 1) (.int 1 0) = some (.word 1, .word 0)
#guard pair .add false 1 (.int 1 1) (.int 1 1) = some (.word 0, .word 1)
#guard pair .mul true 1 (.int 1 1) (.int 1 1) = some (.word 1, .word 1)
#guard pair .mul true 1 (.int 1 0) (.int 1 1) = some (.word 0, .word 0)
-- Width `1` subtraction underflows unsigned at `0 - 1`.
#guard pair .sub false 1 (.int 1 0) (.int 1 1) = some (.word 1, .word 1)
#guard pair .sub false 1 (.int 1 1) (.int 1 1) = some (.word 0, .word 0)

-- A checked instruction with no result register has no pair to bind,
-- at any width; the untampered form above binds one.
#guard (applyInstr empty none (.checked .add false 1 (.int 1 1) (.int 1 1))).isNone
#guard (applyInstr empty none (.checked .add false 8 (.int 8 1) (.int 8 2))).isNone

-- The pair survives `extractvalue` end to end: field 1 is the overflow
-- flag of the overflowing addition, field 0 its wrapped word, and a
-- poison operand poisons the extracted flag rather than reporting 0.
#guard (match applyInstr empty (some "p") (.checked .add false 8 (.int 8 255) (.int 8 1)) with
  | some st => match applyInstr st (some "flag") (.extractvalue (.reg "p") 1) with
      | some st' => st'.get "flag" == some (.word 1) | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.checked .add false 8 (.int 8 255) (.int 8 1)) with
  | some st => match applyInstr st (some "word") (.extractvalue (.reg "p") 0) with
      | some st' => st'.get "word" == some (.word 0) | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.checked .add false 8 .poison (.int 8 1)) with
  | some st => match applyInstr st (some "flag") (.extractvalue (.reg "p") 1) with
      | some st' => st'.get "flag" == some .poison | none => false
  | none => false)
-- A third field does not exist on a 2-field pair: extraction havocs to
-- the default choice witness (word 0), not the overflow flag.
#guard (match applyInstr empty (some "p") (.checked .add false 8 (.int 8 255) (.int 8 1)) with
  | some st => match applyInstr st (some "extra") (.extractvalue (.reg "p") 2) with
      | some st' => st'.get "extra" == some (.word 0) | none => false
  | none => false)
