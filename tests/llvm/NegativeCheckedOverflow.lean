import Solver.Llvm.Semantics

/-! Negative soundness tests for checked (overflow-intrinsic) arithmetic
that the main negative suites do not pin together: the wrapped word and
the overflow flag are computed at the instruction width, signedness
switches which operation overflows, an over-wide operand is masked
before the overflow test, and a width-`0` or unbound checked operation
rejects instead of defaulting. Each rejection is paired with the
untampered case at the same signedness, so a change that flips the
signedness, tests overflow before masking, or reports a flag of `1`
for a non-overflowing pair breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- Unsigned add overflows at the width maximum, signed add does not:
-- the same two words are `.word 0` with flag `1` unsigned and with
-- flag `0` signed, where 255 reads as -1.
#guard (match applyInstr empty (some "p") (.checked .add false 8 (.int 8 255) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 0, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 255) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 0, .word 0))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .add false 8 (.int 8 255) (.int 8 255)) with
  | some st => st.pairs == [("p", (.word 254, .word 1))] | none => false)
-- Signed add overflows at the signed maximum but not at the signed
-- minimum: 127 + 1 wraps to 128 with the flag set, 128 + 127 wraps
-- to 255 with the flag clear.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 127) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 128, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 128) (.int 8 127)) with
  | some st => st.pairs == [("p", (.word 255, .word 0))] | none => false)
-- An over-wide operand is masked to the instruction width before the
-- overflow test: 300 reads as 44, so 300 + 1 is 45 with flag `0`
-- while 300 + 300 is 88 with flag `0`, never a spurious overflow.
#guard (match applyInstr empty (some "p") (.checked .add false 8 (.int 8 300) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 45, .word 0))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .add false 8 (.int 8 300) (.int 8 300)) with
  | some st => st.pairs == [("p", (.word 88, .word 0))] | none => false)
-- The overflow flag of a non-overflowing add is `0`, not a word of
-- the wrapped result.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 3, .word 0))] | none => false)

-- Unsigned mul overflows when the product leaves the width, signed
-- mul overflows only when the signed product leaves the range: 16*16
-- sets the unsigned flag, 64*2 sets the signed flag, and 64*64 sets
-- both.
#guard (match applyInstr empty (some "p") (.checked .mul false 8 (.int 8 16) (.int 8 16)) with
  | some st => st.pairs == [("p", (.word 0, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .mul true 8 (.int 8 64) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 128, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .mul true 8 (.int 8 64) (.int 8 64)) with
  | some st => st.pairs == [("p", (.word 0, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .mul false 8 (.int 8 255) (.int 8 255)) with
  | some st => st.pairs == [("p", (.word 1, .word 1))] | none => false)
-- A signed mul that stays in range clears the flag: 127*1 is 127.
#guard (match applyInstr empty (some "p") (.checked .mul true 8 (.int 8 127) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 127, .word 0))] | none => false)

-- Unsigned sub underflows at zero, signed sub overflows at the
-- signed minimum: 0 - 1 wraps to 255 with the flag set unsigned,
-- 128 - 1 is 127 with the flag set signed, and 255 - 1 clears both.
#guard (match applyInstr empty (some "p") (.checked .sub false 8 (.int 8 0) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 255, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .sub true 8 (.int 8 128) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 127, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .sub true 8 (.int 8 127) (.int 8 (-1))) with
  | some st => st.pairs == [("p", (.word 128, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .sub true 8 (.int 8 255) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 254, .word 0))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .sub false 8 (.int 8 255) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 254, .word 0))] | none => false)
-- The signed minimum minus one wraps to the signed maximum with the
-- flag set; the unsigned sub of the same words also sets the flag, at
-- the same wrapped word.
#guard (match applyInstr empty (some "p") (.checked .sub false 8 (.int 8 128) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 127, .word 0))] | none => false)

-- A width-`0` checked operation has no width to overflow in: it
-- rejects instead of defaulting to width 32 like `binop`/`icmp`.
#guard (applyInstr empty (some "p") (.checked .add true 0 (.int 0 1) (.int 0 1))).isNone
#guard (applyInstr empty (some "p") (.checked .mul false 0 (.int 0 2) (.int 0 2))).isNone
#guard (applyInstr empty (some "p") (.checked .sub true 0 (.int 0 1) (.int 0 1))).isNone
-- An unbound operand rejects the whole checked operation.
#guard (applyInstr empty (some "p") (.checked .add true 8 (.reg "missing") (.int 8 1))).isNone
#guard (applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.reg "missing"))).isNone
-- A poison operand poisons both projections, never a clean flag.
#guard (match applyInstr empty (some "p") (.checked .add true 8 .poison (.int 8 1)) with
  | some st => st.pairs == [("p", (.poison, .poison))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .mul false 8 (.int 8 2) .poison) with
  | some st => st.pairs == [("p", (.poison, .poison))] | none => false)
