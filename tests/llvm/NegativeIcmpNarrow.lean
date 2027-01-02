import Solver.Llvm.Semantics

/-! Negative soundness tests for `icmp` at widths 1 and 2, the width-`0`
fallback for predicates the other suites do not pair there, and a
width-`1` loop guard run end to end: at these widths every operand is
masked before the predicate is read, so a written constant one past
the width, a register bound above the width, or a signed reading of
the top bit flips the verdict — and an `icmpSameSign` whose operands
disagree on the *masked* sign bit poisons. Each rejection is paired
with the untampered reading at the same width, so a change that reads
the raw operand, guesses the width, or drops the sign test breaks this
file. These are concrete fixed-input replays of the checkers, not
unbounded proofs. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

/-- Two registers bound to the given words, read unmasked. -/
private def twoRegs (x y : Nat) : Rt :=
  { empty with regs := [("a", .word x), ("b", .word y)] }

-- `compareInt` masks at the declared width before the predicate: at
-- width 1 the written 3 reads as 1, at width 2 the written 4 reads as
-- 0, and the signed reading of the top bit splits from the unsigned
-- one on the same masked pair.
example : compareInt .ult 1 3 1 = false := by decide
example : compareInt .slt 1 1 0 = true := by decide
example : compareInt .ult 2 3 1 = false := by decide
example : compareInt .slt 2 3 1 = true := by decide
example : compareInt .sgt 2 3 1 = false := by decide
example : compareInt .eq 2 4 0 = true := by decide
example : compareInt .ne 2 4 0 = false := by decide
-- Directly, `compareInt` at width 0 masks both operands to 0 (unlike
-- `applyInstr`, which falls back to 32 bits), so nothing is ordered.
example : compareInt .ult 0 1 2 = false := by decide
example : compareInt .eq 0 5 7 = true := by decide

-- The same masking through `applyInstr`: a written constant above the
-- width reads at its low bits, in either signedness, and a written
-- operand width different from the instruction width is ignored.
#guard (match applyInstr empty (some "c") (.icmp .ult 1 (.int 1 3) (.int 1 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .slt 1 (.int 1 1) (.int 1 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ne 1 (.int 1 2) (.int 1 0)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ne 1 (.int 1 1) (.int 1 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 1 (.int 32 3) (.int 1 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- At width 2 the signed and unsigned orders split on the top bit, and
-- `sle`/`ule` split on the same pair in the other direction.
#guard (match applyInstr empty (some "c") (.icmp .sle 2 (.int 2 3) (.int 2 1)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ule 2 (.int 2 3) (.int 2 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 2 (.int 2 2) (.int 2 3)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 2 (.int 2 4) (.int 2 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- Registers are masked at the instruction width too: a stored 3 reads
-- as 1 at width 1, so it is not below 1, while a stored 2 reads as 0.
#guard (match applyInstr (twoRegs 3 1) (some "c") (.icmp .ult 1 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (twoRegs 2 1) (some "c") (.icmp .ult 1 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (twoRegs 3 1) (some "c") (.icmp .slt 2 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (twoRegs 3 1) (some "c") (.icmp .ult 2 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- `icmpSameSign` tests the masked sign bit: at width 2, 3 (`11`) and
-- 1 (`01`) differ on the sign bit, so the comparison poisons; the
-- equal-sign pair 3 and 2 both have the sign bit set and compare.
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 2 (.int 2 3) (.int 2 1)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 2 (.int 2 3) (.int 2 2)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 2 (.int 2 2) (.int 2 1)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 2 (.int 2 1) (.int 2 0)) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- At width 1 the only sign bit is the value itself: 1 against 0
-- disagrees on the sign and poisons, while equal operands agree.
#guard (match applyInstr empty (some "c") (.icmpSameSign .slt 1 (.int 1 1) (.int 1 0)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 1 (.int 1 1) (.int 1 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 1 (.int 1 0) (.int 1 0)) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- A register above the width masks before the sign test: 256 reads as
-- 0 at width 8, so it agrees in sign with 1; the unmasked reading
-- would call it negative and poison.
#guard (match applyInstr (twoRegs 256 1) (some "c") (.icmpSameSign .eq 8 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (twoRegs 255 0) (some "c") (.icmpSameSign .eq 8 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some .poison | none => false)

-- Width `0` falls back to 32 bits through `applyInstr`: `sgt` of 1
-- against 2 is false at 32 bits, where a width-1 reading (2 masking
-- to 0) would answer true. Registers above 32 bits mask to 32 first.
#guard (match applyInstr empty (some "c") (.icmp .sgt 0 (.int 0 1) (.int 0 2)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (twoRegs (2 ^ 32 + 1) 1) (some "c") (.icmp .ult 0 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (twoRegs (2 ^ 32 - 1) 0) (some "c") (.icmp .slt 0 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (twoRegs (2 ^ 32 - 1) 0) (some "c") (.icmp .ult 0 (.reg "a") (.reg "b")) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- Poison defers and an unbound operand rejects at these widths too,
-- in either position, for both `icmp` and `icmpSameSign`.
#guard (match applyInstr empty (some "c") (.icmp .ult 1 .poison (.int 1 1)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 2 (.int 2 1) .poison) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 1 (.int 1 1) .poison) with
  | some st => st.get "c" == some .poison | none => false)
#guard (applyInstr empty (some "c") (.icmp .ult 1 (.reg "missing") (.int 1 1))).isNone
#guard (applyInstr empty (some "c") (.icmp .ult 2 (.int 2 1) (.reg "missing"))).isNone
#guard (applyInstr empty (some "c") (.icmpSameSign .ult 1 (.reg "missing") (.int 1 1))).isNone

/-- A width-`1` guard: the argument is read at width 1, so 0 and 2
take the taken edge and 1 and 3 take the fallthrough. -/
private def narrow1 : Fn :=
  { name := "narrow1", params := [("x", .i 1)], ret := .i 8, blocks := [
      ⟨"entry", [⟨some "c", .icmp .ult 1 (.arg 0) (.int 1 1)⟩], .cbr (.reg "c") "yes" "no"⟩,
      ⟨"yes", [], .ret (some (.int 8 7))⟩,
      ⟨"no", [], .ret (some (.int 8 9))⟩] }

example : runEntry narrow1 3 [0] = some 7 := by decide
example : runEntry narrow1 3 [1] = some 9 := by decide
example : runEntry narrow1 3 [2] = some 7 := by decide
example : runEntry narrow1 3 [3] = some 9 := by decide
-- An argument far above the width still masks to its low bit.
example : runEntry narrow1 3 [2 ^ 64] = some 7 := by decide
example : runEntry narrow1 3 [2 ^ 64 + 1] = some 9 := by decide
-- With no argument supplied the guard has no operand and the run
-- rejects, instead of reading a default word.
example : runEntry narrow1 3 [] = none := by decide
