import Solver.Llvm.Semantics

/-! Negative soundness tests for `icmp` literal masking and operand
kinds the other negative suites do not pin: an out-of-range integer
literal is masked to the comparison width before the predicate runs
(so an `i1` literal `2` reads as word `0`, not as a nonzero bit, and
an `i8` literal `-1` reads as `255`, making `ult` and `slt` split),
a poison operand defers to poison while an `undef` operand reads as
the zero witness, and an unbound register rejects instead of taking
either. Each rejection is paired with the untampered literal or
operand at the same width, so a width-ignoring reading breaks one
side of every pair. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- An `i1` literal `2` masks to word `0`: `eq 2, 0` fires and
-- `eq 2, 2` fires only through the mask (both sides mask to `0`).
#guard (match applyInstr empty (some "c") (.icmp .eq 1 (.int 1 2) (.int 1 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 1 (.int 1 2) (.int 1 2)) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- A literal `3` masks to word `1` at width 1, so `ne 3, 0` fires
-- and `ne 3, 1` does not; reading the written values would invert
-- both.
#guard (match applyInstr empty (some "c") (.icmp .ne 1 (.int 1 3) (.int 1 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ne 1 (.int 1 3) (.int 1 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- The untampered `i1` pair behaves as written: `true` is `1`.
#guard (match applyInstr empty (some "c") (.icmp .eq 1 (.int 1 1) (.int 1 1)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 1 (.int 1 1) (.int 1 0)) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- An `i8` literal `-1` masks to word `255`: unsigned it is above
-- `1`, signed it is `-1` and below `1`, so the two predicates split
-- exactly as they do for the written word `255`.
#guard (match applyInstr empty (some "c") (.icmp .ult 8 (.int 8 (-1)) (.int 8 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .slt 8 (.int 8 (-1)) (.int 8 1)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 8 (.int 8 255) (.int 8 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .slt 8 (.int 8 255) (.int 8 1)) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- A literal above the width masks down: `256` reads as word `0` at
-- width 8, so it equals `0` and is not less than `1` unsigned.
#guard (match applyInstr empty (some "c") (.icmp .eq 8 (.int 8 256) (.int 8 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 8 (.int 8 256) (.int 8 1)) with
  | some st => st.get "c" == some (.word 1) | none => false)

-- A poison operand defers to poison on either side, never to the
-- zero witness an `undef` would take: `eq poison, 0` is poison,
-- while `eq undef, 0` fires.
#guard (match applyInstr empty (some "c") (.icmp .eq 32 .poison (.int 32 0)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 32 (.int 32 0) .poison) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 32 .undef (.int 32 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 32 .undef (.int 32 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- An unbound register rejects instead of deferring or taking zero:
-- neither side may be absorbed by the other operand.
#guard (applyInstr empty (some "c") (.icmp .eq 32 (.reg "missing") (.int 32 0))).isNone
#guard (applyInstr empty (some "c") (.icmp .eq 32 (.int 32 0) (.reg "missing"))).isNone
