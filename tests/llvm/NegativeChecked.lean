import Solver.Llvm.Semantics

/-! Negative soundness tests for `Instr.checked` overflow pairs the other
negative suites do not pin: the signed and unsigned overflow boundaries
at the top and bottom of the word, the width-1 signed range, operand
masking to the declared width before the overflow test, `undef`/`null`
operands reading as word 0 (unlike poison, which poisons both fields),
and a checked instruction with no result register. Each rejection or
surprise is paired with the untampered pair at the same width, so a
change that flips a signedness, a boundary or an operand reading breaks
this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

private def pair (op : OverflowOp) (signed : Bool) (w : Nat) (a b : Val) :
    Option (Scalar × Scalar) :=
  (applyInstr empty (some "p") (.checked op signed w a b)).bind
    fun st => st.pairs[0]?.map Prod.snd

-- Unsigned addition overflows exactly at the top: 255 + 0 keeps its
-- word with flag 0, 255 + 1 wraps to 0 with flag 1.
#guard pair .add false 8 (.int 8 255) (.int 8 0) = some (.word 255, .word 0)
#guard pair .add false 8 (.int 8 255) (.int 8 1) = some (.word 0, .word 1)
-- Signed addition overflows at the signed top and at the signed bottom:
-- 127 + 1 wraps to 128 with flag 1, and -128 + -1 wraps to 127 with flag 1,
-- while 127 + 0 and -128 + 0 stay clean.
#guard pair .add true 8 (.int 8 127) (.int 8 0) = some (.word 127, .word 0)
#guard pair .add true 8 (.int 8 127) (.int 8 1) = some (.word 128, .word 1)
#guard pair .add true 8 (.int 8 128) (.int 8 255) = some (.word 127, .word 1)
#guard pair .add true 8 (.int 8 128) (.int 8 0) = some (.word 128, .word 0)

-- Unsigned subtraction underflows exactly below zero: 1 - 1 is clean,
-- 0 - 1 wraps to 255 with flag 1.
#guard pair .sub false 8 (.int 8 1) (.int 8 1) = some (.word 0, .word 0)
#guard pair .sub false 8 (.int 8 0) (.int 8 1) = some (.word 255, .word 1)
-- Signed subtraction overflows past the signed bottom: -128 - 1 wraps
-- to 127 with flag 1, while 5 - 3 stays clean.
#guard pair .sub true 8 (.int 8 128) (.int 8 1) = some (.word 127, .word 1)
#guard pair .sub true 8 (.int 8 5) (.int 8 3) = some (.word 2, .word 0)

-- Multiplication overflows at the unsigned top and at the signed top:
-- 15 * 17 = 255 is clean, 16 * 16 wraps to 0 with flag 1; signed
-- 16 * 7 = 112 is clean, 16 * 8 = 128 exceeds the signed range.
#guard pair .mul false 8 (.int 8 15) (.int 8 17) = some (.word 255, .word 0)
#guard pair .mul false 8 (.int 8 16) (.int 8 16) = some (.word 0, .word 1)
#guard pair .mul true 8 (.int 8 16) (.int 8 7) = some (.word 112, .word 0)
#guard pair .mul true 8 (.int 8 16) (.int 8 8) = some (.word 128, .word 1)

-- Width 1 has the signed range [-1, 0]: 1 + 1 wraps to 0 with flag 1
-- signed, and 1 + 1 also wraps with flag 1 unsigned, while 0 + 1 is
-- clean in both readings.
#guard pair .add true 1 (.int 1 1) (.int 1 1) = some (.word 0, .word 1)
#guard pair .add false 1 (.int 1 1) (.int 1 1) = some (.word 0, .word 1)
#guard pair .add true 1 (.int 1 0) (.int 1 1) = some (.word 1, .word 0)

-- Operands are masked to the declared width before the overflow test:
-- a written 300 reads as 44 at width 8, so 44 + 1 is clean; the same
-- written value at width 8 would overflow only after masking.
#guard pair .add true 8 (.int 32 300) (.int 8 1) = some (.word 45, .word 0)
#guard pair .add false 8 (.int 32 300) (.int 8 211) = some (.word 255, .word 0)
#guard pair .add false 8 (.int 32 300) (.int 8 212) = some (.word 0, .word 1)

-- Poison in either operand poisons both fields, never just the flag.
#guard pair .add true 8 (.int 8 1) .poison = some (.poison, .poison)
#guard pair .mul false 8 .poison (.int 8 2) = some (.poison, .poison)
-- `undef` and `null` read as word 0, so the pair is computed on the
-- zero witness, unlike the poison cases above.
#guard pair .add true 8 (.int 8 1) .undef = some (.word 1, .word 0)
#guard pair .sub false 8 .null (.int 8 1) = some (.word 255, .word 1)

-- A checked instruction with no result register has no pair to bind.
#guard (applyInstr empty none (.checked .add true 8 (.int 8 1) (.int 8 2))).isNone
