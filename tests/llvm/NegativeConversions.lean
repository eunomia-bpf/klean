import Solver.Llvm.Semantics

/-! Negative soundness tests for width-0 conversions and conversions whose
declared direction is not an extension: a width-0 source collapses to word
0 before `sext`/`zext`/`trunc` read it, so no flag can resurrect the
dropped bits, and a `sext` from a wider source masks to the source width
first rather than sign-extending from the destination. Each rejection is
paired with the same instruction at a real width, so a change that reads
the source at a guessed width breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A width-0 source is word 0: `sext` does not sign-extend the constant 1
-- (read at width 0) into the sign bit of the 32-bit result.
#guard (match applyInstr empty (some "v") (.sext 0 32 (.int 0 1)) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.sext 0 32 (.int 0 300)) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- The same `sext` at width 8 sign-extends 255, so the width-0 collapse is
-- the source width, not the instruction.
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 255)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 1)) | none => false)
-- `zext` at width 0 ignores the constant and both flag forms: 300 masks
-- to 0 before the `nneg` test, so no poison is raised.
#guard (match applyInstr empty (some "v") (.zext 0 32 (.int 0 300) false) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.zext 0 32 (.int 0 300) true) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- At width 8 the same constant reads back as 44, and with `nneg` the
-- sign-bit test fires.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 300) false) with
  | some st => st.get "v" == some (.word 44) | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 128) true) with
  | some st => st.get "v" == some .poison | none => false)
-- `trunc` from width 0 masks to 0 first: neither `nuw` nor `nsw` sees
-- the dropped bits of the constant.
#guard (match applyInstr empty (some "v") (.trunc 0 8 (.int 0 300) {}) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 0 8 (.int 0 300) { nuw := true }) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 0 8 (.int 0 255) { nsw := true }) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- At width 32 the same constants keep their flag verdicts.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 300) { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 255) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 127) { nsw := true }) with
  | some st => st.get "v" == some (.word 127) | none => false)
-- A `sext` to a narrower destination masks to the source width first,
-- then sign-extends the masked word: 300 at width 8 reads as 44.
#guard (match applyInstr empty (some "v") (.sext 32 8 (.int 32 300)) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- A poison source stays poison through every conversion, at any width.
#guard (match applyInstr empty (some "v") (.sext 0 32 .poison) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 0 32 .poison true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 0 8 .poison { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
