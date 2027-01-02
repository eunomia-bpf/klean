import Solver.Llvm.Semantics

/-! Negative soundness tests for the `sext` sign-bit boundary the other
negative suites do not pin: the sign test is at the source width, so
the source sign bit itself (128 at `i8`, `2 ^ 31` at `i32`) extends to
the destination's all-but-one form, one below it extends as a plain
word, and narrowing to `i1` keeps only the sign bit's parity. A
poison source stays poison and an unbound source rejects, so no
boundary value can be accepted by guessing the source width or the
sign. Each boundary is paired with the adjacent value at the same
widths. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The source sign bit is negative: 128 at `i8` extends to
-- `2 ^ 32 - 128`, not to the all-ones word of 255.
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 128)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 128)) | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 127)) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 255)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 1)) | none => false)
-- The same boundary at `i32` widening to `i64`.
#guard (match applyInstr empty (some "v") (.sext 32 64 (.int 32 (2 ^ 31))) with
  | some st => st.get "v" == some (.word (2 ^ 64 - 2 ^ 31)) | none => false)
#guard (match applyInstr empty (some "v") (.sext 32 64 (.int 32 (2 ^ 31 - 1))) with
  | some st => st.get "v" == some (.word (2 ^ 31 - 1)) | none => false)
-- Narrowing to `i1` masks the signed value: -1 keeps bit 1, -128
-- keeps bit 0, so the sign bit alone does not decide the result.
#guard (match applyInstr empty (some "v") (.sext 8 1 (.int 8 255)) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 1 (.int 8 128)) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 1 (.int 8 127)) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- A zero source is a plain zero at any destination, never a sign bit.
#guard (match applyInstr empty (some "v") (.sext 8 64 (.int 8 0)) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- `undef` reads as word 0 before the sign test, so it extends to 0;
-- poison stays poison at the boundary widths.
#guard (match applyInstr empty (some "v") (.sext 8 32 .undef) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 32 .poison) with
  | some st => st.get "v" == some .poison | none => false)
-- An unbound source rejects outright; the sign bit is never guessed.
#guard (applyInstr empty (some "v") (.sext 8 32 (.reg "missing"))).isNone
