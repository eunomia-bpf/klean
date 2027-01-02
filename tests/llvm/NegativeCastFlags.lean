import Solver.Llvm.Semantics

/-! Negative soundness tests for the flag axes of `zext`/`trunc` that the
other cast suites do not pin together: `nneg` is tested against the
*source* sign bit before extension, so a source value whose written
spelling is negative (masked to the source width first) poisons, and the
same source without the flag extends the masked word; `nuw`/`nsw` are
tested against the source word, so a discarded high bit poisons `nuw`
even when the narrow result is a clean word, `nsw` poisons only when the
signed value changes, and the two flags split on a value that is clean
in one reading and poison in the other. A flagless `trunc` and a
flagless `zext` keep the same narrowed or extended word, so each
rejection is attributable to the flag, not to the cast. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `nneg` tests the source sign bit: 128 at `i8` is the sign bit, so the
-- extension poisons, while 127 extends cleanly and the flagless form of
-- 128 keeps the masked word.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 128) true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 127) true) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 128) false) with
  | some st => st.get "v" == some (.word 128) | none => false)
-- The source is masked before the sign test: a written `-1` at `i8`
-- reads as 255, whose sign bit is set, so `nneg` poisons it; the same
-- written value without the flag extends to 255.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 (-1)) true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 (-1)) false) with
  | some st => st.get "v" == some (.word 255) | none => false)
-- The sign test is at the source width, not the destination: `2 ^ 31`
-- at `i32` has the sign bit, so `nneg` to `i64` poisons, while
-- `2 ^ 31 - 1` passes and the flagless form keeps `2 ^ 31`.
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 (2 ^ 31)) true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 (2 ^ 31 - 1)) true) with
  | some st => st.get "v" == some (.word (2 ^ 31 - 1)) | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 (2 ^ 31)) false) with
  | some st => st.get "v" == some (.word (2 ^ 31)) | none => false)
-- `nneg` is checked on the poisoned source as poison, never as word 0.
#guard (match applyInstr empty (some "v") (.zext 8 32 .poison true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 .undef true) with
  | some st => st.get "v" == some (.word 0) | none => false)

-- `nuw` poisons on any discarded bit: 256 narrows to a clean-looking 0
-- but the flag rejects it, while 255 narrows cleanly and the flagless
-- form of 256 keeps the 0.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 256) { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 255) { nuw := true }) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 256) {}) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- `nuw` sees the masked source: a written `-1` at `i32` is `2 ^ 32 - 1`,
-- so it poisons under `nuw` but the flagless form keeps 255.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 (-1)) { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 (-1)) {}) with
  | some st => st.get "v" == some (.word 255) | none => false)
-- `nuw` and `nsw` split on 128: the narrow word keeps its bits but its
-- sign flips from positive to negative, so `nsw` poisons while `nuw`
-- passes.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 128) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 128) { nuw := true }) with
  | some st => st.get "v" == some (.word 128) | none => false)
-- `-128` keeps its signed value through the narrow word, so `nsw`
-- passes where `nuw` poisons on the discarded high bits.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 (-128)) { nsw := true }) with
  | some st => st.get "v" == some (.word 128) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 (-128)) { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
-- `-129` changes signed value (-129 to 127), so `nsw` poisons too.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 (-129)) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
-- Both flags together poison when either one fires: 256 fires `nuw`
-- alone, 128 fires `nsw` alone, and 255 fires `nsw` alone too (its
-- signed value flips from 255 to -1); only a value whose bits and
-- signed value both survive, 127, is clean under both.
#guard (match applyInstr empty (some "v")
    (.trunc 32 8 (.int 32 256) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v")
    (.trunc 32 8 (.int 32 128) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v")
    (.trunc 32 8 (.int 32 255) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v")
    (.trunc 32 8 (.int 32 127) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some (.word 127) | none => false)
-- A flag never rescues a poison or an unbound source.
#guard (match applyInstr empty (some "v") (.trunc 32 8 .poison { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (applyInstr empty (some "v") (.trunc 32 8 (.reg "missing") { nuw := true })).isNone
#guard (applyInstr empty (some "v") (.zext 8 32 (.reg "missing") true)).isNone
-- The `nsw` test is at the source width: 255 at `i8` is `-1`, so
-- narrowing it to `i1` keeps the signed value `-1` and `nsw` passes,
-- while 254 narrows to 0 and poisons.
#guard (match applyInstr empty (some "v") (.trunc 8 1 (.int 8 255) { nsw := true }) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 8 1 (.int 8 254) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
