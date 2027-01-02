import Solver.Llvm.Semantics

/-! Negative soundness tests for the width-1 and out-of-range-operand axes
the other negative suites do not pin: an `i1` cast reads only the low
bit of its source, so a sign-bit `sext`/`zext nneg` verdict and a
`trunc` flag verdict at `i1` turn on the one bit that survives; a
widening `trunc` into `i1` keeps that same bit. An `.arg` past the
supplied argument list rejects instead of reading a default, and a
`.glob` operand is a tagged address, never a flat word or zero, while a
`.unit` operand is word 0 only in a word position, never a poison or
an unbound register. Each rejection is paired with the untampered
width, index or operand, so a change that reads a guessed bit or a
defaulted operand breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A width-1 source keeps only its low bit: `sext` sign-extends the
-- masked 1, and a constant 3 reads as 1 before the extension.
#guard (match applyInstr empty (some "v") (.sext 1 32 (.int 1 1)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 1)) | none => false)
#guard (match applyInstr empty (some "v") (.sext 1 32 (.int 1 3)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 1)) | none => false)
-- A width-1 zero is a plain zero, not a sign bit: the extension is 0.
#guard (match applyInstr empty (some "v") (.sext 1 32 (.int 1 0)) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- The same constant at width 32 is an ordinary positive word.
#guard (match applyInstr empty (some "v") (.sext 32 32 (.int 32 3)) with
  | some st => st.get "v" == some (.word 3) | none => false)
-- `zext` from `i1` keeps the low bit and drops the rest of the word.
#guard (match applyInstr empty (some "v") (.zext 1 32 (.int 1 3) false) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.zext 1 32 (.int 1 2) false) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- `nneg` on an `i1` source tests that one bit: 1 poisons, 0 passes.
#guard (match applyInstr empty (some "v") (.zext 1 32 (.int 1 1) true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 1 32 (.int 1 0) true) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- A narrowing `zext` into `i1` masks to the destination: 3 reads as 1.
#guard (match applyInstr empty (some "v") (.zext 32 1 (.int 32 3) false) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 1 (.int 32 2) false) with
  | some st => st.get "v" == some (.word 0) | none => false)

-- `trunc` into `i1` drops everything above the low bit, so `nuw` fires
-- on any discarded one and `nsw` fires only when the low bit disagrees
-- with the source sign.
#guard (match applyInstr empty (some "v") (.trunc 32 1 (.int 32 3) { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 1 (.int 32 1) { nuw := true }) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 1 (.int 32 2) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 1 (.int 32 (-1)) { nsw := true }) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- The flag-free form of the same truncations binds the low bit.
#guard (match applyInstr empty (some "v") (.trunc 32 1 (.int 32 3) {}) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 1 (.int 32 2) {}) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- A widening `trunc` out of `i1` keeps the single bit: 3 reads as 1
-- at width 32, and `nuw` never fires on a widening.
#guard (match applyInstr empty (some "v") (.trunc 1 32 (.int 1 3) {}) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 1 32 (.int 1 3) { nuw := true }) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- A poison source stays poison through an `i1` cast, at any width.
#guard (match applyInstr empty (some "v") (.sext 1 32 .poison) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 1 .poison { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)

-- An `.arg` past the supplied list rejects the instruction outright:
-- the second argument of a one-argument call is not word 0.
#guard (applyInstr { empty with args := [7] } (some "v")
  (.binop .add {} 32 (.arg 1) (.int 32 1))).isNone
#guard (applyInstr { empty with args := [] } (some "v")
  (.binop .add {} 32 (.arg 0) (.int 32 1))).isNone
-- The argument that was supplied reads back, so the rejections above
-- are the index, not the instruction shape.
#guard (match applyInstr { empty with args := [7] } (some "v")
    (.binop .add {} 32 (.arg 0) (.int 32 1)) with
  | some st => st.get "v" == some (.word 8) | none => false)
#guard (match applyInstr { empty with args := [7, 9] } (some "v")
    (.binop .add {} 32 (.arg 1) (.int 32 1)) with
  | some st => st.get "v" == some (.word 10) | none => false)
-- A missing `.arg` as a branch condition has no successor either.
#guard (finish { empty with args := [] } .void (.cbr (.arg 0) "a" "b")).isNone
#guard (match finish { empty with args := [0] } .void (.cbr (.arg 0) "a" "b") with
  | some (.jump "b") => true | _ => false)
-- A function called with fewer arguments than its body reads rejects
-- end to end, while the full argument list returns the sum.
private def takesTwo : Fn :=
  { name := "takesTwo", params := [("a", .i 32), ("b", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [⟨some "s", .binop .add {} 32 (.arg 0) (.arg 1)⟩],
        .ret (some (.reg "s"))⟩] }
example : runEntry takesTwo 2 [7] = none := by decide
example : runEntry takesTwo 2 [7, 9] = some 16 := by decide

-- A `.glob` operand is a tagged address, not a flat word: `ptrtoint`
-- rejects it exactly as it rejects an allocation.
#guard (applyInstr empty (some "v") (.ptrtoint 64 (.glob "g"))).isNone
-- In a word position the tagged address is masked to the operation
-- width, not read as word 0 or as its low offset.
#guard (match applyInstr empty (some "v") (.binop .add {} 32 (.glob "g") (.int 32 0)) with
  | some st => st.get "v" == some (.word (maskU 32 (symbolicGlobal "g"))) | none => false)
-- The same `ptrtoint` of a flat word has an address.
#guard (match applyInstr empty (some "v") (.ptrtoint 64 (.int 64 5)) with
  | some st => st.get "v" == some (.word 5) | none => false)
-- A `.glob` names no allocated block: a load or store through it
-- rejects, never a flat-address access at its low offset.
#guard (applyInstr empty (some "v") (.load (.i 32) (.glob "g") 4)).isNone
#guard (applyInstr empty none (.store (.i 32) (.glob "g") (.int 32 42) 4)).isNone

-- A `.unit` operand is word 0 in a word position: it adds as 0 and
-- branches as false, unlike a poison or an unbound register.
#guard (match applyInstr empty (some "v") (.binop .add {} 32 .unit (.int 32 1)) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match finish empty .void (.cbr .unit "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (applyInstr empty (some "v") (.binop .add {} 32 .poison (.int 32 1))).isSome
#guard (applyInstr empty (some "v") (.binop .add {} 32 (.reg "missing") (.int 32 1))).isNone
-- A `.unit` return is word 0, like `undef`, not a rejection.
example : runEntry { name := "u", params := [], ret := .i 32, blocks :=
  [⟨"entry", [], .ret (some .unit)⟩] } 1 [] = some 0 := by decide
