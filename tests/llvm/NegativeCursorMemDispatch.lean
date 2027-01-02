import Solver.Llvm.Semantics

/-! Negative soundness tests for three checker axes the other negative
suites do not pin together: the replay cursor, memory-intrinsic dispatch,
and terminator masking.

The cursor indexes the choice witnesses. A second `freeze` (or a `freeze`
after a havoc) must consume the *next* witness, and even a concrete
`freeze` advances the cursor; reusing the first witness would make two
poison reads agree by construction. The dispatch of `llvm.mem*` calls is
exact: `MemIntrinsic.parse` accepts only the default-address-space
`i32`/`i64` overloads (including the `.inline` forms), while the broader
`isMemName` prefix traps every `llvm.mem*` name out of the void-call
fallthrough — so a `p1`, `i16` or suffixed name rejects instead of being
guessed as a byte intrinsic or stepped over. Terminators mask before
they dispatch: a `switch` case value is masked at 64 bits and a `cbr`
condition at width 1, so an over-wide or negative case can still match
(and a register holding `2` branches as `0`), while a checked operation
at width `0` is rejected outright — the width-`0` fallback to 32 bits
applies only to `binop`/`icmp`. Each rejection is paired with the
untampered case just inside the boundary. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The first `freeze` consumes choice 0 and advances the cursor.
#guard (match applyInstr { empty with choices := fun n => 2 * n + 1 } (some "v")
    (.freeze (.i 32) .poison) with
  | some st => st.get "v" == some (.word 1) && st.cursor = 1 | none => false)
-- A second `freeze` reads choice 1, not choice 0 again: the two poison
-- reads must disagree under a choice function that varies with `n`.
#guard (match applyInstr { empty with choices := fun n => 2 * n + 1 } (some "v")
    (.freeze (.i 32) .poison) with
  | some st => match applyInstr st (some "w") (.freeze (.i 32) .poison) with
      | some st' => st'.get "v" == some (.word 1) && st'.get "w" == some (.word 3) &&
          st'.cursor = 2 | none => false
  | none => false)
-- A concrete `freeze` binds the word but still consumes a choice slot:
-- the next poison `freeze` therefore reads choice 1.
#guard (match applyInstr { empty with choices := fun n => 2 * n + 1 } (some "v")
    (.freeze (.i 32) (.int 32 7)) with
  | some st => st.get "v" == some (.word 7) && st.cursor = 1 | none => false)
#guard (match applyInstr { empty with choices := fun n => 2 * n + 1 } (some "v")
    (.freeze (.i 32) (.int 32 7)) with
  | some st => match applyInstr st (some "w") (.freeze (.i 32) .poison) with
      | some st' => st'.get "w" == some (.word 3) && st'.cursor = 2 | none => false
  | none => false)
-- A havoc (an out-of-range `extractvalue`) consumes a choice slot too,
-- so a following `freeze` reads the next witness.
#guard (match applyInstr { empty with choices := fun n => 2 * n + 1 } (some "v")
    (.extractvalue (.reg "missing") 0) with
  | some st => match applyInstr st (some "w") (.freeze (.i 32) .poison) with
      | some st' => st'.get "v" == some .poison && st'.get "w" == some (.word 3) &&
          st'.cursor = 2 | none => false
  | none => false)
-- An unbound `freeze` operand rejects before any choice is consumed.
#guard (applyInstr { empty with choices := fun _ => 1 } (some "v")
  (.freeze (.i 32) (.reg "missing"))).isNone

-- `MemIntrinsic.parse` accepts exactly the byte-modeled overloads, the
-- `.inline` spellings included, and rejects every neighbouring name.
example : MemIntrinsic.parse "llvm.memset.p0.i32" = some (MemIntrinsic.set, 32) := by decide
example : MemIntrinsic.parse "llvm.memset.inline.p0.i32" = some (MemIntrinsic.set, 32) := by decide
example : MemIntrinsic.parse "llvm.memcpy.p0.p0.i64" = some (MemIntrinsic.copy, 64) := by decide
example : MemIntrinsic.parse "llvm.memcpy.inline.p0.p0.i64" = some (MemIntrinsic.copyInline, 64) := by decide
example : MemIntrinsic.parse "llvm.memmove.p0.p0.i32" = some (MemIntrinsic.move, 32) := by decide
example : MemIntrinsic.parse "llvm.memset.p1.i32" = none := by decide
example : MemIntrinsic.parse "llvm.memcpy.p0.p1.i32" = none := by decide
example : MemIntrinsic.parse "llvm.memset.p0.i16" = none := by decide
example : MemIntrinsic.parse "llvm.memcpy.p0.p0.i8" = none := by decide
example : MemIntrinsic.parse "llvm.memset.p0.i32.extra" = none := by decide
example : MemIntrinsic.parse "llvm.memsetx.p0.i32" = none := by decide
example : MemIntrinsic.parse "llvm.memmove.inline.p0.p0.i32" = none := by decide
-- The `llvm.mem` prefix alone traps the call: every `llvm.mem*` name is
-- a memory intrinsic for dispatch purposes, parsed or not.
example : isMemName "llvm.memset.p0.i32" = true := by decide
example : isMemName "llvm.memset.p1.i32" = true := by decide
example : isMemName "llvm.memsetx.p0.i32" = true := by decide
example : isMemName "llvm.mem" = true := by decide
example : isMemName "memset" = false := by decide
example : memCall ⟨.fn "llvm.memset.p0.i32", [], none, false⟩ = some "llvm.memset.p0.i32" := by decide
example : memCall ⟨.fn "llvm.memset.p1.i32", [], none, false⟩ = some "llvm.memset.p1.i32" := by decide
example : memCall ⟨.fn "llvm.memsetx.p0.i32", [], none, false⟩ = some "llvm.memsetx.p0.i32" := by decide
example : memCall ⟨.indirect (.reg "fp"), [], none, false⟩ = none := by decide
-- A trapped-but-unparsed name rejects with a return value too: the
-- memory-intrinsic guard runs before any oracle fallthrough.
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.memset.p1.i32",
  [(.int 64 0), (.int 8 65), (.int 32 1), (.int 1 0)], some (.i 32), false⟩)).isNone
#guard (applyInstr empty none (.call ⟨.fn "llvm.memsetx.p0.i32",
  [(.int 64 0), (.int 8 65), (.int 32 1), (.int 1 0)], none, false⟩)).isNone
#guard (applyInstr empty none (.call ⟨.fn "llvm.memmove.p0.p0.i32",
  [(.int 64 0), (.int 64 0), (.int 32 0), (.int 1 0)], some (.i 32), false⟩)).isNone

-- A `switch` case value is masked at 64 bits before matching: `-1`
-- matches the word `2 ^ 64 - 1`, and an over-wide case value matches
-- its low word, while a selector just past the masked value falls to
-- the default.
#guard (match finish empty (.i 32) (.switch (.int 64 (2 ^ 64 - 1)) "d" [⟨-1, "neg"⟩]) with
  | some (.jump "neg") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 0) "d" [⟨2 ^ 64, "big"⟩]) with
  | some (.jump "big") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 1) "d" [⟨2 ^ 64 + 1, "big"⟩]) with
  | some (.jump "big") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 2) "d" [⟨2 ^ 64 + 1, "big"⟩]) with
  | some (.jump "d") => true | _ => false)
-- A `cbr` condition is read at width 1: a register holding `2` reads
-- as `0` (else) and a register holding `3` as `1` (taken).
#guard (match finish { empty with regs := [("c", .word 2)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 3)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "a") => true | _ => false)

-- Width `0` is not a fallback for `checked`: the instruction rejects
-- at any operand, while a `binop` at width `0` is read at 32 bits, so
-- `2 ^ 31 - 1 + 1` computes and only `2 ^ 32 - 1 + 1` poisons under
-- `nuw`; an `icmp` at width `0` likewise compares at 32 bits.
#guard (applyInstr empty (some "p") (.checked .add false 0 (.int 0 1) (.int 0 1))).isNone
#guard (match applyInstr empty (some "r") (.binop .add { nuw := true } 0
    (.int 32 2147483647) (.int 32 1)) with
  | some st => st.get "r" == some (.word 2147483648) | none => false)
#guard (match applyInstr empty (some "r") (.binop .add { nuw := true } 0
    (.int 32 4294967295) (.int 32 1)) with
  | some st => st.get "r" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 0 (.int 32 (2 ^ 31)) (.int 32 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- A `phi` naming a predecessor other than the current one rejects;
-- the same `phi` from its named predecessor binds the incoming value.
#guard (applyInstr { empty with pred := "other" } (some "i")
  (.phi (.i 32) [(.int 32 0, "entry")])).isNone
#guard (match applyInstr { empty with pred := "entry" } (some "i")
    (.phi (.i 32) [(.int 32 0, "entry")]) with
  | some st => st.get "i" == some (.word 0) | none => false)
