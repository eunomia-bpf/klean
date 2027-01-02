import Solver.Llvm.Address

/-! Negative soundness tests for `getelementptr` admission that the
positive suites do not pin: the displacement a tampered index computes
is not admission. An index read at the wrong width, a constant index
past the block, a stride from the wrong element type, a field or
second-level index past the aggregate, and a null base moved off its
offset must all be rejected by `gepOf`, while the untampered index is
accepted. The pure displacement (`path`) still reports the offset for
the out-of-range index, so a checker that substitutes `path` for
admission breaks this file. -/

open Klean.Llvm Klean.Llvm.Address

private def memory (n : Nat) : Mem := (Mem.empty.alloc (4 * n)).1

private def array : Word := ptrOf 1 0

private def state (n k : Nat) : Rt := { mem := memory n, regs := [("k", .word k)] }

private def one (w : Nat) : List GepStep := [⟨.i w, .reg "k"⟩]

-- The displacement is computed for the one-past-the-end index, but
-- admission rejects it: `path` alone is not a sound checker.
example : path (.i 32) (state 3 3) 0 (.i 32) (one 64) = some 12 := by decide
example : gepOf (memory 3) (.i 32) array (state 3 3) (one 64) = none := by decide
example : gepOf (memory 3) (.i 32) array (state 3 2) (one 64) = some (ptrOf 1 8) :=
  by decide

-- Index width is signedness: from base offset 8, an `i8` index of 255
-- reads as -1 and steps back to byte 4, while the same word at `i64`
-- steps forward 1020 bytes and leaves the block.
example : gepOf (memory 4) (.i 32) (ptrOf 1 8) (state 4 255) (one 8) =
    some (ptrOf 1 4) := by decide
example : gepOf (memory 4) (.i 32) (ptrOf 1 8) (state 4 255) (one 64) = none := by decide
-- The top bit of an `i32` index is a sign, not a large positive step.
example : gepOf (memory 3) (.i 32) array (state 3 (2 ^ 31)) (one 32) = none := by decide
example : gepOf (memory 3) (.i 32) array (state 3 2) (one 32) = some (ptrOf 1 8) := by decide

-- A constant index keeps its signed value and is not masked to the
-- declared width: 6 steps past a three-element block, -1 steps
-- before it, and neither is admitted.
example : gepOf (memory 3) (.i 32) array (state 3 0) [⟨.i 32, .int 32 6⟩] = none := by decide
example : gepOf (memory 3) (.i 32) array (state 3 0) [⟨.i 64, .int 64 (-1)⟩] = none := by decide
example : gepOf (memory 3) (.i 32) array (state 3 0) [⟨.i 32, .int 32 2⟩] =
    some (ptrOf 1 8) := by decide

-- An unbound, poison, or `undef` index has no displacement at all.
example : gepOf (memory 3) (.i 32) array (state 3 0) [⟨.i 64, .reg "missing"⟩] = none := by decide
example : gepOf (memory 3) (.i 32) array (state 3 0) [⟨.i 64, .poison⟩] = none := by decide
example : gepOf (memory 3) (.i 32) array (state 3 0) [⟨.i 64, .undef⟩] = none := by decide

-- The stride comes from the element type: index 2 is byte 2 for `i8`
-- elements but byte 8 for `i32` elements, past the four-byte block.
example : gepOf (memory 1) (.i 8) array (state 1 2) (one 64) = some (ptrOf 1 2) := by decide
example : gepOf (memory 1) (.i 32) array (state 1 2) (one 64) = none := by decide
-- `i24` elements stride four bytes, so index 2 needs eight bytes.
example : gepOf (memory 1) (.i 24) array (state 1 2) (one 64) = none := by decide
example : gepOf (memory 3) (.i 24) array (state 3 2) (one 64) = some (ptrOf 1 8) := by decide

-- A second index descends into the array element type: 1 * 12 + 2 * 4
-- is byte 20 of a 24-byte block, but a second index of 3 lands exactly
-- on the end and is rejected, as is a second index into a scalar.
example : gepOf (memory 6) (.arr 3 (.i 32)) array (state 6 0)
    [⟨.i 64, .int 64 1⟩, ⟨.i 64, .int 64 2⟩] = some (ptrOf 1 20) := by decide
example : gepOf (memory 6) (.arr 3 (.i 32)) array (state 6 0)
    [⟨.i 64, .int 64 1⟩, ⟨.i 64, .int 64 3⟩] = none := by decide
example : gepOf (memory 3) (.i 32) array (state 3 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 1⟩] = none := by decide

-- A field index past the aggregate or below zero is rejected; field 2
-- sits at byte 16 after the `i8` and `i64` fields.
example : gepOf (memory 5) (.agg [.i 8, .i 64, .i 32]) array (state 5 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 2⟩] = some (ptrOf 1 16) := by decide
example : gepOf (memory 5) (.agg [.i 8, .i 64, .i 32]) array (state 5 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 3⟩] = none := by decide
example : gepOf (memory 5) (.agg [.i 8, .i 64, .i 32]) array (state 5 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 (-1)⟩] = none := by decide

-- A null base only ever denotes offset zero: moving it by one element
-- is rejected, while the unmoved null base is admitted.
example : gepOf (memory 3) (.i 32) (ptrOf 0 0) (state 3 1) (one 64) = none := by decide
example : gepOf (memory 3) (.i 32) (ptrOf 0 0) (state 3 0) [] = some (ptrOf 0 0) := by decide
-- Blocks unknown to the memory are admitted without a bound, at any
-- offset: pinning this so a future bound change is a deliberate edit.
example : gepOf (memory 3) (.i 32) (ptrOf 99 8) (state 3 0) [] = some (ptrOf 99 8) := by decide
example : gepOf (memory 3) (.i 32) (ptrOf 99 8) (state 3 1) (one 64) = some (ptrOf 99 12) := by decide

-- End to end: a tampered index register rejects the whole instruction,
-- while the untampered register lands on the second element.
private def based (n k : Nat) : Rt := (state n k).set "b" (.word array)

example : (applyInstr (based 3 2) (some "v") (.gep (.i 32) (.reg "b") (one 64))).bind
    (fun r => evalVal r 64 (.reg "v")) = some (ptrOf 1 8) := by decide
example : (applyInstr (based 3 3) (some "v") (.gep (.i 32) (.reg "b") (one 64))).bind
    (fun r => evalVal r 64 (.reg "v")) = none := by decide
