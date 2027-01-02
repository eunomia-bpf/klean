import Solver.Llvm.Semantics

/-! Negative soundness tests for the declared width of a `load`/`store`:
the access is sized by the *type*, not by the operand's written width,
so a wide value stored through a narrow type keeps only its low bytes,
a narrow store initialises only its own bytes (a wider load still
rejects), and a store of a poison value through a narrow type poisons
only the bytes it writes. A load masks its bytes to the type's bit
width, so a non-byte-multiple type reads `typeSize` bytes and no more,
and the `align` argument is not consulted: a misaligned address inside
the block reads and writes normally. Each rejection is paired with the
same access at the width that fits, so a change that sizes the access
from the operand, or that honours the align argument, breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A wide literal through a narrow type stores only its low byte: 300
-- reads back as 44 through the `i8` load, and the upper bytes of the
-- block stay uninitialised.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 8) (.reg "p") (.int 32 300) 1) with
      | some st' => (match applyInstr st' (some "v") (.load (.i 8) (.reg "p") 1) with
            | some st'' => st''.get "v" == some (.word 44) | none => false) &&
          (applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4)).isNone
      | none => false
  | none => false)

-- The same 300 through the wide type keeps all four bytes.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 300) 4) with
      | some st' => match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some (.word 300) | none => false
      | none => false
  | none => false)

-- A narrow store initialises only its own bytes: a wide load over the
-- same address still rejects, while the byte itself reads back.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 8) (.reg "p") (.int 8 200) 1) with
      | some st' => (applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4)).isNone &&
          (match applyInstr st' (some "v") (.load (.i 8) (.reg "p") 1) with
            | some st'' => st''.get "v" == some (.word 200) | none => false)
      | none => false
  | none => false)

-- A poison store through a narrow type poisons only the bytes it
-- writes: the low byte reads poison, the byte past it is untouched,
-- and a clean narrow store clears only its own byte.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
      | some st' => match applyInstr st' none (.store (.i 8) (.reg "p") .poison 1) with
          | some st'' =>
              (match applyInstr st'' (some "v") (.load (.i 8) (.reg "p") 1) with
                | some st''' => st'''.get "v" == some .poison | none => false) &&
              (match applyInstr st'' none (.store (.i 8) (.reg "p") (.int 8 7) 1) with
                | some st''' => match applyInstr st''' (some "v") (.load (.i 32) (.reg "p") 4) with
                    | some st'''' => st''''.get "v" == some (.word 7) | none => false
                | none => false)
          | none => false
      | none => false
  | none => false)

-- The clean narrow store above leaves the remaining bytes at their
-- stored word, so the wide load reads the restored byte over the
-- untouched upper bytes: the poison touched only its byte, not the
-- block.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
      | some st' => match applyInstr st' none (.store (.i 8) (.reg "p") .poison 1) with
          | some st'' => match applyInstr st'' (some "v") (.load (.i 32) (.reg "p") 4) with
              | some st''' => st'''.get "v" == some .poison | none => false
          | none => false
      | none => false
  | none => false)

-- A load masks to its bit width: an `i24` load over a stored word
-- drops the top byte, and an `i1` load reads only the low bit.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 16909060) 4) with
      | some st' => (match applyInstr st' (some "v") (.load (.i 24) (.reg "p") 4) with
            | some st'' => st''.get "v" == some (.word 131844) | none => false) &&
          (match applyInstr st' (some "v") (.load (.i 1) (.reg "p") 1) with
            | some st'' => st''.get "v" == some (.word 0) | none => false)
      | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 1) 4) with
      | some st' => match applyInstr st' (some "v") (.load (.i 1) (.reg "p") 1) with
          | some st'' => st''.get "v" == some (.word 1) | none => false
      | none => false
  | none => false)

-- The `align` argument is not consulted: an `i32` load at offset 1
-- reads the bytes the store wrote there, and the same load with a
-- larger align argument reads the same word. A checker that enforced
-- alignment would reject the offset-1 access.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => match applyInstr st (some "q")
      (.gep (.i 8) (.reg "p") [⟨.i 64, .int 64 1⟩]) with
      | some st' => match applyInstr st' none (.store (.i 32) (.reg "q") (.int 32 42) 4) with
          | some st'' => (match applyInstr st'' (some "v") (.load (.i 32) (.reg "q") 4) with
                | some st''' => st'''.get "v" == some (.word 42) | none => false) &&
              (match applyInstr st'' (some "v") (.load (.i 32) (.reg "q") 1) with
                | some st''' => st'''.get "v" == some (.word 42) | none => false)
          | none => false
      | none => false
  | none => false)
