import Solver.Llvm.Semantics

/-! Negative soundness tests for pointer-cast widths the other negative
suites do not pin together: `ptrtoint` at destination widths `0`, `1`,
`32` and `128` (not only the `64`/`32` pair the main suite pins), and the
`zext` lowering of `inttoptr` at source and destination widths past the
pointer word. A flat word masks to the destination width — including
width `0`, which collapses to word `0` — while a block-tagged pointer
has no modeled address at *any* destination width, so a tampered
destination cannot resurrect the offset. The `inttoptr` direction
masks at the source width first, so bits above it never reach the
pointer word, and a narrowing `zext` masks at the destination too.
Each verdict is paired with the same operand at a width that keeps it,
so a change that guesses a width, or that truncates a tagged pointer
at a non-`64` destination, breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `ptrtoint` masks a flat word to the destination width, whatever it
-- is: width `1` keeps only the low bit, width `0` collapses to word
-- `0`, and width `128` keeps the flat word unchanged.
#guard (match applyInstr empty (some "v") (.ptrtoint 1 (.int 64 3)) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.ptrtoint 1 (.int 64 2)) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.ptrtoint 0 (.int 64 42)) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.ptrtoint 128 (.int 64 42)) with
  | some st => st.get "v" == some (.word 42) | none => false)
#guard (match applyInstr empty (some "v") (.ptrtoint 32 (.int 64 (2 ^ 32 + 5))) with
  | some st => st.get "v" == some (.word 5) | none => false)
-- Poison still defers to poison at a non-`64` destination.
#guard (match applyInstr empty (some "v") (.ptrtoint 1 .poison) with
  | some st => st.get "v" == some .poison | none => false)
-- A block-tagged pointer has no address at width `0`, `1` or `128`
-- either: the destination width is not consulted before the tag test.
#guard (applyInstr { empty with regs := [("p", .word (ptrOf 1 0))] }
    (some "v") (.ptrtoint 0 (.reg "p"))).isNone
#guard (applyInstr { empty with regs := [("p", .word (ptrOf 1 0))] }
    (some "v") (.ptrtoint 1 (.reg "p"))).isNone
#guard (applyInstr { empty with regs := [("p", .word (ptrOf 1 0))] }
    (some "v") (.ptrtoint 128 (.reg "p"))).isNone
-- The same rejection through a fresh allocation, at a wide destination.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st (some "v") (.ptrtoint 128 (.reg "p"))).isNone
  | none => false)

-- `inttoptr` lowers to `zext`: the value masks at the source width
-- first, so a word written above `i1` or `i32` does not leak into the
-- pointer word, and a widening to `128` keeps the masked value.
#guard (match applyInstr empty (some "v") (.zext 1 64 (.int 64 3)) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 64 (2 ^ 32 + 5))) with
  | some st => st.get "v" == some (.word 5) | none => false)
#guard (match applyInstr empty (some "v") (.zext 64 128 (.int 64 42)) with
  | some st => st.get "v" == some (.word 42) | none => false)
-- A narrowing `zext` masks at the destination as well: `i64` to `i32`
-- drops the high word, and `i128` to `i64` drops bits above `2 ^ 64`.
#guard (match applyInstr empty (some "v") (.zext 64 32 (.int 64 (2 ^ 32 + 5))) with
  | some st => st.get "v" == some (.word 5) | none => false)
#guard (match applyInstr empty (some "v") (.zext 128 64 (.int 128 (2 ^ 64 + 5))) with
  | some st => st.get "v" == some (.word 5) | none => false)
-- A widening `trunc` into `i128` keeps the word, as the opposite
-- direction of the `i128` refusals above.
#guard (match applyInstr empty (some "v") (.trunc 64 128 (.int 64 42)) with
  | some st => st.get "v" == some (.word 42) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 128 64 (.int 128 (2 ^ 64 + 5))) with
  | some st => st.get "v" == some (.word 5) | none => false)

-- Sign-extension narrowing from `i128` reads the sign bit at `128`:
-- the all-ones word and `2 ^ 128 - 2` both keep their low `64` bits,
-- never a widened or zero-extended reading.
#guard (match applyInstr empty (some "v") (.sext 128 64 (.int 128 (2 ^ 128 - 1))) with
  | some st => st.get "v" == some (.word (2 ^ 64 - 1)) | none => false)
#guard (match applyInstr empty (some "v") (.sext 128 64 (.int 128 (2 ^ 128 - 2))) with
  | some st => st.get "v" == some (.word (2 ^ 64 - 2)) | none => false)
#guard (match applyInstr empty (some "v") (.sext 128 64 (.int 128 5)) with
  | some st => st.get "v" == some (.word 5) | none => false)
