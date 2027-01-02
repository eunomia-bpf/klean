import Solver.Llvm.Semantics

/-! Negative soundness tests for pointer `icmp` the other negative suites
do not pin: within one block the order is by offset, but across blocks
the packed word order is *not* consulted — the comparison defers to the
`ptrOrder` oracle, so tampering the oracle flips the result while a
tampered packed address must not. Equality is exact on both components
of the packed pointer, a flat integer literal is masked to 64 bits and
so loses its block tag, and a poison operand defers rather than taking
the oracle. Each rejection is paired with the untampered case. -/

open Klean.Llvm

private def inBlock (regs : List (String × Scalar)) : Rt :=
  { mem := (Mem.empty.alloc 4).1, regs }

/-- Two registers naming offsets in blocks 1 and 2. -/
private def two (p q : Nat) : Rt :=
  inBlock [("p", .word (ptrOf 1 p)), ("q", .word (ptrOf 2 q))]

-- Within a block the offset decides, whichever way the words fall.
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 2)), ("q", .word (ptrOf 1 3))])
    (some "c") (.icmp .ult .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 3)), ("q", .word (ptrOf 1 2))])
    (some "c") (.icmp .ult .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 2)), ("q", .word (ptrOf 1 2))])
    (some "c") (.icmp .ult .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- A `ugt` within a block reads the same offset order reversed.
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 3)), ("q", .word (ptrOf 1 2))])
    (some "c") (.icmp .ugt .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 1) | none => false)

-- Across blocks the packed order is not the pointer order: the default
-- oracle answers false even though the packed word of `p` is smaller,
-- and the true oracle answers true. Neither answer is derivable from
-- the words alone.
#guard (match applyInstr (two 2 0) (some "c")
    (.icmp .ult .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr { two 2 0 with ptrOrder := fun _ _ _ => true } (some "c")
    (.icmp .ult .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- The same pair in the other order still defers: swapping the operands
-- does not let the packed comparison decide either way.
#guard (match applyInstr (two 0 2) (some "c")
    (.icmp .ult .ptr (.reg "q") (.reg "p")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr { two 0 2 with ptrOrder := fun _ _ _ => true } (some "c")
    (.icmp .ult .ptr (.reg "q") (.reg "p")) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- An integer comparison of the same two packed words *does* use the
-- word order, so the pointer form is not a relabelling of it.
#guard (match applyInstr (two 2 0) (some "c")
    (.icmp .ult 64 (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (two 0 2) (some "c")
    (.icmp .ult 64 (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 1) | none => false)

-- Equality needs both components: equal offsets in different blocks are
-- unequal, equal words in one block are equal, and a block tag is never
-- ignored by `ne`.
#guard (match applyInstr (two 2 2) (some "c")
    (.icmp .eq .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (two 2 2) (some "c")
    (.icmp .ne .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 2)), ("q", .word (ptrOf 1 2))])
    (some "c") (.icmp .eq .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 2)), ("q", .word (ptrOf 1 3))])
    (some "c") (.icmp .eq .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- `eq` and `ne` are decided inside `comparePtr` without the oracle, so
-- a true oracle does not move them.
#guard (match applyInstr { two 2 2 with ptrOrder := fun _ _ _ => true } (some "c")
    (.icmp .eq .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- A packed pointer written as a flat integer literal is masked to 64
-- bits and reads as its offset: the block tag is lost, so the literal
-- compares equal to the offset alone, and a literal pair collapses to
-- offset equality.
#guard (match applyInstr { mem := Mem.empty } (some "c")
    (.icmp .eq .ptr (.int 64 (ptrOf 1 2)) (.int 64 2)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr { mem := Mem.empty } (some "c")
    (.icmp .eq .ptr (.int 64 (ptrOf 1 2)) (.int 64 (ptrOf 2 2))) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- The same comparison through registers keeps the block tags.
#guard (match applyInstr (two 2 2) (some "c")
    (.icmp .eq .ptr (.reg "p") (.reg "q")) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- `null` is the flat word 0, so it is equal only to the offset-0
-- pointer in block 0; a block-1 offset-0 pointer is not null.
#guard (match applyInstr { mem := Mem.empty } (some "c")
    (.icmp .eq .ptr .null .null) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 0))]) (some "c")
    (.icmp .eq .ptr (.reg "p") .null) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 0))]) (some "c")
    (.icmp .ne .ptr (.reg "p") .null) with
  | some st => st.get "c" == some (.word 1) | none => false)

-- A poison operand defers to poison even when the other operand is a
-- block pointer and even under a true oracle: the oracle decides
-- orders, never poison.
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 2))]) (some "c")
    (.icmp .ult .ptr .poison (.reg "p")) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr { inBlock [("p", .word (ptrOf 1 2))] with ptrOrder := fun _ _ _ => true }
    (some "c") (.icmp .ult .ptr .poison (.reg "p")) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr (inBlock [("p", .word (ptrOf 1 2))]) (some "c")
    (.icmp .ult .ptr (.reg "p") .poison) with
  | some st => st.get "c" == some .poison | none => false)
-- An unbound operand rejects outright, in either position.
#guard (applyInstr (inBlock [("p", .word (ptrOf 1 2))]) (some "c")
  (.icmp .ult .ptr (.reg "missing") (.reg "p"))).isNone
#guard (applyInstr (inBlock [("p", .word (ptrOf 1 2))]) (some "c")
  (.icmp .ult .ptr (.reg "p") (.reg "missing"))).isNone
-- `undef` is the flat word 0, so it compares equal to `null`.
#guard (match applyInstr { mem := Mem.empty } (some "c")
    (.icmp .eq .ptr .undef .null) with
  | some st => st.get "c" == some (.word 1) | none => false)
