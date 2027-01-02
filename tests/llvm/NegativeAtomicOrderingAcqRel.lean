import Solver.Llvm.Semantics

/-! Negative soundness tests for `acq_rel`/`consume` atomic orderings
and ordering-less atomic stores, the Lean half of the extractor's
atomic-ordering rejection (the extractor half is
`tests/extractor/test_negative_atomic_ordering_acqrel.py`): the scalar
replay models no ordering, so the extractor leaves every such store
unread as an 8-byte `undef` store, and that store must reject at the
named address — never write the written value — while the same store
with a bound address and value writes normally, and a load of the
named pointer returns the stored word. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The unread `acq_rel`/`consume`/ordering-less atomic store rejects
-- outright: no state, whether or not a result is named. The written
-- value never reaches memory.
#guard (applyInstr empty none (.store (.i 64) .undef .undef 0)).isNone
#guard (applyInstr empty (some "v") (.store (.i 64) .undef .undef 0)).isNone
-- A bound value against an unread address is the same rejection: the
-- address, not the value, is what the extractor leaves open.
#guard (match applyInstr empty none (.store (.i 64) .undef (.int 64 1) 0) with
  | none => true | some _ => false)

-- The untampered neighbour writes: a bound address and a bound value
-- store normally, and a load of the same pointer returns the word.
#guard (match applyInstr empty (some "p") (.alloca (.i 64) none) with
  | some st => match applyInstr st none
        (.store (.i 64) (.reg "p") (.int 64 1) 0) with
      | some st' => match applyInstr st' (some "v")
            (.load (.i 64) (.reg "p") 0) with
          | some st'' => st''.get "v" == some (.word 1) | none => false
      | none => false
  | none => false)

-- An `acq_rel` load reads the named pointer: after an alloca and a
-- bound store, the load returns the stored word, not an unread
-- substitute.
#guard (match applyInstr empty (some "p") (.alloca (.i 64) none) with
  | some st => match applyInstr st none
        (.store (.i 64) (.reg "p") (.int 64 41) 0) with
      | some st' => match applyInstr st' (some "v")
            (.load (.i 64) (.reg "p") 0) with
          | some st'' => st''.get "v" == some (.word 41) | none => false
      | none => false
  | none => false)
-- A load of a pointer that was never bound rejects, so an address
-- polluted by ordering text cannot fall back to a guessed block.
#guard (applyInstr empty (some "v") (.load (.i 64) (.reg "missing") 0)).isNone
#guard (applyInstr empty (some "v") (.load (.i 64) (.int 64 0) 0)).isNone
