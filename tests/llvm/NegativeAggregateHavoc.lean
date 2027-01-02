import Solver.Llvm.Semantics

/-! Negative soundness tests for the choice cursor consumed by havoc:
an untracked aggregate operation does not report a tracked field, but
it must still consume exactly one choice witness, in order, so that a
later havoc or `freeze` reads the *next* witness instead of replaying
the first. Tracked pair reads and writes, and a discarded tracked
write, consume nothing. Each sequential expectation is paired with the
untampered tracked read or the same havoc at cursor 0, so a havoc that
failed to advance the cursor — or a tracked access that advanced it —
breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

/-- Witnesses indexed by cursor: `10 + k`, so `ofChoice` gives word `5`
plus `k / 2` for even `k` and poison for odd `k`. -/
private def seqChoices : Nat → Word := fun k => 10 + k

-- `200 + 100` wraps to 44 with overflow flag 1, so the pair is `(44, 1)`.
private def withPair (r : Rt) : Option Rt :=
  applyInstr r (some "p") (.checked .add false 8 (.int 64 200) (.int 64 100))

-- Two successive havocs read successive witnesses: the first missing
-- read takes `ofChoice 10` (word 5), the second `ofChoice 11` (poison),
-- and the cursor ends at 2.
#guard (match applyInstr { empty with choices := seqChoices } (some "a")
    (.extractvalue (.reg "missing") 0) with
  | some st => st.get "a" == some (.word 5) && st.cursor == 1 &&
      (match applyInstr st (some "b") (.extractvalue (.reg "missing") 1) with
        | some st' => st'.get "b" == some .poison && st'.cursor == 2
        | none => false)
  | none => false)
-- The same missing read at cursor 0 gives word 5, so the poison above
-- is attributable to the cursor having advanced, not to the read.
#guard (match applyInstr { empty with choices := seqChoices } (some "a")
    (.extractvalue (.reg "missing") 0) with
  | some st => st.get "a" == some (.word 5) && st.cursor == 1 | none => false)
-- A bad-index havoc and a missing-source havoc share the same cursor:
-- the first takes word 5, the second poison.
#guard (match withPair { empty with choices := seqChoices } with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 2) with
      | some st' => st'.get "a" == some (.word 5) &&
          (match applyInstr st' (some "b") (.extractvalue (.reg "missing") 0) with
            | some st'' => st''.get "b" == some .poison && st''.cursor == 2
            | none => false)
      | none => false
  | none => false)

-- A tracked read consumes nothing: after reading field 0, the next
-- havoc still reads witness 10 (word 5), not witness 11.
#guard (match withPair { empty with choices := seqChoices } with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 0) with
      | some st' => st'.get "a" == some (.word 44) && st'.cursor == 0 &&
          (match applyInstr st' (some "b") (.extractvalue (.reg "missing") 0) with
            | some st'' => st''.get "b" == some (.word 5) && st''.cursor == 1
            | none => false)
      | none => false
  | none => false)
-- A tracked write consumes nothing either: after writing field 1, the
-- next havoc still reads witness 10.
#guard (match withPair { empty with choices := seqChoices } with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") (.int 64 42) 1) with
      | some st' => st'.cursor == 0 &&
          (match applyInstr st' (some "b") (.extractvalue (.reg "missing") 0) with
            | some st'' => st''.get "b" == some (.word 5)
            | none => false)
      | none => false
  | none => false)
-- A discarded tracked write consumes nothing: with no result name the
-- source pair is unchanged and the next havoc still reads witness 10.
#guard (match withPair { empty with choices := seqChoices } with
  | some st => match applyInstr st none (.insertvalue (.reg "p") (.int 64 42) 0) with
      | some st' => st'.cursor == 0 &&
          (match applyInstr st' (some "b") (.extractvalue (.reg "missing") 0) with
            | some st'' => st''.get "b" == some (.word 5)
            | none => false)
      | none => false
  | none => false)

-- A void havoc binds nothing but still consumes a witness: the next
-- havoc reads witness 11 (poison), never witness 10 again.
#guard (match applyInstr { empty with choices := seqChoices } none
    (.extractvalue (.reg "missing") 0) with
  | some st => st.cursor == 1 &&
      (match applyInstr st (some "b") (.extractvalue (.reg "missing") 0) with
        | some st' => st'.get "b" == some .poison && st'.cursor == 2
        | none => false)
  | none => false)
-- A void havoc after a tracked read also consumes: the tracked read
-- leaves the cursor at 0, the void havoc takes witness 10, and the
-- following havoc takes witness 11.
#guard (match withPair { empty with choices := seqChoices } with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 1) with
      | some st' => match applyInstr st' none (.extractvalue (.reg "missing") 0) with
          | some st'' => st''.cursor == 1 &&
              (match applyInstr st'' (some "b") (.extractvalue (.reg "missing") 0) with
                | some st''' => st'''.get "b" == some .poison
                | none => false)
          | none => false
      | none => false
  | none => false)

-- `freeze` and havoc share the cursor: a concrete freeze takes witness
-- 10 but keeps its word, so the next havoc reads witness 11 (poison).
#guard (match applyInstr { empty with choices := seqChoices } (some "v")
    (.freeze (.i 8) (.int 8 7)) with
  | some st => st.get "v" == some (.word 7) && st.cursor == 1 &&
      (match applyInstr st (some "b") (.extractvalue (.reg "missing") 0) with
        | some st' => st'.get "b" == some .poison
        | none => false)
  | none => false)
-- A poison freeze takes the masked witness 10 (word 10), a tracked
-- read between the two consumes nothing, and the havoc after it still
-- reads witness 11 (poison).
#guard (match withPair { empty with choices := seqChoices } with
  | some st => match applyInstr st (some "v") (.freeze (.i 8) .poison) with
      | some st' => st'.get "v" == some (.word 10) && st'.cursor == 1 &&
          (match applyInstr st' (some "a") (.extractvalue (.reg "p") 0) with
            | some st'' => st''.get "a" == some (.word 44) && st''.cursor == 1 &&
                (match applyInstr st'' (some "b") (.extractvalue (.reg "missing") 0) with
                  | some st''' => st'''.get "b" == some .poison && st'''.cursor == 2
                  | none => false)
            | none => false)
      | none => false
  | none => false)
