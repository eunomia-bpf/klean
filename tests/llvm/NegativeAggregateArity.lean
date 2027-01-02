import Solver.Llvm.Semantics

/-! Negative soundness tests for `insertvalue` evaluation order and
`extractvalue`/`insertvalue` operand shapes the tracked-pair suites do
not pin: an `insertvalue` evaluates its inserted value *before* the
pair lookup, so an unbound insert rejects even when the write would
otherwise havoc (missing source, out-of-range index, non-register
source, or a void result), while a bound insert still havocs there;
a non-register source, a global source, or a `none` result must never
bind a tracked field, and a poison insert poisons the field it writes
while a poison source havocs. Each rejection is paired with the
untampered pair read or write it was derived from. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `200 + 100` wraps to 44 with overflow flag 1, so the pair is `(44, 1)`.
private def withPair (r : Rt) : Option Rt :=
  applyInstr r (some "p") (.checked .add false 8 (.int 64 200) (.int 64 100))

-- The untampered field read and write return the tracked fields.
#guard (match withPair empty with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 0) with
      | some st' => st'.get "a" == some (.word 44) | none => false
  | none => false)
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") (.int 64 42) 0) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 1) with
          | some st'' => st''.get "a" == some (.word 1) | none => false
      | none => false
  | none => false)

-- The inserted value is evaluated first: an unbound insert rejects
-- the instruction even when the source is missing or the index is
-- out of range, instead of havocing the way a bound insert does.
#guard (applyInstr empty (some "u")
    (.insertvalue (.reg "missing") (.reg "missing2") 0)).isNone
#guard (match withPair empty with
  | some st => (applyInstr st (some "u")
      (.insertvalue (.reg "p") (.reg "missing") 2)).isNone
  | none => false)
#guard (applyInstr empty (some "u")
    (.insertvalue .poison (.reg "missing") 0)).isNone
#guard (applyInstr empty none
    (.insertvalue (.reg "missing") (.reg "missing2") 0)).isNone

-- With a bound insert, the same missing source, bad index and poison
-- source havoc through the choice witness (choice 6 is word 3) —
-- never a tracked field, and never a rejection.
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "u")
    (.insertvalue (.reg "missing") (.int 64 1) 0) with
  | some st => st.get "u" == some (.word 3) | none => false)
#guard (match withPair { empty with choices := fun _ => 6 } with
  | some st => match applyInstr st (some "u")
        (.insertvalue (.reg "p") (.int 64 42) 2) with
      | some st' => st'.get "u" == some (.word 3) | none => false
  | none => false)
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "u")
    (.insertvalue .poison (.int 64 1) 0) with
  | some st => st.get "u" == some (.word 3) | none => false)
-- A poison insert evaluates and writes poison into the field, not a
-- havoc: the written field reads back poison and the other field
-- stays intact.
#guard (match withPair { empty with choices := fun _ => 1 } with
  | some st => match applyInstr st (some "u")
        (.insertvalue (.reg "p") .poison 0) with
      | some st' => match applyInstr st' (some "a")
            (.extractvalue (.reg "u") 0) with
          | some st'' => st''.get "a" == some .poison | none => false
      | none => false
  | none => false)

-- A non-register source is not a pair: `extractvalue` havocs, and an
-- insert into it havocs even with a bound value, never binding a field.
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "a")
    (.extractvalue (.glob "g") 0) with
  | some st => st.get "a" == some (.word 3) | none => false)
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "a")
    (.extractvalue (.int 64 9) 1) with
  | some st => st.get "a" == some (.word 3) | none => false)
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "u")
    (.insertvalue (.glob "g") (.int 64 1) 0) with
  | some st => st.get "u" == some (.word 3) | none => false)
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "u")
    (.insertvalue (.int 64 9) (.int 64 1) 1) with
  | some st => st.get "u" == some (.word 3) | none => false)

-- A result-free insert still writes the pair under the source name,
-- but an unbound insert rejects even with `none`.
#guard (match withPair empty with
  | some st => match applyInstr st none
        (.insertvalue (.reg "p") (.int 64 42) 0) with
      | some st' => match applyInstr st' (some "a")
            (.extractvalue (.reg "p") 0) with
          | some st'' => st''.get "a" == some (.word 42) | none => false
      | none => false
  | none => false)
#guard (match withPair empty with
  | some st => (applyInstr st none
      (.insertvalue (.reg "p") (.reg "missing") 0)).isNone
  | none => false)

-- A poison insert writes poison into field 1 and leaves field 0
-- intact, mirroring the field-0 case.
#guard (match withPair empty with
  | some st => match applyInstr st (some "u")
        (.insertvalue (.reg "p") .poison 1) with
      | some st' => match applyInstr st' (some "b")
            (.extractvalue (.reg "u") 1) with
          | some st'' => st''.get "b" == some .poison | none => false
      | none => false
  | none => false)
#guard (match withPair empty with
  | some st => match applyInstr st (some "u")
        (.insertvalue (.reg "p") .poison 1) with
      | some st' => match applyInstr st' (some "a")
            (.extractvalue (.reg "u") 0) with
          | some st'' => st''.get "a" == some (.word 44) | none => false
      | none => false
  | none => false)
