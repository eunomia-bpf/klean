import Solver.Llvm.Semantics

/-! Negative soundness tests for axes the other negative suites do not pin
together: the `Instr.checked` overflow pair read back through
`extractvalue` / `insertvalue` after the overflow flag is set (the pair
must keep both the wrapped word and the flag, and a later insertion must
not lose the flag), a `tail` call going through the same return oracle
as a plain call (the `tail` flag changes nothing about the result, and
no oracle still rejects), and `finish` on a `callbr` terminator, which
has no modeled successor or result at all. Each rejection or reading is
paired with the untampered case at the same width. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

private def pair (op : OverflowOp) (signed : Bool) (w : Nat) (a b : Val) :
    Option (Scalar × Scalar) :=
  (applyInstr empty (some "p") (.checked op signed w a b)).bind
    fun st => st.pairs[0]?.map Prod.snd

-- The overflow flag survives projection: a signed `127 + 1` reads back
-- as the wrapped word 128 in field 0 and the overflow bit 1 in field 1,
-- while the same sum read unsigned keeps flag 0.
#guard pair .add true 8 (.int 8 127) (.int 8 1) = some (.word 128, .word 1)
#guard pair .add false 8 (.int 8 127) (.int 8 1) = some (.word 128, .word 0)
-- The signedness also splits subtraction at the signed bottom:
-- `-128 - 1` wraps to 127 with flag 1 signed, but `128 - 1 = 127` is
-- clean unsigned.
#guard pair .sub true 8 (.int 8 128) (.int 8 1) = some (.word 127, .word 1)
#guard pair .sub false 8 (.int 8 128) (.int 8 1) = some (.word 127, .word 0)
-- Multiplication overflow keeps the wrapped word in field 0:
-- `-128 * 2` wraps to 0 with flag 1 signed and `128 * 2` to 0 with
-- flag 1 unsigned, while `-128 * 1` stays clean in both readings.
#guard pair .mul true 8 (.int 8 128) (.int 8 2) = some (.word 0, .word 1)
#guard pair .mul false 8 (.int 8 128) (.int 8 2) = some (.word 0, .word 1)
#guard pair .mul true 8 (.int 8 128) (.int 8 1) = some (.word 128, .word 0)
#guard pair .mul false 8 (.int 8 128) (.int 8 1) = some (.word 128, .word 0)

-- A poison operand poisons both fields, and projecting either field of
-- a poison pair binds poison, never the zero witness.
#guard (match applyInstr empty (some "p") (.checked .add true 8 .poison (.int 8 1)) with
  | some st => (match applyInstr st (some "a") (.extractvalue (.reg "p") 0) with
      | some st' => st'.get "a" == some .poison | none => false)
  | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) .poison) with
  | some st => (match applyInstr st (some "b") (.extractvalue (.reg "p") 1) with
      | some st' => st'.get "b" == some .poison | none => false)
  | none => false)

-- Inserting into field 1 of an overflow pair keeps the wrapped word in
-- field 0 and stores the inserted value in field 1; inserting into
-- field 0 keeps the flag in field 1.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 127) (.int 8 1)) with
  | some st =>
      match applyInstr st (some "q") (.insertvalue (.reg "p") (.int 64 9) 1) with
      | some st' =>
          match applyInstr st' (some "a") (.extractvalue (.reg "q") 0) with
          | some st'' => (match applyInstr st'' (some "b") (.extractvalue (.reg "q") 1) with
              | some st''' => st'''.get "a" == some (.word 128) && st'''.get "b" == some (.word 9)
                | none => false)
          | none => false
      | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 127) (.int 8 1)) with
  | some st =>
      match applyInstr st (some "q") (.insertvalue (.reg "p") (.int 64 9) 0) with
      | some st' =>
          match applyInstr st' (some "a") (.extractvalue (.reg "q") 1) with
          | some st'' => st''.get "a" == some (.word 1) | none => false
      | none => false
  | none => false)
-- Inserting a poison value into field 1 defers to poison on read-back,
-- and an unbound inserted value rejects the insertion at either field.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st =>
      match applyInstr st (some "q") (.insertvalue (.reg "p") .poison 1) with
      | some st' => (match applyInstr st' (some "b") (.extractvalue (.reg "q") 1) with
          | some st'' => st''.get "b" == some .poison | none => false)
      | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st => (applyInstr st (some "q") (.insertvalue (.reg "p") (.reg "missing") 1)).isNone
  | none => false)

-- A `tail` call is evaluated exactly like a plain call: with a return
-- oracle it binds the oracle word, and with no oracle it rejects.
private def oracle : Rt := { empty with callRet := fun _ _ => some 77 }
#guard (match applyInstr oracle (some "v")
    (.call ⟨.fn "g", [(.int 32 5)], some (.i 32), true⟩) with
  | some st => st.get "v" == some (.word 77) | none => false)
#guard (applyInstr empty (some "v")
    (.call ⟨.fn "g", [(.int 32 5)], some (.i 32), true⟩)).isNone
-- The `tail` flag does not admit a void call to an unknown callee
-- either: a void tail call still rejects, as does a plain one.
#guard (applyInstr empty none (.call ⟨.fn "g", [], none, true⟩)).isNone
#guard (applyInstr empty none (.call ⟨.fn "g", [], none, false⟩)).isNone

-- `finish` on a `callbr` has no successor and no result, with any
-- callee, target list or return type: the template's fallthrough label
-- is not a sound default.
example : finish empty .void (.callbr ⟨.fn "x", [], none, false⟩ "t" ["f"]) = none :=
  finish_callbr empty .void ⟨.fn "x", [], none, false⟩ "t" ["f"]
example : finish empty (.i 32) (.callbr ⟨.asm "br %0" true, [], some (.i 32), false⟩ "t" []) = none :=
  finish_callbr empty (.i 32) ⟨.asm "br %0" true, [], some (.i 32), false⟩ "t" []
#guard (finish empty .void (.callbr ⟨.indirect (.reg "fp"), [], none, false⟩ "t" ["f"])).isNone
