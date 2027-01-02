import Solver.Llvm.Semantics

/-! Negative soundness tests for the `gep` index bounds the flag
spellings guard: a flagged `gep` is still a checked walk, so an
index past the end of the block rejects and an index exactly at the
end is accepted, and a stride that wraps the word is rejected rather
than wrapping to a plausible address. Each rejection is paired with
the index that stays inside the same block, so the rejection is
attributable to the index and not to the allocation or the type. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- An index one past the last element of a three-element block
-- rejects: the displacement is past the block end, not the next
-- allocation.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => (applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 3⟩])).isNone
  | none => false)
-- The last in-range index of the same block accepts, so the
-- rejection above is attributable to the index, not the block.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => match applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 2⟩]) with
    | some st' => st'.get "q" == some (.word (ptrOf 1 8)) | none => false
  | none => false)
-- A huge index whose displacement wraps the word rejects instead of
-- landing on a small, plausible offset.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => (applyInstr st (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 18446744073709551615⟩])).isNone
  | none => false)
-- The same walk in two steps rejects only when the combined
-- displacement leaves the block: two steps of one reach element 2,
-- a third step of one leaves it.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => match applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩]) with
    | some st' => match applyInstr st' (some "r") (.gep (.i 32) (.reg "q") [⟨.i 64, .int 64 1⟩]) with
      | some st'' => (st''.get "r" == some (.word (ptrOf 1 8))) &&
            (applyInstr st'' (some "s") (.gep (.i 32) (.reg "r") [⟨.i 64, .int 64 1⟩])).isNone
      | none => false
    | none => false
  | none => false)
-- An `i8` walk of one byte past the block end rejects, while the
-- last byte of the block accepts: the bound is the byte end, not a
-- rounded element count.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 1))) with
  | some st => (applyInstr st (some "q") (.gep (.i 8) (.reg "p") [⟨.i 64, .int 64 4⟩])).isNone &&
      (match applyInstr st (some "q") (.gep (.i 8) (.reg "p") [⟨.i 64, .int 64 3⟩]) with
        | some st' => st'.get "q" == some (.word (ptrOf 1 3)) | none => false)
  | none => false)
