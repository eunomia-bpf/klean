import Solver.Llvm.Semantics

/-! Negative soundness tests for the flag-less `Instr.gep` the extractor
emits for `getelementptr` spellings carrying `inbounds`, `nuw`, `nusw`
or `inrange(lo, hi)`: the flags are admission promises about the source
IR, not inputs the word evaluator may act on, so the emitted GEP must
still reject a base or index the bounds check refuses.  A tampered
out-of-range or negative index, an unbound base, or a poison index
rejects exactly as it does for the flag-less form, while the in-range
index resolves.  Each rejection is paired with the untampered case, so
treating a flag as a permission to skip the bounds check breaks this
file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The in-range index resolves on the allocation, as the flag-less form.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => match applyInstr st (some "q")
        (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩]) with
      | some st' => st'.get "q" == some (.word (ptrOf 1 4)) | none => false
  | none => false)
-- One past the last element rejects: the flag promises the source
-- index was in range, it does not license the evaluator to keep it.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => (applyInstr st (some "q")
        (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 3⟩])).isNone
  | none => false)
-- A negative index walks before the block and rejects.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => (applyInstr st (some "q")
        (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 (-1)⟩])).isNone
  | none => false)
-- An unbound base rejects rather than defaulting to a flat word.
#guard (applyInstr empty (some "q")
  (.gep (.i 32) (.reg "missing") [⟨.i 64, .int 64 1⟩])).isNone
-- A poison index defers to poison, not to a guessed offset.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (match applyInstr (st.set "j" .poison) (some "q")
        (.gep (.i 32) (.reg "p") [⟨.i 64, .reg "j"⟩]) with
      | some st' => st'.get "q" == some .poison | none => false)
  | none => false)
