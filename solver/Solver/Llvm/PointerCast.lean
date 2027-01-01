import Solver.Llvm.Semantics

/-!
# Pointer casts

`bitcast`, `ptrtoint` and `inttoptr` act on the single packed word that
already represents every value in the executable semantics: a pointer is
`ptrOf block offset` (see `Semantics`), an integer is its masked word.
So, for a cast at width `w`, the only possible effect is the width mask;
at the pointer width `64` the cast is the identity on words. These
lemmas state exactly that, for every block and offset, without any
assumption on the value: the cast preserves block and offset, preserves
null, preserves poison, and is invertible at width `64`.

No instruction constructor is added: `applyInstr` has no `bitcast` /
`ptrtoint` / `inttoptr` case, and the cast functions below are the
word-level meaning such a case would evaluate to.
-/
namespace Klean.Llvm.PointerCast

/-- `ptrtoint` at width `w`: the pointer word at the pointer width `64`
is unchanged (the packed block/offset word is already the 64-bit
representation); narrower casts mask to `w` bits. -/
def ptrtoint (w : Nat) (p : Word) : Word := if w = 64 then p else maskU w p

/-- `inttoptr` at width `w`: the integer word at width `64` is unchanged;
narrower casts mask to `w` bits. -/
def inttoptr (w : Nat) (v : Word) : Word := if w = 64 then v else maskU w v

/-- `bitcast` between pointer and integer types of the same width:
the word is unchanged, poison stays poison. -/
def bitcast : Scalar → Scalar := id

theorem ptrtoint_64 (p : Word) : ptrtoint 64 p = p := by simp [ptrtoint]

theorem inttoptr_64 (v : Word) : inttoptr 64 v = v := by simp [inttoptr]

theorem ptrtoint_eq_maskU {w : Nat} (hw : w ≠ 64) (p : Word) :
    ptrtoint w p = maskU w p := by simp [ptrtoint, hw]

theorem inttoptr_eq_maskU {w : Nat} (hw : w ≠ 64) (v : Word) :
    inttoptr w v = maskU w v := by simp [inttoptr, hw]

/-- Round trip through an integer of width `w` keeps exactly the `w`-bit
mask, and is exact at the pointer width. -/
theorem inttoptr_ptrtoint {w : Nat} (hw : w ≠ 64) (p : Word) :
    inttoptr w (ptrtoint w p) = maskU w p := by
  rw [ptrtoint_eq_maskU hw, inttoptr_eq_maskU hw]
  exact Nat.mod_mod _ _

theorem ptrtoint_inttoptr {w : Nat} (hw : w ≠ 64) (v : Word) :
    ptrtoint w (inttoptr w v) = maskU w v := by
  rw [inttoptr_eq_maskU hw, ptrtoint_eq_maskU hw]
  exact Nat.mod_mod _ _

/-- At the pointer width the round trips are exact. -/
theorem ptrtoint_inttoptr_64 (p : Word) : ptrtoint 64 (inttoptr 64 p) = p := by
  rw [inttoptr_64, ptrtoint_64]

theorem inttoptr_ptrtoint_64 (p : Word) : inttoptr 64 (ptrtoint 64 p) = p := by
  rw [ptrtoint_64, inttoptr_64]

/-- `bitcast` on words is the identity, in both directions. -/
theorem bitcast_word (p : Word) : bitcast (.word p) = .word p := rfl

theorem bitcast_poison : bitcast .poison = .poison := rfl

theorem bitcast_involutive (x : Scalar) : bitcast (bitcast x) = x := rfl

/-- `ptrtoint` at width `64` preserves the provenance block and offset. -/
theorem blockOf_ptrtoint_64 (p : Word) : blockOf (ptrtoint 64 p) = blockOf p := by
  rw [ptrtoint_64]

theorem ofsOf_ptrtoint_64 (p : Word) : ofsOf (ptrtoint 64 p) = ofsOf p := by
  rw [ptrtoint_64]

theorem blockOf_inttoptr_64 (v : Word) : blockOf (inttoptr 64 v) = blockOf v := by
  rw [inttoptr_64]

theorem ofsOf_inttoptr_64 (v : Word) : ofsOf (inttoptr 64 v) = ofsOf v := by
  rw [inttoptr_64]

/-- Null is fixed by every pointer cast. -/
theorem ptrtoint_null (w : Nat) : ptrtoint w 0 = 0 := by
  unfold ptrtoint
  split <;> simp [maskU]

theorem inttoptr_null (w : Nat) : inttoptr w 0 = 0 := by
  unfold inttoptr
  split <;> simp [maskU]

theorem bitcast_null : bitcast (.word 0) = .word 0 := rfl

/-- At width `64`, `ptrtoint` and `inttoptr` are injective. -/
theorem ptrtoint_64_injective : Function.Injective (ptrtoint 64) := by
  intro a b h
  rw [ptrtoint_64, ptrtoint_64] at h
  exact h

theorem inttoptr_64_injective : Function.Injective (inttoptr 64) := by
  intro a b h
  rw [inttoptr_64, inttoptr_64] at h
  exact h

theorem ptrtoint_64_ne {p q : Word} (h : p ≠ q) : ptrtoint 64 p ≠ ptrtoint 64 q := by
  rw [ptrtoint_64, ptrtoint_64]
  exact h

theorem inttoptr_64_ne {v w : Word} (h : v ≠ w) : inttoptr 64 v ≠ inttoptr 64 w := by
  rw [inttoptr_64, inttoptr_64]
  exact h

/-- A pointer in a live block stays in that block after a 64-bit cast. -/
theorem provenance_64 {p : Word} (h : blockOf p ≠ 0) :
    blockOf (ptrtoint 64 p) ≠ 0 := by
  rwa [blockOf_ptrtoint_64]

end Klean.Llvm.PointerCast
