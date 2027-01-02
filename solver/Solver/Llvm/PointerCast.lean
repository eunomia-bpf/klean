import Solver.Llvm.Semantics

/-!
# Pointer casts

A pointer in the executable semantics is the packed word `ptrOf block offset`.
That word is not a machine address: `ptrOf 1 0` is `2 ^ 64`, which no `i64`
holds. `ptrtoint` therefore needs an address for each block. `Layout` states
what such an assignment must satisfy, and it is a premise of every result
here.

An integer result does not carry a block, so no function from addresses back
to pointers is defined. At width `64` the address determines an in-bounds
pointer among the live blocks. Narrower casts keep the low bits only.

`applyInstr` has no `ptrtoint` or `inttoptr` case, so these definitions are
not yet used by executed code.
-/
namespace Klean.Llvm.PointerCast

/-- Addresses for the blocks in `live`. Each block lies in the 64-bit address
space away from address zero, and distinct blocks do not overlap. -/
structure Layout where
  live : Nat → Prop
  base : Nat → Nat
  size : Nat → Nat
  null : base 0 = 0
  positive : ∀ b, live b → 0 < base b
  fits : ∀ b, live b → base b + size b ≤ 2 ^ 64
  apart : ∀ a b, live a → live b → a ≠ b →
    base a + size a ≤ base b ∨ base b + size b ≤ base a

/-- A pointer to a byte of a live block. One-past-the-end is excluded because
that address may be the start of the next block. -/
def InBounds (L : Layout) (p : Word) : Prop :=
  L.live (blockOf p) ∧ ofsOf p < L.size (blockOf p)

/-- `ptrtoint` to `iw`. -/
def ptrtoint (L : Layout) (w : Nat) (p : Word) : Word :=
  maskU w (L.base (blockOf p) + ofsOf p)

theorem ptrtoint_lt (L : Layout) (w : Nat) (p : Word) : ptrtoint L w p < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-- An in-bounds address does not wrap at width `64`. -/
theorem ptrtoint_64 {L : Layout} {p : Word} (h : InBounds L p) :
    ptrtoint L 64 p = L.base (blockOf p) + ofsOf p := by
  have := L.fits _ h.1
  exact Nat.mod_eq_of_lt (by have := h.2; omega)

theorem ptrtoint_null (L : Layout) (w : Nat) : ptrtoint L w 0 = 0 := by
  simp [ptrtoint, blockOf, ofsOf, maskU, L.null]

theorem ptrtoint_ne_zero {L : Layout} {p : Word} (h : InBounds L p) :
    ptrtoint L 64 p ≠ 0 := by
  have := L.positive _ h.1
  rw [ptrtoint_64 h]
  exact Nat.ne_of_gt (Nat.add_pos_left this _)

/-- The 64-bit address identifies an in-bounds pointer. -/
theorem ptrtoint_64_inj {L : Layout} {p q : Word} (hp : InBounds L p) (hq : InBounds L q)
    (h : ptrtoint L 64 p = ptrtoint L 64 q) : p = q := by
  replace h : (L.base (blockOf p) + ofsOf p : Nat) = L.base (blockOf q) + ofsOf q :=
    (ptrtoint_64 hp).symm.trans (h.trans (ptrtoint_64 hq))
  have hb : blockOf p = blockOf q := by
    refine Decidable.byContradiction fun ne => ?_
    have := L.apart _ _ hp.1 hq.1 ne
    have := hp.2
    have := hq.2
    omega
  rw [hb] at h
  have ho : ofsOf p = ofsOf q := Nat.add_left_cancel h
  calc p = 2 ^ 64 * blockOf p + ofsOf p := (Nat.div_add_mod p (2 ^ 64)).symm
    _ = 2 ^ 64 * blockOf q + ofsOf q := by rw [hb, ho]
    _ = q := Nat.div_add_mod q (2 ^ 64)

/-- A narrow cast is the truncation of the 64-bit one. -/
theorem ptrtoint_narrow (L : Layout) {w : Nat} (hw : w ≤ 64) (p : Word) :
    ptrtoint L w p = maskU w (ptrtoint L 64 p) :=
  (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)).symm

end Klean.Llvm.PointerCast
