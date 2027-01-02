import X86.Semantics

/-! Canonicality of the addresses an x86-64 instruction fetch occupies.

A flat byte store can be read at any 64-bit address, but the processor faults
on a fetch from a noncanonical one. Checkers over linked images use these
predicates to admit only fetches that can happen. -/
namespace Solver.Isa.FetchSpan
open X86

/-- The first and last byte of a nonempty fetch are canonical. The address
after the last byte is not part of the fetch. -/
def occupied (pc len : Nat) : Bool :=
  canonical (BitVec.ofNat 64 pc) && canonical (BitVec.ofNat 64 (pc + len - 1))

private theorem canonical_ofNat (n : Nat) : canonical (BitVec.ofNat 64 n) = true ↔
    n % 2 ^ 64 < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ n % 2 ^ 64 := by
  simp only [canonical, Bool.or_eq_true, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (0 : BitVec 64).toNat = 0 from rfl,
    show (0x1FFFF : BitVec 64).toNat = 131071 from rfl]
  omega

/-- Checking the two ends covers every byte, because a fetch of at most
`2 ^ 47` bytes cannot step over the noncanonical range. -/
theorem occupied_byte {pc len k : Nat} (ok : occupied pc len = true) (short : len ≤ 2 ^ 47)
    (inside : k < len) : canonical (BitVec.ofNat 64 (pc + k)) = true := by
  simp only [occupied, Bool.and_eq_true, canonical_ofNat] at ok ⊢
  omega

end Solver.Isa.FetchSpan
