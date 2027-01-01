import Solver.Machine.Device.ReadyPrefix

open Solver.Core Solver.Machine Solver.Machine.PolledOutput

namespace ReadyPrefixTest

def cfg (mask : UInt8) : Config := ⟨.mmio 0x12 0x21, mask⟩

-- Mask 4 accepts exactly the values with bit 2 set; mask 12 additionally
-- accepts bit 3, so every mask-4 sample is accepted by mask 12.
example : ReadyMono (cfg 4) (cfg 12) := by
  intro v h
  unfold Config.ready at h ⊢
  simp only [cfg] at h ⊢
  rw [bne_iff_ne] at h ⊢
  have hnat : ∀ n : Nat, n < 256 → (n &&& 4) ≠ 0 → (n &&& 12) ≠ 0 := by
    decide +kernel
  have h4 : v.toNat &&& 4 ≠ 0 := by
    intro hz; apply h
    exact UInt8.toNat_inj.1 (by simp [UInt8.toNat_and, hz])
  intro hz
  apply hnat v.toNat v.toBitVec.isLt h4
  have hh := congrArg UInt8.toNat hz
  simp only [UInt8.toNat_and] at hh
  exact hh
example : ReadyMono (cfg 4) (cfg 4) := fun _ hv => hv

-- Strict growth: status 8 is accepted only by mask 12.
example :
    (observe (cfg 4) 2 7 (trace (cfg 4) 2 7 [8, 4] [9, 10])).IsPrefix
        (observe (cfg 12) 2 7 (trace (cfg 12) 2 7 [8, 4] [9, 10])) ∧
      (observe (cfg 4) 2 7 (trace (cfg 4) 2 7 [8, 4] [9, 10])).length <
        (observe (cfg 12) 2 7 (trace (cfg 12) 2 7 [8, 4] [9, 10])).length ∧
      observe (cfg 4) 2 7 (trace (cfg 4) 2 7 [8, 4] [9, 10]) = [9] ∧
      observe (cfg 12) 2 7 (trace (cfg 12) 2 7 [8, 4] [9, 10]) = [9, 10] := by
  have hmono : ReadyMono (cfg 4) (cfg 12) := by
    intro v h
    unfold Config.ready at h ⊢
    simp only [cfg] at h ⊢
    rw [bne_iff_ne] at h ⊢
    have hnat : ∀ n : Nat, n < 256 → (n &&& 4) ≠ 0 → (n &&& 12) ≠ 0 := by
      decide +kernel
    have h4 : v.toNat &&& 4 ≠ 0 := by
      intro hz; apply h
      exact UInt8.toNat_inj.1 (by simp [UInt8.toNat_and, hz])
    intro hz
    apply hnat v.toNat v.toBitVec.isLt h4
    have hh := congrArg UInt8.toNat hz
    simp only [UInt8.toNat_and] at hh
    exact hh
  refine ⟨observed_prefix (cfg 4) (cfg 12) 2 7 hmono, ?_, ?_, ?_⟩
  · exact (observed_strict (cfg 4) (cfg 12) 2 7 (by decide) (by decide)).2
  · decide +kernel
  · decide +kernel

-- Saturation: the payload is exhausted by the narrower configuration.
example :
    observe (cfg 4) 2 7 (trace (cfg 4) 2 7 [4, 4, 4] [9, 10]) =
      observe (cfg 12) 2 7 (trace (cfg 12) 2 7 [4, 4, 4] [9, 10]) ∧
    observe (cfg 12) 2 7 (trace (cfg 12) 2 7 [4, 4, 4] [9, 10]) = [9, 10] := by
  refine ⟨observed_saturated (cfg 4) (cfg 12) 2 7 ?_ (by decide), ?_⟩
  · intro v h
    unfold Config.ready at h ⊢
    simp only [cfg] at h ⊢
    rw [bne_iff_ne] at h ⊢
    have hnat : ∀ n : Nat, n < 256 → (n &&& 4) ≠ 0 → (n &&& 12) ≠ 0 := by
      decide +kernel
    have h4 : v.toNat &&& 4 ≠ 0 := by
      intro hz; apply h
      exact UInt8.toNat_inj.1 (by simp [UInt8.toNat_and, hz])
    intro hz
    apply hnat v.toNat v.toBitVec.isLt h4
    have hh := congrArg UInt8.toNat hz
    simp only [UInt8.toNat_and] at hh
    exact hh
  · decide +kernel

end ReadyPrefixTest
