import Solver.Machine.Device.ReadyPrefix

open Solver.Core Solver.Machine Solver.Machine.PolledOutput
      Solver.Machine.Device.ReadyPrefix

namespace ReadyPrefixTest

def dataAddr : UInt64 := 0x100000012
def statusAddr : UInt64 := 0x200000012
def narrow : Config := ⟨.mmio dataAddr statusAddr, 4⟩
def wide : Config := ⟨.mmio dataAddr statusAddr, 5⟩

set_option maxRecDepth 4096 in
theorem mask4_le_5 : ∀ n < 256, (n &&& 4 ≠ 0) → (n &&& 5 ≠ 0) := by decide

theorem and4_implies_and5 (v : UInt8) (h : (v &&& 4) ≠ 0) : (v &&& 5) ≠ 0 := by
  have hn : v.toNat < 256 := UInt8.toNat_lt v
  have conv : ∀ a : UInt8, (a &&& 4).toNat = a.toNat &&& 4 := by
    intro a; have h2 := UInt8.toNat_and a 4
    simp only [UInt8.toNat_ofNat] at h2; exact h2
  have conv5 : ∀ a : UInt8, (a &&& 5).toNat = a.toNat &&& 5 := by
    intro a; have h2 := UInt8.toNat_and a 5
    simp only [UInt8.toNat_ofNat] at h2; exact h2
  have h4 : v.toNat &&& 4 ≠ 0 := by
    have : (v &&& 4).toNat ≠ 0 := fun hc => h (UInt8.toNat_inj.mp hc)
    rwa [conv] at this
  have h5 : v.toNat &&& 5 ≠ 0 := mask4_le_5 _ hn h4
  have : (v &&& 5).toNat ≠ 0 := by rwa [conv5]
  exact fun hc => this (by simp [hc])

-- Mask 4 accepts only samples mask 5 accepts.
example : ∀ v : UInt8, narrow.ready v = true → wide.ready v = true := by
  intro v h
  simp only [Config.ready, narrow, wide] at h ⊢
  exact by simpa using and4_implies_and5 v (by simpa using h)

-- Concrete outputs: the extra sample 1 is accepted only by the wide mask.
example : observe narrow 2 7 (trace narrow 2 7 [4, 1] [7, 8]) = [7] ∧
    observe wide 2 7 (trace wide 2 7 [4, 1] [7, 8]) = [7, 8] := by decide +kernel

-- Strict growth: the narrow output is a proper prefix of the wide output.
example : (observe narrow 2 7 (trace narrow 2 7 [4, 1] [7, 8])).IsPrefix
      (observe wide 2 7 (trace wide 2 7 [4, 1] [7, 8])) ∧
    (observe narrow 2 7 (trace narrow 2 7 [4, 1] [7, 8])).length <
      (observe wide 2 7 (trace wide 2 7 [4, 1] [7, 8])).length := by decide +kernel

-- The general theorem applied to the concrete pair.
example : (observe narrow 2 7 (trace narrow 2 7 [4, 1] [7, 8])).IsPrefix
      (observe wide 2 7 (trace wide 2 7 [4, 1] [7, 8])) :=
  observed_prefix narrow wide 2 7 (by
    intro v h
    simp only [Config.ready, narrow, wide] at h ⊢
    exact by simpa using and4_implies_and5 v (by simpa using h)) _ _

-- Saturation: more ready samples than payload bytes yields the whole payload,
-- for both configurations, so the prefix relation collapses to equality.
example : observe narrow 2 7 (trace narrow 2 7 [4, 4, 4] [9]) = [9] ∧
    observe wide 2 7 (trace wide 2 7 [4, 4, 4] [9]) = [9] ∧
    (observe narrow 2 7 (trace narrow 2 7 [4, 4, 4] [9])).length =
      (observe wide 2 7 (trace wide 2 7 [4, 4, 4] [9])).length := by decide +kernel

-- Empty payload: both outputs are empty.
example : observe narrow 2 7 (trace narrow 2 7 [4] []) = [] ∧
    observe wide 2 7 (trace wide 2 7 [4] []) = [] := by decide +kernel

end ReadyPrefixTest
