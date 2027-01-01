import Solver.Machine.Device.PolledOutput

/-! Readiness-monotone prefixes of polled output.

When every status sample accepted by one configuration is also accepted by
another, the first configuration emits a prefix of the second for the same
status list and payload. Only observed output bytes are compared; no claim
is made about the underlying bus traces, which still differ in polling
behaviour. -/
namespace Solver.Machine.PolledOutput
open Solver.Core

variable (c₁ c₂ : Config) (i : CpuId) (d : DeviceId)

theorem ready_mono_countP {vs : List UInt8}
    (h : ∀ v : UInt8, c₁.ready v = true → c₂.ready v = true) :
    vs.countP c₁.ready ≤ vs.countP c₂.ready := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.countP_cons]
    by_cases h₁ : c₁.ready v = true
    · have h₂ : c₂.ready v = true := h v h₁
      rw [ite_eq_left h₁, ite_eq_left h₂]; exact Nat.add_le_add_right ih 1
    · rw [ite_eq_right h₁]; simp only [Nat.add_zero]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Acceptance by `c₁` implies acceptance by `c₂`. -/
def ReadyMono (c₁ c₂ : Config) : Prop :=
  ∀ v : UInt8, c₁.ready v = true → c₂.ready v = true

theorem observed_prefix {vs bs : List UInt8} (h : ReadyMono c₁ c₂) :
    (observe c₁ i d (trace c₁ i d vs bs)).IsPrefix
      (observe c₂ i d (trace c₂ i d vs bs)) := by
  rw [observed c₁ i d vs bs, observed c₂ i d vs bs]
  have hle := ready_mono_countP c₁ c₂ h (vs := vs)
  refine ⟨List.take (vs.countP c₂.ready - vs.countP c₁.ready)
    (bs.drop (vs.countP c₁.ready)), ?_⟩
  rw [← List.take_add (i := vs.countP c₁.ready)
    (j := vs.countP c₂.ready - vs.countP c₁.ready) (l := bs), Nat.add_sub_cancel' hle]

/-- When the payload fits within the first configuration's ready count,
both configurations emit the whole payload, so the prefix saturates. -/
theorem observed_saturated {vs bs : List UInt8} (h : ReadyMono c₁ c₂)
    (hlen : bs.length ≤ vs.countP c₁.ready) :
    observe c₁ i d (trace c₁ i d vs bs) =
      observe c₂ i d (trace c₂ i d vs bs) := by
  rw [complete c₁ i d vs bs hlen]
  exact (complete c₂ i d vs bs (Nat.le_trans hlen (ready_mono_countP c₁ c₂ h (vs := vs)))).symm

/-- If the first count is strictly below the second and the payload is
longer than the first count, the first output is a proper prefix. -/
theorem observed_strict {vs bs : List UInt8}
    (hle : vs.countP c₁.ready < vs.countP c₂.ready)
    (hlen : vs.countP c₁.ready < bs.length) :
    (observe c₁ i d (trace c₁ i d vs bs)).IsPrefix
        (observe c₂ i d (trace c₂ i d vs bs)) ∧
      (observe c₁ i d (trace c₁ i d vs bs)).length <
        (observe c₂ i d (trace c₂ i d vs bs)).length := by
  rw [observed c₁ i d vs bs, observed c₂ i d vs bs]
  refine ⟨?_, ?_⟩
  · refine ⟨List.take (vs.countP c₂.ready - vs.countP c₁.ready)
        (bs.drop (vs.countP c₁.ready)), ?_⟩
    rw [← List.take_add (i := vs.countP c₁.ready)
      (j := vs.countP c₂.ready - vs.countP c₁.ready) (l := bs),
      Nat.add_sub_cancel' (Nat.le_of_lt hle)]
  · rw [List.length_take, List.length_take, Nat.min_eq_left
      (Nat.le_of_lt hlen)]
    have hboth : vs.countP c₁.ready < vs.countP c₂.ready ∧
        vs.countP c₁.ready < bs.length := ⟨hle, hlen⟩
    exact Nat.lt_min.mpr hboth

end Solver.Machine.PolledOutput
