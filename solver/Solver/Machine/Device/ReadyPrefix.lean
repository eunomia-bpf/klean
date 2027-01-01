import Solver.Machine.Device.PolledOutput

/-! Prefix monotonicity when the readiness predicate only widens.
Only output bytes are compared; no relation between bus requests is claimed. -/
namespace Solver.Machine.PolledOutput.ReadyPrefix
open Solver.Core Solver.Machine.PolledOutput

variable {c₁ c₂ : Config} {i : CpuId} {d : DeviceId} {vs bs : List UInt8}

/-- Every sample accepted by the first config is accepted by the second. -/
def ReadyLe (c₁ c₂ : Config) : Prop := ∀ v, c₁.ready v = true → c₂.ready v = true

theorem countP_le_of_ready_le (hle : ReadyLe c₁ c₂) :
    vs.countP c₁.ready ≤ vs.countP c₂.ready :=
  List.countP_mono_left fun v _ h => hle v h

theorem observed_prefix (hle : ReadyLe c₁ c₂) :
    observe c₁ i d (trace c₁ i d vs bs) <+:
      observe c₂ i d (trace c₂ i d vs bs) := by
  rw [observed, observed]
  exact List.take_prefix_take_left (countP_le_of_ready_le hle)

/-- Strict growth once the narrower predicate has not exhausted the payload
but the wider one accepts at least one more sample. -/
theorem observed_strict (hle : ReadyLe c₁ c₂)
    (hlt : vs.countP c₁.ready < vs.countP c₂.ready)
    (notSat : vs.countP c₁.ready < bs.length) :
    (observe c₁ i d (trace c₁ i d vs bs)).length <
      (observe c₂ i d (trace c₂ i d vs bs)).length ∧
    observe c₁ i d (trace c₁ i d vs bs) <+:
      observe c₂ i d (trace c₂ i d vs bs) := by
  refine ⟨?_, observed_prefix hle⟩
  rw [observed, observed, List.length_take, List.length_take]
  omega

/-- Saturation: when the narrower predicate already drains the payload,
its observed output is the whole payload, hence a prefix of the wider one. -/
theorem observed_saturated_prefix (hle : ReadyLe c₁ c₂)
    (sat : bs.length ≤ vs.countP c₁.ready) :
    observe c₁ i d (trace c₁ i d vs bs) = bs ∧
    observe c₁ i d (trace c₁ i d vs bs) <+:
      observe c₂ i d (trace c₂ i d vs bs) := by
  have h := complete c₁ i d vs bs sat
  exact ⟨h, h ▸ observed_prefix hle⟩

theorem observed_saturated (sat : bs.length ≤ vs.countP c₁.ready) :
    observe c₁ i d (trace c₁ i d vs bs) = bs :=
  complete c₁ i d vs bs sat

end Solver.Machine.PolledOutput.ReadyPrefix
