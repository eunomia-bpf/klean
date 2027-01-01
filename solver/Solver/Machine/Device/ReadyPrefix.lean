import Solver.Machine.Device.PolledOutput

/-! Prefix relation between observed outputs of two polled configurations
whose acceptance predicates are ordered. Only output bytes are compared;
no prefix relation on bus requests is asserted. -/
namespace Solver.Machine.Device.ReadyPrefix

open Solver.Core Solver.Machine.PolledOutput

/-- Counting accepted samples is monotone in the acceptance predicate. -/
theorem countP_mono {p q : UInt8 → Bool} (h : ∀ v, p v = true → q v = true)
    (vs : List UInt8) : vs.countP p ≤ vs.countP q := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.countP_cons]
    cases hp : p v <;> cases hq : q v <;> simp_all <;> omega

/-- Every sample accepted by the first configuration is accepted by the
second, so the first observed output is a prefix of the second for the
same status list and payload. -/
theorem observed_prefix (a b : Config) (i : CpuId) (d : DeviceId)
    (h : ∀ v, a.ready v = true → b.ready v = true) (vs bs : List UInt8) :
    (observe a i d (trace a i d vs bs)).IsPrefix (observe b i d (trace b i d vs bs)) := by
  rw [PolledOutput.observed, PolledOutput.observed]
  exact List.take_prefix_take_left (countP_mono h vs)

end Solver.Machine.Device.ReadyPrefix
