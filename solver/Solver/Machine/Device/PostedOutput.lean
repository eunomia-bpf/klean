import Solver.Machine.Device.PolledOutput

/-! Posted byte output with one silent bus completion per accepted write.
The execution witnesses a possible schedule, without assuming fairness or
physical transmission by the external device. -/
namespace Solver.Machine.PostedOutput
open Solver.Core PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Removing the bus completions recovers every request, including busy reads. -/
theorem visible (vs bs : List UInt8) :
    (schedule c i d true (trace c i d vs bs)).filter (· != .tau) = trace c i d vs bs := by
  induction vs generalizing bs with
  | nil => simp [trace, schedule]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace, schedule]
    | cons b bs =>
      cases h : c.ready v <;> simp [trace, h, schedule, output_poll, output_send] at ih ⊢ <;> apply ih

/-- Silent completions do not change the stream of observed data bytes. -/
theorem observed_schedule (vs bs : List UInt8) :
    observe c i d (schedule c i d true (trace c i d vs bs)) =
      bs.take (vs.countP c.ready) := by
  have erase (tr : Trace) : observe c i d tr = observe c i d (tr.filter (· != .tau)) := by
    have silent : output c i d .tau = none := by rcases c with ⟨_ | _, _⟩ <;> rfl
    unfold observe
    induction tr with
    | nil => rfl
    | cons l ls ih => cases l <;> simp [List.filterMap_cons, silent, ih]
  have bytes := erase (schedule c i d true (trace c i d vs bs))
  rw [visible, observed] at bytes
  exact bytes

/-- One device state throughout. The visible bytes determine the final bank,
and the queue is empty even if the final sample was ready. -/
theorem execute {p : Platform} (ok : c.valid = true) (vs bs : List UInt8)
    (s : DMA.State p (c.registerBank true).spec) (empty : s.bus d = []) :
    ∃ tr t, Steps (DMA.machine p (c.registerBank true).spec) s tr t ∧
      tr.filter (· != .tau) = trace c i d vs bs ∧
      observe c i d tr = bs.take (vs.countP c.ready) ∧
      t.bus d = [] ∧ t.memory = s.memory ∧
      t.devices d = (observe c i d tr).foldl (applyByte c) (s.devices d) := by
  obtain ⟨t, run, done, mem, bank⟩ := execute_schedule c i d true ok vs bs s empty
  have bytes := observed_schedule c i d vs bs
  exact ⟨_, t, run, visible c i d vs bs, bytes, done, mem, by rw [bytes]; exact bank⟩

end Solver.Machine.PostedOutput
