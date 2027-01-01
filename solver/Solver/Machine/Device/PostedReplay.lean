import Solver.Machine.Device.PolledReplay
import Solver.Machine.Device.PostedOutput

/-! Replay captures of posted byte writes drained immediately after each request.
Silent completions are part of the input and must occur in the recorded order. -/
namespace Solver.Machine.PostedOutput
open Solver.Core PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Check completion placement against the visible requests, then check those
requests against the payload. Return only samples consumed before exhaustion. -/
def replay (bs : List UInt8) (tr : Trace) : Option (List UInt8) :=
  let requests := tr.filter (· != .tau)
  if schedule c i d true requests = tr then PolledOutput.replay c i d bs requests
  else none

theorem replay_sound {bs vs : List UInt8} {tr : Trace}
    (accepted : replay c i d bs tr = some vs) :
    schedule c i d true (trace c i d vs bs) = tr := by
  simp only [replay] at accepted
  split at accepted
  · rw [PolledOutput.replay_sound c i d accepted]
    assumption
  · contradiction

/-- Even if several schedules generate the capture, the returned samples
are a prefix of every such schedule. -/
theorem replay_generated (vs bs : List UInt8) :
    ∃ used, replay c i d bs (schedule c i d true (trace c i d vs bs)) = some used ∧
      used <+: vs := by
  simp only [replay, visible, ite_true]
  exact PolledOutput.replay_generated c i d vs bs

theorem replay_iff (bs : List UInt8) (tr : Trace) :
    (∃ vs, replay c i d bs tr = some vs) ↔
      ∃ vs, schedule c i d true (trace c i d vs bs) = tr := by
  constructor
  · rintro ⟨vs, accepted⟩
    exact ⟨vs, replay_sound c i d accepted⟩
  · rintro ⟨vs, rfl⟩
    obtain ⟨used, accepted, _⟩ := replay_generated c i d vs bs
    exact ⟨used, accepted⟩

/-- Execute the original capture, including the final flush. The observed
prefix determines the final bank even when payload bytes are still pending. -/
theorem replay_execute {p : Platform} (ok : c.valid = true)
    {bs vs : List UInt8} {tr : Trace} (accepted : replay c i d bs tr = some vs)
    (s : DMA.State p (c.registerBank true).spec) (empty : s.bus d = []) :
    observe c i d tr = bs.take (vs.countP c.ready) ∧
      ∃ t, Steps (DMA.machine p (c.registerBank true).spec) s tr t ∧
        t.bus d = [] ∧ t.memory = s.memory ∧
        t.devices d = (observe c i d tr).foldl (applyByte c) (s.devices d) := by
  rw [← replay_sound c i d accepted, observed_schedule]
  exact ⟨rfl, execute_schedule c i d true ok vs bs s empty⟩

end Solver.Machine.PostedOutput
