import Solver.EndToEnd.PolledCopy
import Solver.EndToEnd.PostedRetry

/-! Finite polling schedules for independently drained retries. A batch
offers status samples. Polling stops as soon as the payload runs out. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Give each attempt the bytes left by earlier batches. -/
def attempts (bs : List UInt8) : List (List UInt8) → List (List Trace)
  | [] => []
  | vs :: more =>
    [schedule c i d true (trace c i d vs bs)] ::
      attempts (bs.drop (vs.countP c.ready)) more

/-- Attempt boundaries change neither the requests nor their completions. -/
theorem flatten (bs : List UInt8) (batches : List (List UInt8)) :
    (attempts c i d bs batches).flatten.flatten =
      schedule c i d true (trace c i d batches.flatten bs) := by
  induction batches generalizing bs with
  | nil => rfl
  | cons vs more ih =>
    simp only [attempts, List.flatten_cons, List.flatten_append, List.flatten_nil,
      List.append_nil, ih, trace_split, schedule, ite_true, List.flatMap_append]

private theorem check_batch (vs bs : List UInt8) :
    PostedOutput.Stream.checkChunks c i d bs [schedule c i d true (trace c i d vs bs)] =
      some (bs.drop (vs.countP c.ready)) := by
  rw [PostedOutput.Stream.checkChunks_eq, List.flatten_cons, List.flatten_nil, List.append_nil,
    PostedOutput.Stream.check_iff]
  simp only [PostedOutput.replay, PostedOutput.visible, ite_true]
  exact (PolledOutput.Stream.check_iff c i d _ _ _).mp
    (PolledOutput.Stream.check_trace c i d vs bs)

/-- Count offered ready samples, even if the last batch had unused samples. -/
theorem retry (bs : List UInt8) (batches : List (List UInt8)) :
    PostedRetry.retry c i d bs (attempts c i d bs batches) =
      some (bs.drop (batches.flatten.countP c.ready)) := by
  induction batches generalizing bs with
  | nil => rfl
  | cons vs more ih =>
    rw [PostedRetry.retry, attempts, List.foldlM_cons, check_batch, List.flatten_cons,
      List.countP_append, ← List.drop_drop]
    exact ih _

/-- Draining the copied payload can still fall short of the request.
Full output requires both a fault-free copy and sufficient readiness. -/
theorem complete_iff {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat}
    {r : UserCopy.Result} (ok : UserCopy.Exact q m n r)
    {bs : List UInt8} (len : bs.length = r.done) (batches : List (List UInt8)) :
    (observe c i d (attempts c i d bs batches).flatten.flatten).length = n ↔
      r.fault = none ∧ n ≤ batches.flatten.countP c.ready := by
  rw [flatten, PostedOutput.observed_schedule, List.length_take, len]
  have status := ok.status
  cases h : r.fault <;> simp [h] at status ⊢ <;> omega

/-- Construct a replay from finite poll batches without assuming a successful
capture. The device starts with the RAM left by the physical copy and drains
after each batch. This makes no claim about later external transmission. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    (batches : List (List UInt8)) (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let budget := batches.flatten.countP c.ready
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    ∃ bs, CopyOut.source q s.memory r.done = some bs ∧ bs.length = r.done ∧
      let runs := attempts c i d bs batches
      let tr := runs.flatten.flatten
      let seen := observe c i d tr
      PostedRetry.check c i d sender r runs = some (bs.drop budget) ∧
      seen = bs.take budget ∧
      (seen.length = n ↔ r.fault = none ∧ n ≤ budget) ∧
      ∃ t, PostedRetry.Drained c i d z runs t ∧
        Steps (DMA.machine p (c.registerBank true).spec) z tr t ∧
        t.bus d = [] ∧ t.memory = r.ram ∧
        t.devices d = seen.foldl (applyByte c) (z.devices d) := by
  intro r budget
  have ok := UserCopy.exact_copy q s.memory n safe
  obtain ⟨bs, src, len, _⟩ := PolledCopy.payload c i d sender ok alias
  have checked : PostedRetry.check c i d sender r (attempts c i d bs batches) =
      some (bs.drop budget) := by
    rw [PostedRetry.check, CopyOut.buffered_prefix ok alias, src]
    exact retry c i d bs batches
  obtain ⟨_, path, _, _, run⟩ := PostedRetry.execute c i d valid s safe sender alias checked z same empty
  exact ⟨ok, path, bs, src, len, checked, by rw [flatten, PostedOutput.observed_schedule],
    complete_iff c i d ok len batches, run⟩

end Solver.EndToEnd.PostedBudget
