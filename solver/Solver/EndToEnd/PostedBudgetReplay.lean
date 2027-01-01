import Solver.EndToEnd.PostedBudget

/-! Recover consumed status samples from independently drained captures. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Project candidate status bytes while retaining all attempt boundaries.
Even an empty attempt contributes one batch. -/
def recovered (runs : List (List Trace)) : List (List UInt8) :=
  runs.map fun chunks => chunks.flatMap (List.filterMap sample)

/-- Combining chunks within an attempt preserves the final cursor check. -/
private theorem regroup (bs : List UInt8) (runs : List (List Trace)) :
    PostedRetry.retry c i d bs (runs.map fun chunks => [chunks.flatten]) =
      PostedRetry.retry c i d bs runs := by
  induction runs generalizing bs with
  | nil => rfl
  | cons chunks more ih =>
    simp only [PostedRetry.retry, List.map_cons, List.foldlM_cons,
      PostedOutput.Stream.checkChunks_eq, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact congrArg (Option.bind _) (funext ih)

/-- Regenerating from the recovered polls must reproduce each attempt in
full, including the silent completions. Matching only the concatenation
would allow a request and its completion to straddle two retries. -/
theorem retry_iff (bs rest : List UInt8) (runs : List (List Trace)) :
    PostedRetry.retry c i d bs runs = some rest ↔
      attempts c i d bs (recovered runs) = runs.map (fun chunks => [chunks.flatten]) ∧
      bs.drop ((recovered runs).flatten.countP c.ready) = rest := by
  constructor
  · intro accepted
    induction runs generalizing bs with
    | nil =>
      change some bs = some rest at accepted
      exact ⟨rfl, Option.some.inj accepted⟩
    | cons chunks more ih =>
      rw [PostedRetry.retry, List.foldlM_cons] at accepted
      obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨replay, rfl⟩ :=
        (PostedOutput.Stream.checkChunks_iff c i d bs mid chunks).mp first
      obtain ⟨tail, dropped⟩ := ih _ later
      simp only [recovered, List.map_cons, attempts, PostedOutput.replay_sound c i d replay,
        List.flatten_cons, List.countP_append, ← List.drop_drop]
      exact ⟨congrArg (List.cons _) tail, dropped⟩
  · rintro ⟨regen, rfl⟩
    rw [← regroup, ← regen, retry]

/-- Unlike offered budgets, recovered batches contain no unused ready
samples. Each ready sample in an accepted capture sent exactly one byte. -/
theorem recovered_count {sender : UserCopy.Window} {r : UserCopy.Result}
    {runs : List (List Trace)} {rest : List UInt8}
    (accepted : PostedRetry.check c i d sender r runs = some rest) :
    (observe c i d runs.flatten.flatten).length = (recovered runs).flatten.countP c.ready := by
  obtain ⟨_, bs, read, replay, _⟩ := (CopyReplay.check_iff c i d sender r runs.flatten rest).mp
    (PostedRetry.flatten c i d accepted)
  rw [PolledCopy.replay, CopyOut.withPayload, read] at replay
  change PolledOutput.replay c i d bs _ = some _ at replay
  rw [← PostedOutput.observe_filter, ready_count replay]
  rw [← List.flatMap_id', List.flatMap_assoc]
  rfl

/-- The original capture executes from the copied RAM. Full output requires
a fault-free copy as well as enough captured ready polls. The observation
ends at the drained device bank. -/
theorem execute_recovered {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {runs : List (List Trace)} {rest : List UInt8}
    (accepted : PostedRetry.check c i d sender (UserCopy.run q s.memory n) runs = some rest)
    (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let seen := observe c i d runs.flatten.flatten
    let budget := (recovered runs).flatten.countP c.ready
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    attempts c i d (seen ++ rest) (recovered runs) = runs.map (fun chunks => [chunks.flatten]) ∧
    seen.length = budget ∧ budget + rest.length = r.done ∧
    (seen.length = n ↔ r.fault = none ∧ n ≤ budget) ∧
    ∃ t, PostedRetry.Drained c i d z runs t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z runs.flatten.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) := by
  intro r seen budget
  obtain ⟨ok, path, src, len, run⟩ :=
    PostedRetry.execute c i d valid s safe sender alias accepted z same empty
  have count : seen.length = budget := recovered_count c i d accepted
  obtain ⟨bs, read, size, payload⟩ := CopyOut.payload sender (PostedRetry.retry c i d) ok alias
  obtain rfl := Option.some.inj (read.symm.trans src)
  rw [PostedRetry.check, payload] at accepted
  have regen := ((retry_iff c i d _ _ _).mp accepted).1
  refine ⟨ok, path, src, regen, count, by rw [← count]; exact len, ?_, run⟩
  have full := complete_iff c i d ok size (recovered runs)
  rw [regen] at full
  simpa only [seen, List.flatten_flatten, List.map_map, Function.comp_def,
    List.flatten_cons, List.flatten_nil, List.append_nil] using full

end Solver.EndToEnd.PostedBudget
