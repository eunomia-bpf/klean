import Solver.EndToEnd.PostedBudget

/-! Exact DMA step counts for finite posted polling schedules. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

variable (c : Config)

/-- Stop at the first poll that exhausts the payload, or at the end of the
offered samples if they cannot transfer every byte. -/
def polls : List UInt8 → Nat → Nat
  | [], _ | _, 0 => 0
  | v :: vs, n + 1 => polls vs (if c.ready v then n else n + 1) + 1

/-- A prefix covers all actual reads exactly when it contains every offered
sample or has enough ready samples to drain the payload. -/
theorem polls_le_iff (vs : List UInt8) (n k : Nat) :
    polls c vs n ≤ k ↔ vs.length ≤ k ∨ n ≤ (vs.take k).countP c.ready := by
  induction vs generalizing n k with
  | nil => simp [polls]
  | cons v vs ih =>
    cases n with
    | zero => simp [polls]
    | succ n =>
      cases k with
      | zero => simp [polls]
      | succ k =>
        cases h : c.ready v <;> simp [polls, h, ih]

/-- When the payload can drain, the poll count is the least sufficient
prefix length. This includes the empty payload. -/
theorem polls_minimal (vs : List UInt8) (n : Nat) (enough : n ≤ vs.countP c.ready) (k : Nat) :
    polls c vs n ≤ k ↔ n ≤ (vs.take k).countP c.ready := by
  rw [polls_le_iff]
  refine ⟨fun h => h.elim (fun all => ?_) id, Or.inr⟩
  rwa [List.take_of_length_le all]

/-- Even a final run of busy samples must be read if bytes remain unsent. -/
theorem polls_exhausted (vs : List UInt8) (n : Nat) (short : vs.countP c.ready < n) :
    polls c vs n = vs.length := by
  apply Nat.le_antisymm ((polls_le_iff c vs n _).mpr (.inl (Nat.le_refl _)))
  refine ((polls_le_iff c vs n _).mp (Nat.le_refl _)).resolve_right ?_
  intro enough
  rw [← List.take_append_drop (polls c vs n) vs, List.countP_append] at short
  omega

variable (i : CpuId) (d : DeviceId)

private theorem cost (vs bs : List UInt8) :
    (trace c i d vs bs).filterMap sample = vs.take (polls c vs bs.length) ∧
    (schedule c i d true (trace c i d vs bs)).length =
      polls c vs bs.length + 2 * min (vs.countP c.ready) bs.length := by
  have noRead (b : UInt8) : sample (.vis ((send c b).event i d)) = none := by
    rcases c with ⟨_ | _, _⟩ <;> rfl
  induction vs generalizing bs with
  | nil => simp [trace, polls, schedule]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace, polls, schedule]
    | cons b bs =>
      cases h : c.ready v with
      | false =>
        specialize ih (b :: bs)
        simp [trace, polls, h, sample_poll, schedule, output_poll] at ih ⊢
        exact ⟨ih.1, by omega⟩
      | true =>
        specialize ih bs
        simp [trace, polls, h, sample_poll, noRead, schedule, output_poll, output_send] at ih ⊢
        exact ⟨ih.1, by omega⟩

/-- The existing capture checker recovers exactly the polls charged to the
trace. Each emitted byte adds a request and its silent completion. -/
theorem replay_cost (bs : List UInt8) (batches : List (List UInt8)) :
    let tr := (attempts c i d bs batches).flatten.flatten
    let vs := batches.flatten
    let reads := polls c vs bs.length
    PostedOutput.replay c i d bs tr = some (vs.take reads) ∧
      tr.length = reads + 2 * min (vs.countP c.ready) bs.length := by
  intro tr vs reads
  unfold tr
  rw [flatten]
  obtain ⟨samples, steps⟩ := cost c i d vs bs
  refine ⟨?_, steps⟩
  obtain ⟨used, checked, _⟩ := PostedOutput.replay_generated c i d vs bs
  suffices used = vs.take reads from checked.trans (congrArg some this)
  simp only [PostedOutput.replay, PostedOutput.visible, ite_true, replay, samples] at checked
  split at checked
  · exact (Option.some.inj checked).symm
  · contradiction

/-- Count both physical copy steps and posted DMA steps for one execution.
A fault limits the payload to the bytes actually copied. Only the emitted
prefix incurs write and completion steps. -/
theorem execute_cost {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    (batches : List (List UInt8)) (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let vs := batches.flatten
    let reads := polls c vs r.done
    let sent := min (vs.countP c.ready) r.done
    ∃ path bs t, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done ∧
      CopyOut.source q s.memory r.done = some bs ∧ bs.length = r.done ∧
      let runs := attempts c i d bs batches
      let tr := runs.flatten.flatten
      PostedRetry.Drained c i d z runs t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z tr t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      PostedOutput.replay c i d bs tr = some (vs.take reads) ∧
      (observe c i d tr).length = sent ∧ tr.length = reads + 2 * sent := by
  intro r vs reads sent
  obtain ⟨_, ⟨path, copy, size⟩, bs, src, len, _, seen, _, t, drained, dma, clear, ram, _⟩ :=
    execute c i d valid s safe sender alias batches z same empty
  obtain ⟨checked, steps⟩ := replay_cost c i d bs batches
  rw [len] at checked steps
  exact ⟨path, bs, t, copy, size, src, len, drained, dma, clear, ram, checked,
    by rw [seen, List.length_take, len], steps⟩

end Solver.EndToEnd.PostedBudget
