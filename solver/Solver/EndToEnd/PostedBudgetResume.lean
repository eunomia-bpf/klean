import Solver.EndToEnd.PostedBudget

/-! Pause a finite polling schedule at a drained batch boundary. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- The next batch starts with the suffix left by earlier ready polls. -/
theorem attempts_append (bs : List UInt8) (xs ys : List (List UInt8)) :
    attempts c i d bs (xs ++ ys) = attempts c i d bs xs ++
      attempts c i d (bs.drop (xs.flatten.countP c.ready)) ys := by
  induction xs generalizing bs with
  | nil => rfl
  | cons vs more ih =>
    simp only [List.cons_append, attempts, ih, List.flatten_cons, List.countP_append,
      List.drop_drop]

variable {p : Platform} {z t : DMA.State p (c.registerBank true).spec}

private theorem cut (xs ys : List (List Trace))
    (run : PostedRetry.Drained c i d z (xs ++ ys) t) :
    ∃ u, PostedRetry.Drained c i d z xs u ∧ PostedRetry.Drained c i d u ys t := by
  induction xs generalizing z with
  | nil => exact ⟨z, rfl, run⟩
  | cons chunks more ih =>
    rw [List.cons_append, PostedRetry.Drained] at run
    obtain ⟨v, steps, empty, ram, bank, tail⟩ := run
    obtain ⟨u, left, right⟩ := ih tail
    exact ⟨u, ⟨v, steps, empty, ram, bank, left⟩, right⟩

private theorem effects {runs : List (List Trace)}
    (run : PostedRetry.Drained c i d z runs t) (empty : z.bus d = []) :
    Steps (DMA.machine p (c.registerBank true).spec) z runs.flatten.flatten t ∧
    t.bus d = [] ∧ t.memory = z.memory ∧
    t.devices d = (observe c i d runs.flatten.flatten).foldl (applyByte c) (z.devices d) := by
  induction runs generalizing z with
  | nil =>
    rw [PostedRetry.Drained] at run
    subst t
    exact ⟨.refl _, empty, rfl, rfl⟩
  | cons chunks more ih =>
    obtain ⟨v, steps, clear, ram, bank, tail⟩ := run
    obtain ⟨path, done, keep, sent⟩ := ih tail clear
    simp only [List.flatten_cons, List.flatten_append, observe, List.filterMap_append]
    exact ⟨steps.trans path, done, keep.trans ram, by rw [sent, bank]; exact List.foldl_append.symm⟩

/-- One part of the run, with its own starting payload and poll budget. -/
structure Segment (bs : List UInt8) (batches : List (List UInt8))
    (start finish : DMA.State p (c.registerBank true).spec) : Prop where
  drained : PostedRetry.Drained c i d start (attempts c i d bs batches) finish
  steps : Steps (DMA.machine p (c.registerBank true).spec) start
    (attempts c i d bs batches).flatten.flatten finish
  empty : finish.bus d = []
  memory : finish.memory = start.memory
  bank : finish.devices d =
    (bs.take (batches.flatten.countP c.ready)).foldl (applyByte c) (start.devices d)

private theorem segment {bs : List UInt8} {batches : List (List UInt8)}
    (run : PostedRetry.Drained c i d z (attempts c i d bs batches) t)
    (empty : z.bus d = []) : Segment c i d bs batches z t := by
  obtain ⟨steps, clear, ram, bank⟩ := effects c i d run empty
  rw [flatten, PostedOutput.observed_schedule] at bank
  exact ⟨run, steps, clear, ram, bank⟩

/-- Both segments share the boundary state. A saturated prefix leaves
no steps at all for the suffix, including its status reads. -/
def Resumes (bs : List UInt8) (xs ys : List (List UInt8))
    (start finish : DMA.State p (c.registerBank true).spec) : Prop :=
    let k := xs.flatten.countP c.ready
    ∃ u, Segment c i d bs xs start u ∧ Segment c i d (bs.drop k) ys u finish ∧
      (bs.length ≤ k → (attempts c i d (bs.drop k) ys).flatten.flatten = [] ∧ finish = u)

/-- Split an existing execution, retaining its final state. When the first
budget covers the payload, even busy polls in later batches disappear. -/
theorem resume (bs : List UInt8) (xs ys : List (List UInt8))
    (run : PostedRetry.Drained c i d z (attempts c i d bs (xs ++ ys)) t)
    (empty : z.bus d = []) :
    Resumes c i d bs xs ys z t := by
  unfold Resumes
  intro k
  rw [attempts_append] at run
  obtain ⟨u, left, right⟩ := cut c i d _ _ run
  have first := segment c i d left empty
  have last := segment c i d right first.empty
  refine ⟨u, first, last, fun enough => ?_⟩
  have silent : (attempts c i d (bs.drop k) ys).flatten.flatten = [] := by
    rw [flatten, List.drop_eq_nil_of_le enough]
    simp [trace, schedule]
  have steps := last.steps
  rw [silent] at steps
  cases steps
  exact ⟨silent, rfl⟩

/-- Construct one execution from the physical copy and the offered polls.
At any batch boundary the sender can resume on the exact remaining bytes
without rereading the source, even if the copy stopped on a fault. -/
theorem execute_resume (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    (batches : List (List UInt8)) (start : DMA.State p (c.registerBank true).spec)
    (same : start.memory = (UserCopy.run q s.memory n).ram) (empty : start.bus d = []) :
    let r := UserCopy.run q s.memory n
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    ∃ bs t, CopyOut.source q s.memory r.done = some bs ∧ bs.length = r.done ∧
      Segment c i d bs batches start t ∧
      ∀ xs ys, batches = xs ++ ys →
        let rest := bs.drop (xs.flatten.countP c.ready)
        PostedRetry.check c i d sender r (attempts c i d bs xs) = some rest ∧
        PostedRetry.retry c i d rest (attempts c i d rest ys) =
          some (bs.drop (batches.flatten.countP c.ready)) ∧
        Resumes c i d bs xs ys start t := by
  intro r
  obtain ⟨ok, path, bs, src, len, _, _, _, finish, run, _⟩ :=
    execute c i d valid s safe sender alias batches start same empty
  obtain ⟨payload, read, _, replay⟩ := CopyOut.payload sender (PostedRetry.retry c i d) ok alias
  have agree := Option.some.inj (read.symm.trans src)
  subst payload
  refine ⟨ok, path, bs, finish, src, len, segment c i d run empty, ?_⟩
  intro xs ys eq rest
  subst batches
  refine ⟨?_, ?_, resume c i d bs xs ys run empty⟩
  · rw [PostedRetry.check, replay, retry]
  · rw [retry, List.flatten_append, List.countP_append, ← List.drop_drop]

end Solver.EndToEnd.PostedBudget
