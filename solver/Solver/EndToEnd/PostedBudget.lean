import Solver.EndToEnd.PostedSplit
import Solver.EndToEnd.WritePath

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
  obtain ⟨bs, src, len, eq⟩ := CopyOut.payload sender (PostedRetry.retry c i d) ok alias
  have checked : PostedRetry.check c i d sender r (attempts c i d bs batches) =
      some (bs.drop budget) := by
    rw [PostedRetry.check, eq]
    exact retry c i d bs batches
  obtain ⟨_, path, _, _, run⟩ := PostedRetry.execute c i d valid s safe sender alias checked z same empty
  exact ⟨ok, path, bs, src, len, checked, by rw [flatten, PostedOutput.observed_schedule],
    complete_iff c i d ok len batches, run⟩

end Solver.EndToEnd.PostedBudget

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

/-! Two finite posted schedules on different devices share the same final DMA state. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

variable (c : Config) {p : Platform}

/-- The drained schedule updates one bank with the prefix covered by ready polls. -/
def finish (d : DeviceId) (bs : List UInt8) (batches : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) : DMA.State p (c.registerBank true).spec :=
  { s with devices :=
      DMA.update s.devices d ((bs.take (batches.flatten.countP c.ready)).foldl
        (applyByte c) (s.devices d)) }

theorem finish_steps (valid : c.valid = true) (i : CpuId) (d : DeviceId)
    (bs : List UInt8) (batches : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) (empty : s.bus d = []) :
    Steps (DMA.machine p (c.registerBank true).spec) s
      (attempts c i d bs batches).flatten.flatten (finish c d bs batches s) := by
  rw [flatten]
  exact execute_schedule_exact c i d true valid batches.flatten bs s empty

variable {a b : DeviceId} (xs ys : List UInt8) (left right : List (List UInt8))
  (s : DMA.State p (c.registerBank true).spec)

theorem finish_commute (distinct : a ≠ b) :
    finish c b ys right (finish c a xs left s) =
      finish c a xs left (finish c b ys right s) := by
  unfold finish
  congr 1
  funext k
  by_cases ha : k = a
  · subst k
    simp [DMA.update, distinct]
  · simp [DMA.update, ha, Ne.symm distinct]

/-- Both orders admit executions ending in the same state. The traces can
differ, and port events need not identify a unique device. Only the two
participating queues must start empty. -/
theorem execute_pair (valid : c.valid = true) (i j : CpuId) (distinct : a ≠ b)
    (first : s.bus a = []) (second : s.bus b = []) :
    let l := (attempts c i a xs left).flatten.flatten
    let r := (attempts c j b ys right).flatten.flatten
    let t := finish c b ys right (finish c a xs left s)
    Steps (DMA.machine p (c.registerBank true).spec) s (l ++ r) t ∧
    Steps (DMA.machine p (c.registerBank true).spec) s (r ++ l) t ∧
    t.memory = s.memory ∧ t.bus = s.bus ∧
    (∀ k, k ≠ a → k ≠ b → t.devices k = s.devices k) ∧
    t.devices a = (xs.take (left.flatten.countP c.ready)).foldl (applyByte c) (s.devices a) ∧
    t.devices b = (ys.take (right.flatten.countP c.ready)).foldl (applyByte c) (s.devices b) := by
  intro l r t
  refine ⟨(finish_steps c valid i a xs left s first).trans
    (finish_steps c valid j b ys right _ second), ?_, rfl, rfl, ?_, ?_, ?_⟩
  · unfold t
    rw [finish_commute c xs ys left right s distinct]
    exact (finish_steps c valid j b ys right s second).trans
      (finish_steps c valid i a xs left _ first)
  · intro k ha hb
    simp [t, finish, DMA.update, ha, hb]
  · simp [t, finish, DMA.update, distinct]
    rfl
  · simp [t, finish, DMA.update, Ne.symm distinct]
    rfl

end Solver.EndToEnd.PostedBudget

/-! Interleaving whole drained attempts on two distinct devices. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

/-- Each choice appends one complete attempt, preserving local retry order. -/
inductive Interleave : List (List Trace) → List (List Trace) → Trace → Prop where
  | nil : Interleave [] [] []
  | left {xs ys tr} (x : List Trace) (rest : Interleave xs ys tr) :
      Interleave (x :: xs) ys (x.flatten ++ tr)
  | right {xs ys tr} (y : List Trace) (rest : Interleave xs ys tr) :
      Interleave xs (y :: ys) (y.flatten ++ tr)

variable (c : Config) {p : Platform}

private theorem finish_nil (d : DeviceId) (bs : List UInt8)
    (s : DMA.State p (c.registerBank true).spec) : finish c d bs [] s = s := by
  unfold finish
  congr 1
  funext k
  by_cases h : k = d <;> simp [DMA.update, h]
  rfl

/-- Draining the first batch and resuming with the unsent suffix is the
same state update as draining the whole budget at once. -/
theorem finish_cons (d : DeviceId) (bs vs : List UInt8) (more : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) :
    finish c d bs (vs :: more) s =
      finish c d (bs.drop (vs.countP c.ready)) more (finish c d bs [vs] s) := by
  have split (m n : Nat) : bs.take (m + n) = bs.take m ++ (bs.drop m).take n := by
    rw [List.take_drop]
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_add_right m n)] using
      (List.take_append_drop m (bs.take (m + n))).symm
  unfold finish
  congr 1
  funext k
  by_cases h : k = d
  · subst k
    simp only [DMA.update, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.countP_append, split]
    exact List.foldl_append
  · simp [DMA.update, h]

/-- Every order-preserving merge of complete attempts admits a DMA execution
to the serial final state from `execute_pair`. No other queue needs to be
empty. The merged labels need not determine a unique device in port space. -/
theorem execute_interleave (valid : c.valid = true) {i j : CpuId} {a b : DeviceId}
    (distinct : a ≠ b) {xs ys : List UInt8} {left right : List (List UInt8)}
    {tr : Trace} (merged : Interleave (attempts c i a xs left) (attempts c j b ys right) tr)
    (s : DMA.State p (c.registerBank true).spec) (first : s.bus a = []) (second : s.bus b = []) :
    Steps (DMA.machine p (c.registerBank true).spec) s tr
      (finish c b ys right (finish c a xs left s)) := by
  generalize hl : attempts c i a xs left = l at merged
  generalize hr : attempts c j b ys right = r at merged
  induction merged generalizing xs ys left right s with
  | nil =>
    cases left <;> cases right <;> simp [attempts] at hl hr
    rw [finish_nil, finish_nil]
    exact .refl _
  | left x _ ih =>
    cases left with
    | nil => contradiction
    | cons vs more =>
      rw [attempts] at hl
      obtain ⟨rfl, tail⟩ := List.cons.inj hl
      have run := finish_steps c valid i a xs [vs] s first
      rw [finish_cons]
      exact run.trans (ih _ first second tail hr)
  | right y _ ih =>
    cases right with
    | nil => contradiction
    | cons vs more =>
      rw [attempts] at hr
      obtain ⟨rfl, tail⟩ := List.cons.inj hr
      have run := finish_steps c valid j b ys [vs] s second
      rw [finish_cons, finish_commute c xs ys left [vs] s distinct]
      exact run.trans (ih _ first second hl tail)

end Solver.EndToEnd.PostedBudget

/-! Posted attempts share a single copy. Each completed attempt leaves
the next attempt exactly the bytes still owed to the caller. -/
namespace Solver.EndToEnd.PostedRetryReturn
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Bytes observed across all completed attempts, in capture order. -/
def sent (attempts : List (List Trace)) : List UInt8 :=
  observe c i d attempts.flatten.flatten

theorem sent_append (xs ys : List (List Trace)) :
    sent c i d (xs ++ ys) = sent c i d xs ++ sent c i d ys := by
  simp only [sent, List.flatten_append, observe, List.filterMap_append]

private theorem payload {bs rest : List UInt8} {attempts : List (List Trace)}
    (accepted : PostedRetry.retry c i d bs attempts = some rest) :
    sent c i d attempts ++ rest = bs := by
  induction attempts generalizing bs with
  | nil => exact (Option.some.inj accepted).symm
  | cons chunks more ih =>
    rw [PostedRetry.retry, List.foldlM_cons] at accepted
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨replayed, dropped⟩ :=
      (PostedOutput.Stream.checkChunks_iff c i d bs mid chunks).mp first
    rw [← List.singleton_append, sent_append, List.append_assoc, ih later, ← dropped]
    simp only [sent, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← PostedOutput.replay_sound c i d replayed, PostedOutput.observed_schedule,
      List.take_append_drop]

/-- A boundary can be chosen after any number of complete attempts,
including busy attempts. Replay resumes on precisely the remaining bytes. -/
theorem split {sender : UserCopy.Window} {r : UserCopy.Result} {rest : List UInt8}
    (xs ys : List (List Trace))
    (accepted : PostedRetry.check c i d sender r (xs ++ ys) = some rest) :
    PostedRetry.check c i d sender r xs = some (sent c i d ys ++ rest) ∧
    PostedRetry.retry c i d (sent c i d ys ++ rest) ys = some rest := by
  unfold PostedRetry.check at *
  obtain ⟨bs, read, ran⟩ := Option.bind_eq_some_iff.mp accepted
  rw [PostedRetry.retry, List.foldlM_append] at ran
  obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp ran
  rw [payload c i d (bs := mid) (attempts := ys) later]
  exact ⟨Option.bind_eq_some_iff.mpr ⟨bs, read, first⟩, later⟩

/-- One faultable copy and a finite sequence of drained attempts.
The handler must restore the frame and place the cumulative completed
count in RAX. The observation stops at the device register bank. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {site : UserCopy.Site} {space : Privilege.Space} {entries : Tlb} {priv : Region}
    {b : Arch.X86.State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12)
    (sender : UserCopy.Window) (attempts : List (List Trace)) (rest : List UInt8) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    let seen := sent c i d attempts
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PostedRetry.check c i d sender r attempts = some rest →
    ∀ z : DMA.State p (c.registerBank true).spec, z.memory = r.ram → z.bus d = [] →
    UserCopy.Exact q s.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    prefixBytes space entries s.memory b r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    (∀ xs ys, attempts = xs ++ ys →
      prefixBytes space entries s.memory b (sent c i d xs).length = some (sent c i d xs) ∧
      PostedRetry.check c i d sender r xs = some (sent c i d ys ++ rest) ∧
      PostedRetry.retry c i d (sent c i d ys ++ rest) ys = some rest) ∧
    ∃ t, PostedRetry.Drained c i d z attempts t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z attempts.flatten.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) ∧
      ReturnsPrefix p i space entries priv b t.memory r.done seen rest := by
  intro q r seen alias accepted z same empty
  obtain ⟨ok, _, recover, _, bs, _, _, read, _, returned⟩ :=
    copy_return s i copy sep bounds text table
  obtain ⟨_, path, src, size, t, drained, steps, clear, mem, bank⟩ :=
    PostedRetry.execute c i d valid s (safe sep bounds) sender alias accepted z same empty
  rw [prefix_source_eq, read] at src
  obtain rfl := Option.some.inj src
  refine ⟨ok, recover, path, read, size, ?_, t, drained, steps, clear, mem, bank,
    returns_prefix mem size ok.bound returned⟩
  intro xs ys eq
  refine ⟨?_, split c i d xs ys (eq ▸ accepted)⟩
  change prefixBytes space entries s.memory b r.done = some (sent c i d attempts ++ rest) at read
  change (sent c i d attempts).length + rest.length = r.done at size
  rw [eq, sent_append, List.length_append] at size
  rw [eq, sent_append, List.append_assoc] at read
  rw [prefix_take read (by omega : (sent c i d xs).length ≤ r.done), List.take_left]

end Solver.EndToEnd.PostedRetryReturn
