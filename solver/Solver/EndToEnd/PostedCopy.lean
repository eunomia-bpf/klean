import Solver.EndToEnd.CopyOut
import Solver.Machine.Device.PostedStream

/-! Posted output from a translated copy destination. The handler chooses to
offer the completed prefix, even after a fault. Captures include an immediate
completion after each write. The copy and device executions share RAM. -/
namespace Solver.EndToEnd.PostedCopy
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId) (sender : UserCopy.Window)

/-- Read only the completed bytes through the sender's view. A chunk may end
between a request and its completion. Return the bytes still to send. -/
def check (r : UserCopy.Result) (chunks : List Trace) : Option (List UInt8) := do
  let bs ← TranslatedPort.buffer sender.table sender.permit r.ram sender.cache sender.base r.done
  PostedOutput.Stream.checkChunks c i d bs chunks

/-- Full replay on the pre-copy source recovers exactly the status samples
in the chunks and determines the unsent suffix. -/
theorem check_iff {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}
    (ok : UserCopy.Exact q m n r)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst r.done)
    (chunks : List Trace) (rest : List UInt8) :
    check c i d sender r chunks = some rest ↔
      let vs := chunks.flatMap (List.filterMap sample)
      ∃ bs, CopyOut.source q m r.done = some bs ∧ bs.length = r.done ∧
        PostedOutput.replay c i d bs chunks.flatten = some vs ∧
        bs.drop (vs.countP c.ready) = rest := by
  obtain ⟨bs, read, len⟩ := CopyOut.mapM_total (l := List.range r.done)
    (f := fun j => (q.src.resolve j).map m) fun j hj => by
      obtain ⟨a, _, hit, _⟩ := ok.copied j (List.mem_range.mp hj)
      simp [hit]
  have src : CopyOut.source q m r.done = some bs := read
  rw [List.length_range] at len
  rw [check, CopyOut.buffered_prefix ok alias, src]
  simp [PostedOutput.Stream.checkChunks_iff, len]

/-- The physical copy ends in the RAM used for the captured device steps.
The queue drains even when polling stops before the last copied byte. Only
observed bytes update the selected bank. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {chunks : List Trace} {rest : List UInt8}
    (accepted : check c i d sender (UserCopy.run q s.memory n) chunks = some rest)
    (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let seen := observe c i d chunks.flatten
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    ∃ t, Steps (DMA.machine p (c.registerBank true).spec) z chunks.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) := by
  have ok := UserCopy.exact_copy q s.memory n safe
  obtain ⟨bs, src, len, replayed, rfl⟩ :=
    (check_iff c i d sender ok alias chunks rest).mp accepted
  obtain ⟨out, t, steps, drained, mem, bank⟩ :=
    PostedOutput.replay_execute c i d valid replayed z empty
  refine ⟨ok, UserCopy.physical s i q n safe, ?_, ?_, t, steps, drained, mem.trans same, bank⟩
  · rw [out, List.take_append_drop]
    exact src
  · rw [← List.length_append, out, List.take_append_drop]
    exact len

end Solver.EndToEnd.PostedCopy
