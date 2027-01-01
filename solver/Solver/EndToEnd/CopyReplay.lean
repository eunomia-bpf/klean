import Solver.EndToEnd.PolledCopy
import Solver.EndToEnd.PostedCopy

/-! Compare synchronous and immediately drained posted output for the same
translated copy. A silent label must complete a write in its recorded position.
The executions witness finite schedules, without a device progress assumption. -/
namespace Solver.EndToEnd.CopyReplay
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId) (sender : UserCopy.Window)

/-- The visible requests must pass synchronous replay. Checking the original
schedule separately prevents erasure from hiding a missing or extra completion. -/
theorem check_iff (r : UserCopy.Result) (chunks : List Trace) (rest : List UInt8) :
    let requests := chunks.flatten.filter (· != .tau)
    let samples := chunks.flatMap (List.filterMap sample)
    PostedCopy.check c i d sender r chunks = some rest ↔
      schedule c i d true requests = chunks.flatten ∧
      ∃ bs, TranslatedPort.buffer sender.table sender.permit r.ram sender.cache
          sender.base r.done = some bs ∧
        PolledCopy.replay c i d sender r requests = some samples ∧
        bs.drop (samples.countP c.ready) = rest := by
  intro requests samples
  unfold PostedCopy.check PolledCopy.replay
  cases read : TranslatedPort.buffer sender.table sender.permit r.ram sender.cache
      sender.base r.done with
  | none => simp
  | some bs =>
    simp [PostedOutput.Stream.checkChunks_iff, PostedOutput.replay, requests, samples, and_assoc]

/-- One physical copy supplies both executions. When the selected banks
start equal, both runs commit the same prefix and leave the same bank,
even if a fault shortened the copy or the polls exhausted early. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {chunks : List Trace} {rest : List UInt8}
    (accepted : PostedCopy.check c i d sender (UserCopy.run q s.memory n) chunks = some rest)
    (x : DMA.State p c.bank.spec) (y : DMA.State p (c.registerBank true).spec)
    (syncMem : x.memory = (UserCopy.run q s.memory n).ram) (sameMem : y.memory = x.memory)
    (sameBank : x.devices d = y.devices d) (syncEmpty : x.bus d = []) (postedEmpty : y.bus d = []) :
    let r := UserCopy.run q s.memory n
    let requests := chunks.flatten.filter (· != .tau)
    let seen := observe c i d chunks.flatten
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    observe c i d requests = seen ∧
    ∃ u v, Steps (DMA.machine p c.bank.spec) x requests u ∧
      Steps (DMA.machine p (c.registerBank true).spec) y chunks.flatten v ∧
      u.bus d = [] ∧ v.bus d = [] ∧ u.memory = r.ram ∧ v.memory = r.ram ∧
      u.devices d = v.devices d ∧ v.devices d = seen.foldl (applyByte c) (y.devices d) := by
  intro r requests seen
  obtain ⟨ok, path, src, _, v, posted, drained, mem, bank⟩ :=
    PostedCopy.execute c i d sender valid s safe alias accepted y (sameMem.trans syncMem) postedEmpty
  obtain ⟨placement, bs, read, replayed, _⟩ :=
    (check_iff c i d sender r chunks rest).mp accepted
  change schedule c i d true requests = chunks.flatten at placement
  unfold PolledCopy.replay at replayed
  rw [read] at replayed
  let vs := chunks.flatMap (List.filterMap sample)
  have generated : trace c i d vs bs = requests := replay_sound c i d replayed
  have bytes : seen = bs.take (vs.countP c.ready) := by
    unfold seen
    rw [← placement, ← generated, PostedOutput.observed_schedule]
  obtain ⟨u, sync, empty, keep, update⟩ :=
    execute_schedule c i d false valid vs bs x syncEmpty
  refine ⟨ok, path, src, ?_, u, v, ?_, posted, empty, drained, keep.trans syncMem, mem, ?_, bank⟩
  · rw [← generated, observed, bytes]
  · rw [← generated]
    exact sync
  · rw [update, ← bytes, sameBank]
    exact bank.symm

end Solver.EndToEnd.CopyReplay
