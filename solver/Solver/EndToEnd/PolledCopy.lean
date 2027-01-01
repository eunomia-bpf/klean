import Solver.EndToEnd.CopyOut
import Solver.Machine.Device.PolledReplay

/-! Synchronous captures for senders that offer only the bytes copied
before a fault. The copy and device executions share physical memory.
The choice to send this prefix and control flow between sites are external. -/
namespace Solver.EndToEnd.PolledCopy
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId) (sender : UserCopy.Window)

/-- Read through the sender's translations, stopping at the copy's count.
This excludes stale bytes beyond a short copy even if they remain readable. -/
def replay (r : UserCopy.Result) (tr : Trace) : Option (List UInt8) := do
  let bs ← TranslatedPort.buffer sender.table sender.permit r.ram sender.cache sender.base r.done
  PolledOutput.replay c i d bs tr

variable {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}

/-- The sender sees exactly the completed bytes of the pre-copy source. -/
theorem payload (ok : UserCopy.Exact q m n r)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst r.done) :
    ∃ bs, CopyOut.source q m r.done = some bs ∧ bs.length = r.done ∧
      ∀ tr, replay c i d sender r tr = PolledOutput.replay c i d bs tr := by
  obtain ⟨bs, read, len⟩ := CopyOut.mapM_total (l := List.range r.done)
    (f := fun j => (q.src.resolve j).map m) fun j hj => by
      obtain ⟨a, _, hit, _⟩ := ok.copied j (List.mem_range.mp hj)
      simp [hit]
  have src : CopyOut.source q m r.done = some bs := read
  refine ⟨bs, src, by simpa using len, fun tr => ?_⟩
  rw [replay, CopyOut.buffered_prefix ok alias, src]
  rfl

/-- Acceptance is equivalent to generation by a status schedule over the
original source prefix. The schedule may run out before the bytes do. -/
theorem replay_iff (ok : UserCopy.Exact q m n r)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst r.done)
    (tr : Trace) :
    (∃ vs, replay c i d sender r tr = some vs) ↔
      ∃ bs vs, CopyOut.source q m r.done = some bs ∧ trace c i d vs bs = tr := by
  obtain ⟨bs, src, _, eq⟩ := payload c i d sender ok alias
  rw [eq, PolledOutput.replay_iff]
  constructor
  · rintro ⟨vs, h⟩
    exact ⟨bs, vs, src, h⟩
  · rintro ⟨other, vs, read, h⟩
    obtain rfl := Option.some.inj (src.symm.trans read)
    exact ⟨vs, h⟩

/-- A successful capture gives a physical copy run and an execution of
the captured events starting with that RAM. Busy polls can shorten the
observed prefix further. The device leaves RAM unchanged. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    (safe : UserCopy.Safe q n)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {tr : Trace} {vs : List UInt8}
    (accepted : replay c i d sender (UserCopy.run q s.memory n) tr = some vs)
    (z : DMA.State p c.bank.spec) (same : z.memory = (UserCopy.run q s.memory n).ram)
    (empty : z.bus d = []) :
    let result := UserCopy.run q s.memory n
    UserCopy.Exact q s.memory n result ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := result.ram } ∧
      path.length = 2 * result.done) ∧
    (∃ bs, CopyOut.source q s.memory result.done = some bs ∧ bs.length = result.done ∧
      observe c i d tr = bs.take (vs.countP c.ready)) ∧
    ∃ t, Steps (DMA.machine p c.bank.spec) z tr t ∧ t.bus d = [] ∧ t.memory = result.ram := by
  have ok := UserCopy.exact_copy q s.memory n safe
  obtain ⟨bs, src, len, eq⟩ := payload c i d sender ok alias
  rw [eq] at accepted
  obtain ⟨out, t, steps, drained, mem⟩ := replay_execute c i d valid accepted z empty
  exact ⟨ok, UserCopy.physical s i q n safe, ⟨bs, src, len, out⟩, t, steps, drained, mem.trans same⟩

end Solver.EndToEnd.PolledCopy
