import Solver.EndToEnd.PolledCopy
import Solver.EndToEnd.WritePath

/-! Synchronous byte output at a system call return. The handler offers
the completed copy prefix and supplies the accepted count. Control flow
between sites and delivery beyond the register bank remain external. -/
namespace Solver.EndToEnd.PolledReturn
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath

/-- Count only samples present in the trace. A generating schedule can
contain additional ready samples after the last byte has been consumed. -/
private theorem count_trace (c : Config) (i : CpuId) (d : DeviceId) (vs bs : List UInt8) :
    (observe c i d (trace c i d vs bs)).length =
      ((trace c i d vs bs).filterMap sample).countP c.ready := by
  have skip (b : UInt8) : sample (.vis ((send c b).event i d)) = none := by
    rcases c with ⟨_ | _, _⟩ <;> rfl
  unfold observe
  induction vs generalizing bs with
  | nil => simp [trace]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace]
    | cons b bs =>
      cases h : c.ready v <;>
        simp [trace, h, output_poll, output_send, sample_poll, skip, ih]

/-- Each recovered ready poll accounts for one accepted byte. -/
theorem ready_count {c : Config} {i : CpuId} {d : DeviceId} {bs vs : List UInt8} {tr : Trace}
    (accepted : PolledOutput.replay c i d bs tr = some vs) :
    (observe c i d tr).length = vs.countP c.ready := by
  have eq := replay_sound c i d accepted
  have count := count_trace c i d vs bs
  rw [eq] at count
  simp only [PolledOutput.replay] at accepted
  split at accepted
  · cases accepted
    exact count
  · contradiction

/-- The capture may stop on a busy poll or exhaust the copied bytes.
Its writes and the unsent suffix partition the original source prefix.
The device runs on copy RAM and the resumed caller reads exactly the
observed bytes using the value returned in RAX. -/
theorem execute {p : Platform} (s : Memory.State p .sc) (i : CpuId)
    {site : UserCopy.Site} {space : Privilege.Space} {entries : Tlb} {priv : Region}
    {b : Arch.X86.State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12)
    (c : Config) (d : DeviceId) (valid : c.valid = true) (sender : UserCopy.Window)
    (tr : Trace) (vs : List UInt8) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    let seen := observe c i d tr
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PolledCopy.replay c i d sender r tr = some vs →
    ∀ z : DMA.State p c.bank.spec, z.memory = r.ram → z.bus d = [] →
    UserCopy.Exact q s.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    seen.length = vs.countP c.ready ∧
    ∃ rest, prefixBytes space entries s.memory b r.done = some (seen ++ rest) ∧
      seen.length + rest.length = r.done ∧
      ∃ t, Steps (DMA.machine p c.bank.spec) z tr t ∧
        t.bus d = [] ∧ t.memory = r.ram ∧
        t.devices d = seen.foldl (applyByte c) (z.devices d) ∧
        ReturnsPrefix p i space entries priv b t.memory r.done seen rest := by
  intro q r seen alias accepted z same empty
  obtain ⟨ok, _, recover, path, bs, steps, len, read, size, returned⟩ :=
    copy_return s i copy sep bounds text table
  have buffered := CopyOut.buffered_prefix ok alias
  rw [prefix_source_eq, read] at buffered
  unfold PolledCopy.replay at accepted
  rw [buffered] at accepted
  change PolledOutput.replay c i d bs tr = some vs at accepted
  have generated := replay_sound c i d accepted
  have out : seen = bs.take (vs.countP c.ready) := by
    rw [← observed c i d vs bs, generated]
  obtain ⟨t, run, drained, mem, bank⟩ := execute_schedule c i d false valid vs bs z empty
  rw [generated] at run
  rw [← out] at bank
  obtain ⟨rest, split⟩ : seen <+: bs := ⟨bs.drop (vs.countP c.ready), by rw [out, List.take_append_drop]⟩
  subst bs
  rw [List.length_append] at size
  exact ⟨ok, recover, ⟨path, steps, len⟩, ready_count accepted, rest, read, size,
    t, run, drained, mem.trans same, bank, returns_prefix (mem.trans same) size ok.bound returned⟩

end Solver.EndToEnd.PolledReturn
