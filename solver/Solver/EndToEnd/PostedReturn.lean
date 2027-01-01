import Solver.EndToEnd.PostedCopy
import Solver.EndToEnd.WritePath

/-! Posted writes at a system call return. The handler offers the completed
copy prefix to the sender and supplies the result register. The physical
copy, posted device and SYSRET executions share RAM. Control flow between
these sites and transmission beyond the device bank remain open. -/
namespace Solver.EndToEnd.PostedReturn
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath

-- Preserve the original name for users of the posted output theorem.
theorem prefix_take {space : Privilege.Space} {entries : Tlb} {m : PhysicalMemory}
    {a : Arch.X86.State} {n k : Nat} {bs : List UInt8}
    (read : prefixBytes space entries m a n = some bs) (le : k ≤ n) :
    prefixBytes space entries m a k = some (bs.take k) :=
  WritePath.prefix_take read le

/-- A capture may end before the copied bytes are exhausted, but every
observed write must have completed. If the handler puts that write count
in RAX, the resumed caller can read exactly the observed bytes using RAX
as the length. Stable translations are needed only on the copied prefix. -/
theorem execute {p : Platform} (s : Memory.State p .sc) (i : CpuId)
    {site : UserCopy.Site} {space : Privilege.Space} {entries : Tlb} {priv : Region}
    {b : Arch.X86.State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12)
    (c : Config) (d : DeviceId) (valid : c.valid = true) (sender : UserCopy.Window)
    (chunks : List Trace) (rest : List UInt8) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    let seen := observe c i d chunks.flatten
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PostedCopy.check c i d sender r chunks = some rest →
    ∀ z : DMA.State p (c.registerBank true).spec, z.memory = r.ram → z.bus d = [] →
    UserCopy.Exact q s.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    prefixBytes space entries s.memory b r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    ∃ t, Steps (DMA.machine p (c.registerBank true).spec) z chunks.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) ∧
      ReturnsPrefix p i space entries priv b t.memory r.done seen rest := by
  intro q r seen alias accepted z same empty
  obtain ⟨ok, _, recover, path, bs, steps, len, read, size, returned⟩ :=
    copy_return s i copy sep bounds text table
  have buffered := CopyOut.buffered_prefix ok alias
  rw [prefix_source_eq, read] at buffered
  unfold PostedCopy.check at accepted
  rw [buffered] at accepted
  change PostedOutput.Stream.checkChunks c i d bs chunks = some rest at accepted
  rw [PostedOutput.Stream.checkChunks_eq] at accepted
  obtain ⟨split, t, run, drained, mem, bank⟩ :=
    PostedOutput.Stream.check_execute c i d valid accepted z empty
  subst bs
  rw [List.length_append] at size
  exact ⟨ok, recover, ⟨path, steps, len⟩, read, size, t, run, drained, mem.trans same, bank,
    returns_prefix (mem.trans same) size ok.bound returned⟩

end Solver.EndToEnd.PostedReturn
