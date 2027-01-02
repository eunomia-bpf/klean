import Solver.EndToEnd.WritePath

/-! Returning the byte count after synchronous or immediately drained posted
output. The handler offers the copied prefix and supplies the result register.
Control flow between sites and delivery beyond the bank remain external. -/
namespace Solver.EndToEnd
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath

section
variable {p : Platform} (s : Memory.State p .sc) (i : CpuId)
    {site : UserCopy.Site} {space : Privilege.Space} {entries : Tlb} {priv : Region}
    {b : Arch.X86.State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12)
    (c : Config) (d : DeviceId) (valid : c.valid = true) (sender : UserCopy.Window)
include copy sep bounds text table valid

namespace PolledReturn
export PolledOutput (ready_count)

/-- The capture may stop on a busy poll or exhaust the copied bytes.
Its writes and the unsent suffix partition the original source prefix.
The device runs on copy RAM and the resumed caller reads exactly the
observed bytes using the value returned in RAX. -/
theorem execute (tr : Trace) (vs : List UInt8) :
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
  rw [PolledCopy.replay, CopyOut.withPayload, buffered] at accepted
  change PolledOutput.replay c i d bs tr = some vs at accepted
  obtain ⟨out, t, run, drained, mem, bank⟩ :=
    replay_schedule c i d false valid accepted (tr := tr) rfl z empty
  obtain ⟨rest, split⟩ : seen <+: bs := ⟨bs.drop (vs.countP c.ready), by rw [show seen = _ from out, List.take_append_drop]⟩
  subst bs
  rw [List.length_append] at size
  exact ⟨ok, recover, ⟨path, steps, len⟩, ready_count accepted, rest, read, size,
    t, run, drained, mem.trans same, bank, returns_prefix (mem.trans same) size ok.bound returned⟩

end PolledReturn

namespace PostedReturn
export WritePath (prefix_take)

/-- Replay the visible requests for the caller guarantee, then use the
paired executions to transport it to the posted bank at the same RAM.
The original chunks still have to pass the completion checks. -/
theorem execute (chunks : List Trace) (rest : List UInt8) :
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
  obtain ⟨_, _, _, sync, _⟩ := (CopyReplay.check_iff c i d sender r chunks rest).mp accepted
  obtain ⟨ok, recover, path, _, tail, read, size, u, _, _, ram, _, leave⟩ :=
    PolledReturn.execute s i copy sep bounds text table c d valid sender _ _ alias sync z same empty
  obtain ⟨_, _, src, equal, _, t, _, run, _, drained, _, mem, _, bank⟩ :=
    CopyReplay.execute c i d sender valid s (safe sep bounds) alias accepted z z same rfl rfl empty empty
  rw [prefix_source_eq] at src
  rw [equal] at read size leave
  obtain rfl := List.append_cancel_left (Option.some.inj (read.symm.trans src))
  rw [ram, ← mem] at leave
  exact ⟨ok, recover, path, read, size, t, run, drained, mem, bank, leave⟩

end PostedReturn
end

/-! Synchronous PIO or MMIO output between translated syscall entry and
return. The handler still connects the sites, offers the copied bytes,
restores the frame and reports the ready count. Observation ends at the
device register bank. -/
namespace PolledRoundtrip
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu)

/-- Count ready polls recovered from the capture, including when it ends
on a busy poll. The resumed caller can read both the entire copied prefix
and, using RAX as the length, precisely the bytes sent to the device. -/
theorem execute {p : Platform} {i : CpuId} {space : Privilege.Space} {priv : Region}
    {s : LinkedBlock.State p} {a : Arch.X86.State} {stub : Binary.Chunks}
    {ms : List Binary.Stub.Move} {entry : Nat}
    (start : Entry space s i a stub ms entry)
    (m : Memory.State p .sc) (ram : m.memory = s.memory)
    {site : UserCopy.Site} (copy : UserCopy.Verified site m.memory)
    (sep : Separate space (tlb s i) priv) (dst sender : UserCopy.Window)
    (c : Config) (d : DeviceId) (valid : c.valid = true) (tr : Trace) (samples : List UInt8)
    (z : DMA.State p c.bank.spec) (empty : z.bus d = [])
    (cfg : Arch.X86.Config) (w : LinkedBlock.State p) (pa next : Nat) :
    let b := Binary.Stub.shuffle ms a
    let q := request space (tlb s i) b dst
    let r := UserCopy.run q m.memory (count b)
    let seen := observe c i d tr
    CopyBounds priv b dst →
    UserCopy.Protected q (count b) site.text 2 → UserCopy.Protected q (count b) site.record 12 →
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PolledCopy.replay c i d sender r tr = some samples → z.memory = r.ram →
    w.memory = r.ram → Saved b (w.cpus i).arch →
    (cpu w i).regs.get .rax = BitVec.ofNat 64 (samples.countP c.ready) →
    (cpu w i).stopped = false → (w.cpus i).arch.mode = .kernel →
    ((w.cpus i).arch.read .efer)[0] = true → _root_.X86.canonical (b.isa.rip + 2) = true →
    Maps space.kernel (tlb w i) (cpu w i).rip.toNat pa Isa.Syscall.Direction.leave.bytes.length →
    (Image.fetch w.memory pa Isa.Syscall.Direction.leave.bytes.length).map UInt8.toBitVec =
      Isa.Syscall.Direction.leave.bytes →
    Maps space.user (space.restrict (tlb w i)) (b.isa.rip + 2).toNat next 1 →
    Separate space (tlb w i) priv → SamePrefixMapping space (tlb s i) (tlb w i) b r.done →
    Entered space s i a stub ms m dst ∧
    UserCopy.Exact q m.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) m path { m with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    seen.length = samples.countP c.ready ∧
    ∃ rest, prefixBytes space (tlb s i) s.memory b r.done = some (seen ++ rest) ∧
      seen.length + rest.length = r.done ∧
      ∃ f u, Steps (DMA.machine p c.bank.spec) z tr f ∧
        f.bus d = [] ∧ f.memory = w.memory ∧
        f.devices d = seen.foldl (applyByte c) (z.devices d) ∧
        (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u ∧
        u.memory = f.memory ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
        ((cpu u i).regs.get .rax).toNat = seen.length ∧
        prefixBytes space (tlb u i) u.memory (u.cpus i).arch r.done = some (seen ++ rest) ∧
        prefixBytes space (tlb u i) u.memory (u.cpus i).arch
          ((cpu u i).regs.get .rax).toNat = some seen := by
  intro b q r seen bounds text table alias accepted same exitRam saved result running kernel
    enabled canonical mapped fetched back separate mapping
  obtain ⟨ok, recover, path, ready, rest, read, size, f, dma, drained, finalRam, bank, leave⟩ :=
    PolledReturn.execute m i copy sep bounds text table c d valid sender tr samples
      alias accepted z same empty
  rw [← ready] at result
  obtain ⟨u, ret, mode, pc, amount, full, visible⟩ :=
    leave cfg w (exitRam.trans finalRam.symm) saved result running kernel enabled canonical
      pa next mapped fetched back separate mapping
  refine ⟨enter_copy start m ram dst, ok, recover, path, ready, rest, ?_, size, f, u,
    dma, drained, finalRam.trans exitRam.symm, bank, ret, ?_, mode, pc, amount, full, visible⟩
  · rw [← ram]
    exact read
  · rw [finalRam, ← exitRam]
    obtain ⟨_, _, _, _, _, rfl⟩ := ret
    rfl

end PolledRoundtrip
end Solver.EndToEnd
