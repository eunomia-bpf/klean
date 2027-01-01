import Solver.EndToEnd.PolledReturn

/-! Synchronous PIO or MMIO output between translated syscall entry and
return. The handler still connects the sites, offers the copied bytes,
restores the frame and reports the ready count. Observation ends at the
device register bank. -/
namespace Solver.EndToEnd.PolledRoundtrip
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath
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

end Solver.EndToEnd.PolledRoundtrip
