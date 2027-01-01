import Solver.EndToEnd.PostedReturn

/-! A translated user stub, the block at LSTAR, a faultable copy, posted
output and a translated return. The handler must connect these sites,
offer the copied prefix, save the frame and report the completed writes.
The device observation ends at the register bank. -/
namespace Solver.EndToEnd.PostedRoundtrip
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu code)

/-- The translated stub determines the buffer and requested length. The
copy may fault and the device may accept fewer bytes still. The returned
count identifies exactly the observed prefix in the resumed user view. -/
theorem execute {p : Platform} {i : CpuId} {space : Privilege.Space} {priv : Region}
    {s : LinkedBlock.State p} {a : Arch.X86.State} {stub : Binary.Chunks}
    {ms : List Binary.Stub.Move} {entry : Nat}
    (start : (s.cpus i).arch = a) (user : a.mode = .user) (live : a.isa.stopped = false)
    (sce : (a.read .efer)[0] = true)
    (decoded : Binary.summarize a.isa.rip.toNat stub = some (.entry ms))
    (bound : SyscallEntry.BoundText space (tlb s i) s.memory (Binary.layout a.isa.rip.toNat stub))
    (target : _root_.X86.canonical (a.read .lstar) = true)
    (block : LinkedBlock.accept (a.read .lstar).toNat (code s i) = true)
    (maps : Maps space.kernel (tlb s i) (a.read .lstar).toNat entry (code s i).flatten.length)
    (bytes : (Image.fetch s.memory entry (code s i).flatten.length).map UInt8.toBitVec =
      (code s i).flatten)
    (m : Memory.State p .sc) (ram : m.memory = s.memory)
    {site : UserCopy.Site} (copy : UserCopy.Verified site m.memory)
    (sep : Separate space (tlb s i) priv) (dst sender : UserCopy.Window)
    (c : Config) (d : DeviceId) (valid : c.valid = true) (chunks : List Trace) (rest : List UInt8)
    (z : DMA.State p (c.registerBank true).spec) (empty : z.bus d = [])
    (cfg : Arch.X86.Config) (w : LinkedBlock.State p) (pa next : Nat) :
    let b := Binary.Stub.shuffle ms a
    let q := request space (tlb s i) b dst
    let r := UserCopy.run q m.memory (count b)
    let seen := observe c i d chunks.flatten
    CopyBounds priv b dst →
    UserCopy.Protected q (count b) site.text 2 → UserCopy.Protected q (count b) site.record 12 →
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PostedCopy.check c i d sender r chunks = some rest → z.memory = r.ram →
    w.memory = r.ram → Saved b (w.cpus i).arch →
    (cpu w i).regs.get .rax = BitVec.ofNat 64 seen.length →
    (cpu w i).stopped = false → (w.cpus i).arch.mode = .kernel →
    ((w.cpus i).arch.read .efer)[0] = true → _root_.X86.canonical (b.isa.rip + 2) = true →
    Maps space.kernel (tlb w i) (cpu w i).rip.toNat pa Isa.Syscall.Direction.leave.bytes.length →
    (Image.fetch w.memory pa Isa.Syscall.Direction.leave.bytes.length).map UInt8.toBitVec =
      Isa.Syscall.Direction.leave.bytes →
    Maps space.user (space.restrict (tlb w i)) (b.isa.rip + 2).toNat next 1 →
    Separate space (tlb w i) priv → SamePrefixMapping space (tlb s i) (tlb w i) b r.done →
    ∃ t h, Steps (SyscallEntry.stubMachine p space (tlb s i) (Binary.layout a.isa.rip.toNat stub))
        s (Binary.Stub.trace ms i a) t ∧
      (t.cpus i).arch = Arch.X86.syscall b ∧ (cpu t i).rip = a.read .lstar ∧
      request space (tlb t i) (t.cpus i).arch dst = q ∧ count (t.cpus i).arch = count b ∧
      Steps (TranslatedBlock.machine p space.kernel i) t
        (List.replicate (code s i).length .tau) h ∧ code h i = [] ∧ h.memory = m.memory ∧
      UserCopy.Exact q m.memory (count b) r ∧
      (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
      (∃ path, Steps (Memory.semantics p .sc) m path { m with memory := r.ram } ∧
        path.length = 2 * r.done) ∧
      prefixBytes space (tlb s i) s.memory b r.done = some (seen ++ rest) ∧
      seen.length + rest.length = r.done ∧
      ∃ f u, Steps (DMA.machine p (c.registerBank true).spec) z chunks.flatten f ∧
        f.bus d = [] ∧ f.memory = w.memory ∧
        f.devices d = seen.foldl (applyByte c) (z.devices d) ∧
        (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u ∧
        u.memory = f.memory ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
        ((cpu u i).regs.get .rax).toNat = seen.length ∧
        prefixBytes space (tlb u i) u.memory (u.cpus i).arch
          ((cpu u i).regs.get .rax).toNat = some seen := by
  intro b q r seen bounds text table alias accepted same exitRam saved result running kernel
    enabled canonical mapped fetched back separate mapping
  obtain ⟨t, steps, _, arch, _, rip, _, _, _, _, mem, cache, _, checked, h, run, done⟩ :=
    SyscallEntry.enter start user live sce decoded bound target block maps bytes
  have shared : h.memory = m.memory := by
    have inv := Steps.invariant_induction
      (Inv := fun x => Reachable (TranslatedBlock.machine p space.kernel i) t x ∧ x.memory = m.memory)
      (fun x l y hx step => ⟨hx.1.step step, (checked.stepGuar x l y hx.1 step).2.trans hx.2⟩)
      run ⟨.refl _, mem.trans ram.symm⟩
    exact inv.2
  obtain ⟨ok, recover, path, read, size, f, dma, drained, finalRam, bank, leave⟩ :=
    PostedReturn.execute m i copy sep bounds text table c d valid sender chunks rest
      alias accepted z same empty
  obtain ⟨u, ret, mode, pc, amount, _, visible⟩ :=
    leave cfg w (exitRam.trans finalRam.symm) saved result running kernel enabled canonical
      pa next mapped fetched back separate mapping
  refine ⟨t, h, steps, arch, rip, ?_, ?_, run, done, shared, ok, recover, path, ?_, size,
    f, u, dma, drained, finalRam.trans exitRam.symm, bank, ret, ?_, mode, pc, amount, visible⟩
  · rw [cache, arch, request, (trapped b).2]
    rfl
  · rw [arch, (trapped b).1]
  · rw [← ram]
    exact read
  · rw [finalRam, ← exitRam]
    obtain ⟨_, _, _, _, _, rfl⟩ := ret
    rfl

end Solver.EndToEnd.PostedRoundtrip
