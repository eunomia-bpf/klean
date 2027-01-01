import Solver.EndToEnd.PostedRetryReturn

/-! Translated syscall entry and return around one faultable copy and
independently drained output attempts. -/
namespace Solver.EndToEnd.PostedRetryRoundtrip
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput
open Solver.EndToEnd.WritePath hiding sent
open PostedRetryReturn (sent sent_append)
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu)

/-- Reading through the end of an attempt and skipping earlier bytes
recovers exactly that attempt's output, even for a busy attempt. -/
theorem slice {c : Config} {i : CpuId} {d : DeviceId} {space : Privilege.Space}
    {entries : Tlb} {mem : PhysicalMemory} {a : Arch.X86.State} {n : Nat}
    {attempts : List (List Trace)}
    (visible : prefixBytes space entries mem a n = some (sent c i d attempts))
    (amount : n = (sent c i d attempts).length)
    (xs : List (List Trace)) (x : List Trace) (ys : List (List Trace))
    (cut : attempts = xs ++ [x] ++ ys) :
    (sent c i d (xs ++ [x])).length ≤ n ∧
    (prefixBytes space entries mem a (sent c i d (xs ++ [x])).length).map
      (List.drop (sent c i d xs).length) = some (observe c i d x.flatten) := by
  rw [cut, sent_append, List.length_append] at amount
  rw [cut, sent_append] at visible
  have le : (sent c i d (xs ++ [x])).length ≤ n := by omega
  refine ⟨le, ?_⟩
  rw [prefix_take visible le, List.take_left,
    Option.map_some, sent_append, List.drop_left]
  simp [sent]

/-- A handler offers the copied bytes, restores the frame, and reports
the cumulative number of completed writes. Observation ends at the device
register bank. No progress is required of any individual attempt. -/
theorem execute {p : Platform} {i : CpuId} {space : Privilege.Space} {priv : Region}
    {s : LinkedBlock.State p} {a : Arch.X86.State} {stub : Binary.Chunks}
    {ms : List Binary.Stub.Move} {entry : Nat}
    (start : Entry space s i a stub ms entry)
    (m : Memory.State p .sc) (ram : m.memory = s.memory)
    {site : UserCopy.Site} (copy : UserCopy.Verified site m.memory)
    (sep : Separate space (tlb s i) priv) (dst sender : UserCopy.Window)
    (c : Config) (d : DeviceId) (valid : c.valid = true)
    (attempts : List (List Trace)) (rest : List UInt8)
    (z : DMA.State p (c.registerBank true).spec) (empty : z.bus d = [])
    (cfg : Arch.X86.Config) (w : LinkedBlock.State p) (pa next : Nat) :
    let b := Binary.Stub.shuffle ms a
    let q := request space (tlb s i) b dst
    let r := UserCopy.run q m.memory (count b)
    let seen := sent c i d attempts
    CopyBounds priv b dst →
    UserCopy.Protected q (count b) site.text 2 → UserCopy.Protected q (count b) site.record 12 →
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PostedRetry.check c i d sender r attempts = some rest → z.memory = r.ram →
    w.memory = r.ram → Saved b (w.cpus i).arch →
    (cpu w i).regs.get .rax = BitVec.ofNat 64 seen.length →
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
    prefixBytes space (tlb s i) s.memory b r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    ∃ f u, PostedRetry.Drained c i d z attempts f ∧
      Steps (DMA.machine p (c.registerBank true).spec) z attempts.flatten.flatten f ∧
      f.bus d = [] ∧ f.memory = w.memory ∧
      f.devices d = seen.foldl (applyByte c) (z.devices d) ∧
      (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u ∧
      u.memory = f.memory ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
      ((cpu u i).regs.get .rax).toNat = seen.length ∧
      prefixBytes space (tlb u i) u.memory (u.cpus i).arch r.done = some (seen ++ rest) ∧
      prefixBytes space (tlb u i) u.memory (u.cpus i).arch
        ((cpu u i).regs.get .rax).toNat = some seen ∧
      ∀ xs x ys, attempts = xs ++ [x] ++ ys →
        PostedRetry.check c i d sender r (xs ++ [x]) = some (sent c i d ys ++ rest) ∧
        (sent c i d (xs ++ [x])).length ≤ ((cpu u i).regs.get .rax).toNat ∧
        (prefixBytes space (tlb u i) u.memory (u.cpus i).arch (sent c i d (xs ++ [x])).length).map
          (List.drop (sent c i d xs).length) = some (observe c i d x.flatten) := by
  intro b q r seen bounds text table alias accepted same exitRam saved result running kernel
    enabled canonical mapped fetched back separate mapping
  obtain ⟨ok, recover, path, read, size, cuts, f, drained, dma, clear, finalRam, bank, leave⟩ :=
    PostedRetryReturn.execute c i d valid m copy sep bounds text table sender attempts rest
      alias accepted z same empty
  obtain ⟨u, ret, mode, pc, amount, full, visible⟩ :=
    leave cfg w (exitRam.trans finalRam.symm) saved result running kernel enabled canonical
      pa next mapped fetched back separate mapping
  refine ⟨enter_copy start m ram dst, ok, recover, path, ?_, size, f, u, drained, dma, clear,
    finalRam.trans exitRam.symm, bank, ret, ?_, mode, pc, amount, full, visible, ?_⟩
  · rw [← ram]
    exact read
  · rw [finalRam, ← exitRam]
    obtain ⟨_, _, _, _, _, rfl⟩ := ret
    rfl
  · intro xs x ys cut
    exact ⟨(cuts (xs ++ [x]) ys cut).2.1, slice visible amount xs x ys cut⟩

end Solver.EndToEnd.PostedRetryRoundtrip
