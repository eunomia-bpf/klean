import Solver.EndToEnd.PostedCopy
import Solver.EndToEnd.WritePath

/-! Posted writes at a system call return. The handler offers the completed
copy prefix to the sender and supplies the result register. The physical
copy, posted device and SYSRET executions share RAM. Control flow between
these sites and transmission beyond the device bank remain open. -/
namespace Solver.EndToEnd.PostedReturn
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu)

private theorem mapM_take {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (read : xs.mapM f = some ys) (k : Nat) :
    (xs.take k).mapM f = some (ys.take k) := by
  induction xs generalizing ys k with
  | nil => simp [List.mapM_nil] at read; subst ys; simp
  | cons x xs ih =>
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp [List.mapM_cons, hx, ht] at read
    subst ys
    cases k with
    | zero => rfl
    | succ k => simp [List.mapM_cons, hx, ih ht k]

/-- Reading fewer bytes through the returned translations gives the
corresponding initial segment, even if the full request would fault. -/
theorem prefix_take {space : Privilege.Space} {entries : Tlb} {m : PhysicalMemory}
    {a : Arch.X86.State} {n k : Nat} {bs : List UInt8}
    (read : prefixBytes space entries m a n = some bs) (le : k ≤ n) :
    prefixBytes space entries m a k = some (bs.take k) := by
  unfold prefixBytes at *
  simpa only [List.take_range, Nat.min_eq_left le] using mapM_take read k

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
      ∀ (cfg : Arch.X86.Config) (w : LinkedBlock.State p),
        w.memory = t.memory → Saved b (w.cpus i).arch →
        (cpu w i).regs.get .rax = BitVec.ofNat 64 seen.length →
        (cpu w i).stopped = false → (w.cpus i).arch.mode = .kernel →
        ((w.cpus i).arch.read .efer)[0] = true → _root_.X86.canonical (b.isa.rip + 2) = true →
        ∀ pa next : Nat,
        Maps space.kernel (tlb w i) (cpu w i).rip.toNat pa Isa.Syscall.Direction.leave.bytes.length →
        (Image.fetch w.memory pa Isa.Syscall.Direction.leave.bytes.length).map UInt8.toBitVec =
          Isa.Syscall.Direction.leave.bytes →
        Maps space.user (space.restrict (tlb w i)) (b.isa.rip + 2).toNat next 1 →
        Separate space (tlb w i) priv → SamePrefixMapping space entries (tlb w i) b r.done →
        ∃ u, (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u ∧
          (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
          ((cpu u i).regs.get .rax).toNat = seen.length ∧
          prefixBytes space (tlb u i) u.memory (u.cpus i).arch r.done = some (seen ++ rest) ∧
          prefixBytes space (tlb u i) u.memory (u.cpus i).arch
            ((cpu u i).regs.get .rax).toNat = some seen := by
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
  have bound : seen.length ≤ r.done := size ▸ Nat.le_add_right _ _
  have fit : seen.length < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans bound ok.bound) (b.isa.regs.get .rdx).isLt
  refine ⟨ok, recover, ⟨path, steps, len⟩, read, size, t, run, drained, mem.trans same, bank, ?_⟩
  intro cfg w ram saved result live kernel sce validPC pa next maps bytes back separate mapping
  obtain ⟨u, step, _, mode, pc, rax, _⟩ :=
    SyscallEntry.leave (space := space) (i := i) cfg saved live kernel sce validPC maps bytes back separate
  have amount : ((cpu u i).regs.get .rax).toNat = seen.length := by
    rw [rax, result, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have visible := returned (ram.trans (mem.trans same)) saved step mapping
  refine ⟨u, step, mode, pc, amount, visible, ?_⟩
  rw [amount, prefix_take visible bound, List.take_left]

end Solver.EndToEnd.PostedReturn
