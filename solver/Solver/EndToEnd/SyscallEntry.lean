import Solver.Binary
import Solver.Machine.Privilege
import Solver.EndToEnd.TranslatedBlock

/-! Successful long-mode transfers. The stub uses non-allocating fetches
through the current user translation view. The handler retains that TLB
and runs with supervisor permissions. Data operands still use the ISA
virtual store. Linking data accesses and proving the handler's saved
register contract are separate obligations. -/
namespace Solver.EndToEnd.SyscallEntry
open Solver.Core Solver.Binary Solver.Machine Solver.Machine.Privilege _root_.X86
open Solver.Machine.Arch.X86 (State syscall sysret)
open LinkedBlock (code cpu)
open TranslatedBlock (tlb readText Maps read_mapped)

variable {p : Platform} {i : CpuId} {space : Privilege.Space}

/-- The same proposed cuts as the linked summary, now fetched through
effective user translations, with exact decoding of the resulting bytes. -/
def select (space : Privilege.Space) (cache : Tlb) (cuts : List Slice) : Select := fun m pc op =>
  ∃ x ∈ cuts, x.pc = pc ∧ ∃ raw last,
    readText space.user m (space.restrict cache) pc x.bytes.length =
      some (List.map UInt8.toBitVec raw, last) ∧ decode raw = some op

def BoundText (space : Privilege.Space) (cache : Tlb) (m : PhysicalMemory) (cuts : List Slice) : Prop :=
  ∀ x ∈ cuts, ∃ pa, Maps space.user (space.restrict cache) x.pc pa x.bytes.length ∧
    Image.fetch m pa x.bytes.length = x.bytes

/-- Bind each proposed cut to an executable window in the physical ELF
load image. Other mappings can coexist in the same physical store. -/
theorem linked {file : ByteArray} {img : Image.Image} {cuts : List Slice}
    {cache : Tlb} (before : PhysicalMemory)
    (parsed : Image.parse file true = some img)
    (windows : ∀ x ∈ cuts, ∃ pa, Maps space.user (space.restrict cache) x.pc pa x.bytes.length ∧
      Image.window img (fun a => (Image.find img a).any (·.exec)) pa x.bytes.length =
        some x.bytes) :
    BoundText space cache (Image.load img before) cuts := by
  have loaded := Image.load_loaded (Image.parse_check parsed) before
  intro x hx
  obtain ⟨pa, maps, bytes⟩ := windows x hx
  exact ⟨pa, maps, (loaded.sealed _).fetch_eq bytes⟩

def stubMachine (p : Platform) (space : Privilege.Space) (cache : Tlb) (cuts : List Slice) :
    MachineSemantics (LinkedBlock.platform p) :=
  Binary.machine (LinkedBlock.platform p) (select space cache cuts)

theorem translated {cuts : List Slice} {g : Graph} {a z : State} {tr : Trace}
    (lifted : lift cuts = some g) (path : Path g i a tr z)
    {s : LinkedBlock.State p} (start : (s.cpus i).arch = a)
    (bound : BoundText space (tlb s i) s.memory cuts) :
    ∃ t : LinkedBlock.State p, Steps (stubMachine p space (tlb s i) cuts) s tr t ∧
      (t.cpus i).arch = z ∧ t.memory = s.memory ∧ tlb t i = tlb s i ∧ code t i = code s i := by
  induction path generalizing s with
  | done => exact ⟨s, .refl _, start, rfl, rfl, rfl⟩
  | @next a b z l tr op atPC live eq _ ih =>
    obtain ⟨x, hx, pc, dec⟩ := (lift_exact lifted _ _).mp atPC
    obtain ⟨pa, maps, bytes⟩ := bound x hx
    obtain ⟨last, got⟩ := read_mapped s.memory maps
    rw [bytes, pc] at got
    let u := replaceCpu s i { s.cpus i with arch := b }
    have one : (stubMachine p space (tlb s i) cuts).step s l u := by
      refine ⟨i, op, ?_⟩
      simp only [start, eq]
      exact ⟨⟨x, hx, pc, x.bytes, last, got, dec⟩, live, trivial, rfl⟩
    have cache : tlb u i = tlb s i := by funext v; simp [u, TranslatedBlock.tlb, replaceCpu]
    obtain ⟨t, rest, arch, ram, same, control⟩ := ih (s := u)
      (by simp [u, replaceCpu]; rfl) (by rw [cache]; exact bound)
    rw [cache] at rest same
    exact ⟨t, .step one rest, arch, ram, same, control.trans (by simp [u, code, replaceCpu]; rfl)⟩

def args (a : State) : Val × Val × Val × Val :=
  (a.isa.regs.get .rax, a.isa.regs.get .rdi, a.isa.regs.get .rsi, a.isa.regs.get .rdx)

theorem shuffle_frame (ms : List Stub.Move) (a : State) :
    let b := Stub.shuffle ms a
    b.mode = a.mode ∧ b.read .lstar = a.read .lstar ∧ b.isa.stopped = a.isa.stopped := by
  induction ms generalizing a with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons m ms ih =>
    rcases m with ⟨sz, dst, src, len⟩
    cases src <;> exact ih _

/-- A nonempty handler block checked at LSTAR, in the very state reached
by executing the decoded register shuffle and trap. -/
theorem enter {s : LinkedBlock.State p} {chunks : Chunks} {ms : List Stub.Move}
    {a : State} {pa : Nat} (start : (s.cpus i).arch = a)
    (user : a.mode = .user) (live : a.isa.stopped = false) (sce : (a.read .efer)[0] = true)
    (stub : summarize a.isa.rip.toNat chunks = some (.entry ms))
    (bound : BoundText space (tlb s i) s.memory (layout a.isa.rip.toNat chunks))
    (target : canonical (a.read .lstar) = true)
    (block : LinkedBlock.accept (a.read .lstar).toNat (code s i) = true)
    (maps : Maps space.kernel (tlb s i) (a.read .lstar).toNat pa (code s i).flatten.length)
    (bytes : (Image.fetch s.memory pa (code s i).flatten.length).map UInt8.toBitVec =
      (code s i).flatten) :
    let b := Stub.shuffle ms a
    ∃ t : LinkedBlock.State p, Steps (stubMachine p space (tlb s i) (layout a.isa.rip.toNat chunks))
        s (Stub.trace ms i a) t ∧
      b.mode = .user ∧ (t.cpus i).arch = syscall b ∧ (t.cpus i).arch.mode = .kernel ∧
      (cpu t i).rip = a.read .lstar ∧ canonical (cpu t i).rip = true ∧ args (t.cpus i).arch = args b ∧
      (cpu t i).regs.get .rcx = b.isa.rip + 2 ∧ (cpu t i).regs.get .rsp = b.isa.regs.get .rsp ∧
      t.memory = s.memory ∧ tlb t i = tlb s i ∧ code t i = code s i ∧
      ContractSatisfied (TranslatedBlock.machine p space.kernel i) t
        (TranslatedBlock.contract p space.kernel i) ∧
      ∃ u, Steps (TranslatedBlock.machine p space.kernel i) t
        (List.replicate (code s i).length .tau) u ∧ code u i = [] := by
  obtain ⟨_, lifted⟩ := summarize_sound stub
  rw [BitVec.ofNat_toNat] at lifted
  have path := Stub.enters (g := chain a.isa.rip (Stub.entry ms)) ms i a (List.Subset.refl _) live sce
  obtain ⟨t, steps, arch, ram, cache, control⟩ := translated lifted path start bound
  obtain ⟨⟨_, limit⟩, check⟩ := (Bool.and_eq_true_iff.mp block).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨last, got⟩ := read_mapped s.memory maps
  rw [bytes] at got
  obtain ⟨mode, lstar, active⟩ := shuffle_frame ms a
  have rip : (cpu t i).rip = a.read .lstar := by
    unfold cpu
    rw [arch]
    exact lstar
  have ready : TranslatedBlock.Ready space.kernel t i := by
    simp only [TranslatedBlock.Ready, control, rip, ram, cache]
    refine ⟨check, fun _ => ⟨?_, of_decide_eq_true limit, last, got⟩⟩
    unfold cpu
    rw [arch]
    exact active.trans live
  obtain ⟨u, run, done⟩ := TranslatedBlock.complete ready
  rw [control] at run
  refine ⟨t, steps, mode.trans user, arch, ?_, rip, rip.symm ▸ target, ?_, ?_, ?_,
    ram, cache, control, TranslatedBlock.verified ready, u, run, done⟩
  all_goals simp only [cpu, arch] <;> rfl

open Solver.Isa.Syscall (Direction)

/-- Bind the exit to fetched SYSRETQ bytes and the architectural rule.
As at entry, the fetch need not allocate a new cache entry. -/
def returnMachine (p : Platform) (space : Privilege.Space) (cfg : Arch.X86.Config) (i : CpuId) :
    MachineSemantics (LinkedBlock.platform p) where
  step s l t :=
    let c := cpu s i
    c.stopped = false ∧
    (∃ last, readText space.kernel s.memory (tlb s i) c.rip.toNat
      Direction.leave.bytes.length = some (Direction.leave.bytes, last)) ∧
    (CpuRule.machine (Arch.X86.rule (p := LinkedBlock.platform p) cfg
      (fun j _ op => j = i ∧ op = .sysret))).step s l t

/-- Resume at the saved user PC. Only the handler supplies the result.
No supervisor-only physical byte is visible through the user view. -/
theorem leave (cfg : Arch.X86.Config) {s : LinkedBlock.State p} {trap : State}
    {privatePA : Region} {pa next : Nat}
    (saved : Saved trap (s.cpus i).arch) (live : (cpu s i).stopped = false)
    (kernel : (s.cpus i).arch.mode = .kernel) (sce : ((s.cpus i).arch.read .efer)[0] = true)
    (valid : canonical (trap.isa.rip + 2) = true)
    (maps : Maps space.kernel (tlb s i) (cpu s i).rip.toNat pa Direction.leave.bytes.length)
    (bytes : (Image.fetch s.memory pa Direction.leave.bytes.length).map UInt8.toBitVec =
      Direction.leave.bytes)
    (back : Maps space.user (space.restrict (tlb s i)) (trap.isa.rip + 2).toNat next 1)
    (sep : Separate space (tlb s i) privatePA) :
    ∃ u, (returnMachine p space cfg i).step s (.vis (.syscallReturn i)) u ∧
      (u.cpus i).arch = sysret (s.cpus i).arch ∧ (u.cpus i).arch.mode = .user ∧
      (cpu u i).rip = trap.isa.rip + 2 ∧ (cpu u i).regs.get .rax = (cpu s i).regs.get .rax ∧
      (∀ r, r ≠ GPR.rax → r ≠ GPR.rcx → r ≠ GPR.r11 →
        (cpu u i).regs.get r = trap.isa.regs.get r) ∧
      u.memory = s.memory ∧ (cpu u i).mem = (cpu s i).mem ∧
      userRead space (tlb u i) u.memory ⟨(cpu u i).rip.toNat.toUInt64⟩ =
        some (s.memory next.toUInt64) ∧
      ∀ n, (∀ addr, privatePA addr = false → u.memory addr = n addr) →
        userRead space (tlb u i) u.memory = userRead space (tlb u i) n := by
  obtain ⟨last, got⟩ := read_mapped s.memory maps
  rw [bytes] at got
  let u := replaceCpu s i { s.cpus i with arch := sysret (s.cpus i).arch }
  have arch : (u.cpus i).arch = sysret (s.cpus i).arch := by simp [u, replaceCpu]; rfl
  have cache : tlb u i = tlb s i := by funext v; simp [u, TranslatedBlock.tlb, replaceCpu]
  have ok : Arch.X86.enabled cfg (s.cpus i).arch .sysret := by
    refine ⟨kernel, sce, ?_⟩
    rw [saved .rcx (by decide)]
    exact valid
  obtain ⟨mode, pc, _, result, mem, regs⟩ := resume saved
  have step : (returnMachine p space cfg i).step s (.vis (.syscallReturn i)) u :=
    ⟨live, ⟨last, got⟩, i, _, ⟨.sysret, ⟨rfl, rfl⟩, ok, rfl⟩, rfl⟩
  refine ⟨u, step, arch, ?_⟩
  simp only [cpu, arch, cache, pc]
  refine ⟨mode, trivial, result, regs, rfl, mem, ?_, fun n same => isolated sep same⟩
  unfold userRead
  have hit := back 0 (by decide)
  simp only [Nat.add_zero] at hit
  rw [hit]
  rfl

end Solver.EndToEnd.SyscallEntry
