import Solver.Machine.Arch.X86

/-! Long-mode PKRU and ordinary data accesses to user pages. The platform
supplies a valid CR4, the effective cached page attributes, gate and register
event tag. Instruction access faults (#UD/#GP), context switches and extended
state restore require separate transitions. -/
namespace Solver.Machine.Arch.X86.ProtectionKey
open Solver.Core _root_.X86

/-- PKRU is per logical CPU and separate from the MSR file. -/
structure Context extends State where
  pkru : BitVec 32

def keyed (p : Platform) : Platform :=
  { platform p with ArchState := Context }

inductive Instruction where
  | rdpkru | wrpkru
  deriving DecidableEq

def decode : List (BitVec 8) → Option Instruction
  | [0x0f, 0x01, 0xee] => some .rdpkru
  | [0x0f, 0x01, 0xef] => some .wrpkru
  | _ => none

def low (a : Context) (r : GPR) : BitVec 32 := (a.isa.regs.get r).truncate 32

/-- Both privilege levels can execute these instructions. Only the low
halves of the input registers participate in the checks. -/
def ready (op : Instruction) (a : Context) : Bool :=
  !a.isa.stopped && (a.cr .cr4)[22] && low a .rcx == 0 &&
    (op == .rdpkru || low a .rdx == 0)

def event (tag : Nat) (i : CpuId) (a : Context) : Instruction → Event
  | .rdpkru => .readSysReg i tag a.pkru.toNat.toUInt64
  | .wrpkru => .writeSysReg i tag (low a .rax).toNat.toUInt64

def finish (a : Context) : Instruction → Context
  | .rdpkru =>
    let cpu := (a.isa.setReg .d .rax (a.pkru.zeroExtend 64)).setReg .d .rdx 0
    ⟨retire a.toState (cpu.advance 3), a.pkru⟩
  | .wrpkru => ⟨retire a.toState (a.isa.advance 3), low a .rax⟩

def Result (op : Instruction) (a b : Context) : Prop :=
  b.toState = { a.toState with
    shadow := false
    isa := { a.isa with rip := a.isa.rip + 3, regs := b.isa.regs } } ∧
  match op with
  | .rdpkru => b.pkru = a.pkru ∧
      b.isa.regs = (a.isa.regs.set .rax (a.pkru.zeroExtend 64)).set .rdx 0
  | .wrpkru => b.pkru = low a .rax ∧ b.isa.regs = a.isa.regs

theorem finish_result (op : Instruction) (a : Context) : Result op a (finish a op) := by
  cases op <;> refine ⟨rfl, rfl, ?_⟩
  · simp [finish, retire, Cpu.advance, Cpu.setReg, Value.writeView, Value.trunc, Size.mask]
    have mask : (a.pkru.setWidth 64 &&& 0xffffffff#64) = a.pkru.setWidth 64 := by
      change a.pkru.setWidth 64 &&& (BitVec.allOnes 32).setWidth 64 = _
      rw [← BitVec.setWidth_and, BitVec.and_allOnes]
    rw [mask]
  · rfl

variable {p : Platform}

def instruction (tag : Nat) (bytes : List (BitVec 8)) : CpuRule (keyed p) :=
  fun i c l d => ∃ op, decode bytes = some op ∧ ready op c.arch = true ∧
    l = .vis (event tag i c.arch op) ∧ d = { c with arch := finish c.arch op }

def contract (tag : Nat) (op : Instruction) : CpuRule (keyed p) :=
  fun i c l d => ready op c.arch = true ∧ l = .vis (event tag i c.arch op) ∧
    Result op c.arch d.arch ∧ d.control = c.control ∧ d.tlb = c.tlb ∧ d.pending = c.pending

theorem refine {tag : Nat} {op : Instruction} {bytes : List (BitVec 8)}
    (h : decode bytes = some op) (i : CpuId) (c : CpuState (keyed p)) (l : Label) (d)
    (step : instruction tag bytes i c l d) : contract tag op i c l d := by
  obtain ⟨o, ho, ok, label, rfl⟩ := step
  obtain rfl := Option.some.inj (ho.symm.trans h)
  exact ⟨ok, label, finish_result o _, rfl, rfl, rfl⟩

def simulation (p : Platform) (tag : Nat) {op : Instruction} {bytes : List (BitVec 8)}
    (h : decode bytes = some op) :
    ForwardSim (CpuRule.machine (instruction (p := p) tag bytes))
      (CpuRule.machine (contract (p := p) tag op)) some :=
  CpuRule.refine (refine h)

/-- AD blocks both directions. WD respects supervisor write protection.
The caller selects a user page and an ordinary data read or write. -/
def denied (a : Context) (key : Fin 16) (write : Bool) : Bool :=
  let n := 2 * key.val
  (a.cr .cr4)[22] && (a.pkru.getLsbD n ||
    (write && (decide (a.mode = .user) || (a.cr .cr0)[16]) && a.pkru.getLsbD (n + 1)))

def errorCode (m : Mode) (write : Bool) : Val :=
  0x21 ||| (if write then 2 else 0) ||| (if m = .user then 4 else 0)

/-- One byte of an otherwise permitted user-page data access on a TLB hit.
The supplied key belongs to this translation, including for a stale entry.
The underlying memory step is available only on the permitted branch. -/
def access (memory : MachineSemantics (keyed p)) (i : CpuId) (va : VirtAddr)
    (key : Fin 16) (write : Bool) (g : Gate) : MachineSemantics (keyed p) where
  step s l t :=
    let c := s.cpus i
    let a : Context := c.arch
    ∃ pa, c.tlb va = some pa ∧ a.isa.stopped = false ∧
      if denied a key write then
        let code := errorCode a.mode write
        l = .vis (.exceptionEnter i 14 code.toNat.toUInt64) ∧
        t = replaceCpu s i { c with arch := { a with toState := pageFault a.toState g va code } }
      else
        (∃ (v : UInt8) (ord : MemOrder), l = .vis (if write then .memWrite i .normal pa 1 v.toUInt64 ord
                                          else .memRead i .normal pa 1 v.toUInt64 ord)) ∧
        memory.step s l t

theorem denied_fault (memory : MachineSemantics (keyed p)) (i : CpuId) (va : VirtAddr)
    (key : Fin 16) (write : Bool) (g : Gate) {s : MachineState (keyed p)}
    (block : denied (s.cpus i).arch key write = true)
    {l t} (h : (access memory i va key write g).step s l t) :
    let a : Context := (s.cpus i).arch
    let b : Context := (t.cpus i).arch
    let code := errorCode a.mode write
    l = .vis (.exceptionEnter i 14 code.toNat.toUInt64) ∧
    b.cr .cr2 = va.toBitVec ∧ b.mode = .kernel ∧ b.isa.rip = g.target ∧
    b.frames.head? = some ⟨a.mode, a.isa.rip, a.isa.regs.get .rsp, flags a.toState, 14, some code⟩ ∧
    b.pkru = a.pkru ∧ t.memory = s.memory ∧ t.memorySys = s.memorySys ∧
    (t.cpus i).control = (s.cpus i).control := by
  obtain ⟨_, _, _, h⟩ := h
  simp only [block, ite_true] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [replaceCpu, ite_true]
  have f := fault_frame ((s.cpus i).arch : Context).toState g va
    (errorCode ((s.cpus i).arch : Context).mode write)
  exact ⟨trivial, f.1, f.2.1, f.2.2.1, f.2.2.2, trivial, trivial, trivial, trivial⟩

/-- A completed WRPKRU takes effect on the next access, even when the
translation was already cached. An AD bit from EAX suffices for either
direction, without assumptions on the previous rights or memory response. -/
theorem write_then_fault (memory : MachineSemantics (keyed p)) (tag : Nat)
    (i : CpuId) (va : VirtAddr) (pa : PhysAddr) (key : Fin 16) (write : Bool) (g : Gate)
    (s : MachineState (keyed p))
    (ok : ready .wrpkru (s.cpus i).arch = true)
    (hit : (s.cpus i).tlb va = some pa)
    (ad : (low (s.cpus i).arch .rax).getLsbD (2 * key.val) = true) :
    let a : Context := (s.cpus i).arch
    let code := errorCode a.mode write
    let M := access memory i va key write g
    ∃ u t, (CpuRule.machine (instruction tag [0x0f, 0x01, 0xef])).step s
        (.vis (event tag i a .wrpkru)) u ∧
      M.step u (.vis (.exceptionEnter i 14 code.toNat.toUInt64)) t ∧
      ((t.cpus i).arch : Context).cr .cr2 = va.toBitVec ∧
      (∀ l v, M.step u l v → l = .vis (.exceptionEnter i 14 code.toNat.toUInt64) ∧ v = t) := by
  intro a code M
  let next := finish a .wrpkru
  let u := replaceCpu s i { s.cpus i with arch := next }
  have hu : u.cpus i = { s.cpus i with arch := next } := by simp [u, replaceCpu]
  have h := ok
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true'] at h
  have block : denied (u.cpus i).arch key write = true := by
    rw [hu]
    simp [denied, next, finish, retire, a, ad, h.1.1.2]
  let t := replaceCpu u i { u.cpus i with arch :=
    { next with toState := pageFault next.toState g va code } }
  have path : M.step u (.vis (.exceptionEnter i 14 code.toNat.toUInt64)) t := by
    refine ⟨pa, by rw [hu]; exact hit, by rw [hu]; exact h.1.1.1, ?_⟩
    simp only [block, ite_true]
    simp only [hu, t]
    exact ⟨rfl, rfl⟩
  refine ⟨u, t, ⟨i, _, ⟨.wrpkru, rfl, ok, rfl, rfl⟩, rfl⟩, path,
    (denied_fault memory i va key write g block path).2.1, ?_⟩
  rintro l v ⟨_, _, _, step⟩
  simp only [block, ite_true] at step
  simp only [t, hu] at step ⊢
  exact step

end Solver.Machine.Arch.X86.ProtectionKey
