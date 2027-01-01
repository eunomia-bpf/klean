import Solver.Isa.Refinement

/-! Long-mode MSR transfer followed by a 32-bit status clear. The platform
selects success or a general protection fault at the transfer. A fault
transfers control to the gate without executing the XOR. Handler recovery,
MSR availability and side effects beyond register storage, physical frame
layout, register allocation and binding to linked code remain external. -/
namespace Solver.Isa.MsrStatus
open Solver.Core Solver.Machine.Arch.X86 EnvSpec
open X86 (Cpu Val GPR)

inductive Direction where
  | read | write

namespace Direction

def status : Direction → GPR
  | .read => .rsi
  | .write => .rax

def bytes : Direction → List (BitVec 8)
  | .read => [0x0f, 0x32, 0x31, 0xf6]
  | .write => [0x0f, 0x30, 0x31, 0xc0]

def transfer (dir : Direction) (r : MSR) : Op :=
  match dir with
  | .read => .rdmsr r
  | .write => .wrmsr r

def event (dir : Direction) (cfg : Config) (i : CpuId) (r : MSR) (a : State) : Event :=
  match dir with
  | .read => .readSysReg i (cfg.msrTag r) (a.read r).toNat.toUInt64
  | .write => .writeSysReg i (cfg.msrTag r)
      ((a.isa.getReg .d .rdx <<< 32) ||| a.isa.getReg .d .rax).toNat.toUInt64

end Direction

def xorInstr (r : GPR) : X86.Instr := ⟨.bin .xor .d (.reg r) (.reg r), 2⟩

def clear (r : GPR) (cpu : Cpu) : Cpu :=
  let (af, t) := cpu.undefBit
  ((t.setFlags (X86.Flags.logic .d 0 af cpu.flags)).setReg .d r 0).advance 2

theorem clear_checked (r : GPR) :
    Klean.Isa.IsaDischarge.x86 [xorInstr r] (clear r) := by
  apply Klean.Isa.IsaDischarge.x86_one
  intro cpu live
  refine ⟨?_, live⟩
  simp [X86.step, live, xorInstr, X86.wellFormed2, X86.Operand.isMem,
    X86.Cpu.readOperand, X86.Cpu.writeOperand, clear, X86.Cpu.advance, X86.Value.trunc]
  <;> rfl

variable {p : Platform}

/-- The caller supplies the gate for a refused access. The selector and
privilege checks apply to both outcomes of this ring-zero fragment. -/
structure Site where
  dir : Direction
  cfg : Config
  reg : MSR
  pc : Val
  fault : State → Option Gate
  asm : Asm.Site

namespace Site

def ready (x : Site) (a : State) : Prop :=
  a.isa.stopped = false ∧ a.mode = .kernel ∧ (a.isa.getReg .d .rcx).toNat = x.cfg.msrTag x.reg

def first (x : Site) (i : CpuId) (c : CpuState (platform p)) :
    Label × CpuState (platform p) :=
  match x.fault c.arch with
  | none => execute x.cfg i c (x.dir.transfer x.reg)
  | some g => (.vis (.exceptionEnter i 13 0), { c with arch := enter c.arch g 13 (some 0) })

def code (x : Site) (i : CpuId) (f : Cpu → Cpu) : CpuRule (platform p) :=
  fun j c l d =>
    let a : State := c.arch
    j = i ∧ if a.isa.rip = x.pc then x.ready a ∧ x.first i c = (l, d)
    else a.isa.rip = x.pc + 2 ∧ x86Rule x.asm f j c l d

def machine (x : Site) (i : CpuId) : MachineSemantics (platform p) :=
  CpuRule.machine (x.code i (X86.step (xorInstr x.dir.status)))

def simulation (x : Site) (i : CpuId) :
    ForwardSim (x.machine (p := p) i)
      (CpuRule.machine (x.code (p := p) i (clear x.dir.status))) some :=
  CpuRule.refine (by
    rintro j c l d ⟨same, h⟩
    refine ⟨same, ?_⟩
    split at h <;> rename_i eq
    · rw [ite_eq_left eq]
      exact h
    · rw [ite_eq_right eq]
      exact ⟨h.1, (x86_effect x.asm (clear_checked _) j c l d h.2).1⟩)

theorem refused (x : Site) (i : CpuId) (s : MachineState (platform p)) (g : Gate)
    (atPC : ((s.cpus i).arch : State).isa.rip = x.pc)
    (denied : x.fault (s.cpus i).arch = some g) (l : Label) (t : MachineState (platform p)) :
    (x.machine i).step s l t ↔ x.ready (s.cpus i).arch ∧ l = .vis (.exceptionEnter i 13 0) ∧
      t = replaceCpu s i { s.cpus i with arch := enter (s.cpus i).arch g 13 (some 0) } := by
  constructor
  · rintro ⟨j, d, ⟨rfl, h⟩, rfl⟩
    simp only [atPC, ite_true, first, denied, Prod.mk.injEq] at h
    exact ⟨h.1, h.2.1.symm, by rw [← h.2.2]⟩
  · rintro ⟨ok, rfl, rfl⟩
    exact ⟨i, _, ⟨rfl, by simp only [atPC, ite_true, first, denied]; exact ⟨ok, trivial⟩⟩, rfl⟩

/-- A refused write cannot change any MSR, even one backed by an ISA
segment base. The saved PC names the transfer itself for fault recovery. -/
theorem fault_frame (x : Site) (i : CpuId) {s t : MachineState (platform p)} (g : Gate)
    (atPC : ((s.cpus i).arch : State).isa.rip = x.pc)
    (denied : x.fault (s.cpus i).arch = some g) {l : Label} (h : (x.machine i).step s l t) :
    let a : State := (s.cpus i).arch
    let b : State := (t.cpus i).arch
    l = .vis (.exceptionEnter i 13 0) ∧ b.read = a.read ∧
    b.frames = ⟨a.mode, x.pc, a.isa.regs.get .rsp, flags a, 13, some 0⟩ :: a.frames ∧
    b.isa.rip = g.target ∧ b.shadow = false ∧ (t.cpus i).control = (s.cpus i).control := by
  obtain ⟨_, rfl, rfl⟩ := (x.refused i s g atPC denied l t).mp h
  simp only [replaceCpu, ite_true, ← atPC]
  unfold enter
  cases g.mask <;> refine ⟨trivial, ?_, rfl, rfl, rfl, trivial⟩ <;> funext r <;> cases r <;> rfl

/-- Successful completion clears the status register. For a write the
source EAX is consumed before it becomes the status register. -/
def Result (x : Site) (a b : State) : Prop :=
  b.isa.regs.get x.dir.status = 0 ∧ b.isa.flags.zf = true ∧
  b.isa.rip = a.isa.rip + 2 + 2 ∧ b.isa.stopped = false ∧ b.isa.mem = a.isa.mem ∧
  irqEnabled b = irqEnabled a ∧ b.shadow = false ∧
  match x.dir with
  | .read =>
    b.isa.regs.get .rax = X86.Value.trunc .d (a.read x.reg) ∧
    b.isa.regs.get .rdx = X86.Value.trunc .d (a.read x.reg >>> 32) ∧ b.read = a.read
  | .write =>
    b.read x.reg = (a.isa.getReg .d .rdx <<< 32) ||| a.isa.getReg .d .rax

theorem transfer_result (x : Site) (i : CpuId) (c : CpuState (platform p))
    (live : (c.arch : State).isa.stopped = false) (ok : x.fault c.arch = none) :
    let a : State := c.arch
    let d := (x.first i c).2
    let b : State := d.arch
    (x.first i c).1 = .vis (x.dir.event x.cfg i x.reg a) ∧
      d.control = c.control ∧ d.tlb = c.tlb ∧ d.pending = c.pending ∧
      b.isa.rip = a.isa.rip + 2 ∧ b.isa.stopped = false ∧
      irqEnabled b = irqEnabled a ∧ b.shadow = false ∧
      x.Result a (retire b (clear x.dir.status b.isa)) := by
  simp only [first, ok, Result]
  cases x.dir with
  | read =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, live, rfl, rfl, rfl, rfl, rfl, live, rfl, rfl, rfl,
      rfl, rfl, ?_⟩
    funext r
    cases r <;> rfl
  | write =>
    cases x.reg <;>
      refine ⟨rfl, rfl, rfl, rfl, rfl, live, rfl, rfl, rfl, rfl, rfl, live, rfl, rfl, rfl, ?_⟩ <;> try rfl
    simp [Direction.transfer, execute, State.read, State.write, retire]

def Completion (x : Site) (i : CpuId) (s : MachineState (platform p)) : Prop :=
    let a : State := (s.cpus i).arch
    let l := Label.vis (x.dir.event x.cfg i x.reg a)
    ∃ mid t, (x.machine i).step s l mid ∧
      ((mid.cpus i).arch : State).shadow = false ∧ irqEnabled (mid.cpus i).arch = irqEnabled a ∧
      (x.machine i).step mid (marker x.asm i) t ∧
      Steps (x.machine i) s [l, marker x.asm i] t ∧ x.Result a (t.cpus i).arch ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb ∧
      t.memory = s.memory ∧ ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem success (x : Site) (i : CpuId) (s : MachineState (platform p))
    (atPC : ((s.cpus i).arch : State).isa.rip = x.pc)
    (ready : x.ready (s.cpus i).arch) (ok : x.fault (s.cpus i).arch = none) :
    x.Completion i s := by
  unfold Completion
  intro a l
  let d := (x.first i (s.cpus i)).2
  let mid := replaceCpu s i d
  let b : State := d.arch
  let last := retire b (clear x.dir.status b.isa)
  let t := replaceCpu mid i { d with arch := last }
  obtain ⟨label, ctrl, tlb, _, pc, live, irq, shadow, result⟩ :=
    x.transfer_result i (s.cpus i) ready.1 ok
  have firstStep : (x.machine i).step s l mid := by
    refine ⟨i, d, ⟨rfl, ?_⟩, rfl⟩
    rw [ite_eq_left atPC]
    exact ⟨ready, Prod.ext label rfl⟩
  have hm : mid.cpus i = d := by simp [mid, replaceCpu]
  have next : b.isa.rip = x.pc + 2 := pc.trans (congrArg (· + 2) atPC)
  have ne : b.isa.rip ≠ x.pc := by rw [next]; simp
  have secondStep : (x.machine i).step mid (marker x.asm i) t := by
    refine ⟨i, { d with arch := last }, ⟨rfl, ?_⟩, rfl⟩
    rw [hm, ite_eq_right ne]
    refine ⟨next, live, rfl, ?_⟩
    have eq : X86.step (xorInstr x.dir.status) b.isa = clear x.dir.status b.isa :=
      (clear_checked _ b.isa live).1
    exact congrArg (fun cpu => ({ d with arch := retire b cpu } : CpuState (platform p))) eq.symm
  refine ⟨mid, t, firstStep, ?_, ?_, secondStep, Steps.step firstStep (Steps.single secondStep), ?_⟩
  · rw [hm]; exact shadow
  · rw [hm]; exact irq
  · simp only [t, replaceCpu, ite_true]
    exact ⟨result, ctrl, tlb, rfl, fun j hj => by simp [mid, replaceCpu, hj]⟩

/-- A local execution cannot skip the first instruction or issue the
compiler marker independently. This does not constrain other machines. -/
theorem deterministic (x : Site) (i : CpuId) {s t u : MachineState (platform p)}
    {l m : Label} (h : (x.machine i).step s l t) (k : (x.machine i).step s m u) :
    l = m ∧ t = u := by
  obtain ⟨j, c, ⟨rfl, a⟩, rfl⟩ := h
  obtain ⟨j, d, ⟨rfl, b⟩, rfl⟩ := k
  split at a <;> rename_i eq
  · rw [ite_eq_left eq] at b
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (a.2.symm.trans b.2)
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right eq] at b
    obtain ⟨_, _, rfl, rfl⟩ := a
    obtain ⟨_, _, rfl, rfl⟩ := b
    exact ⟨rfl, rfl⟩

end Site

def Effect (dir : Direction) (encoding : List (BitVec 8)) : Prop :=
  dir.bytes = encoding ∧
  Klean.Isa.System.decode (encoding.take 2) =
    some (match dir with | .read => .rdmsr | .write => .wrmsr) ∧
  ∀ {base : Platform} (x : Site) (i : CpuId) (s : MachineState (platform base)),
    x.dir = dir → ((s.cpus i).arch : State).isa.rip = x.pc → x.ready (s.cpus i).arch →
    match x.fault (s.cpus i).arch with
    | none => x.Completion i s
    | some g => ∀ l t, (x.machine i).step s l t ↔ l = .vis (.exceptionEnter i 13 0) ∧
        t = replaceCpu s i { s.cpus i with arch := enter (s.cpus i).arch g 13 (some 0) }

theorem effect (dir : Direction) {encoding : List (BitVec 8)} (enc : dir.bytes = encoding) :
    Effect dir encoding := by
  subst encoding
  refine ⟨rfl, by cases dir <;> rfl, ?_⟩
  intro base x i s _ pc ready
  cases h : x.fault (s.cpus i).arch with
  | none => exact x.success i s pc ready h
  | some g =>
    intro l t
    rw [x.refused i s g pc h, and_iff_right ready]

end Solver.Isa.MsrStatus
