import Solver.Isa.Refinement

/-! Faultable scalar MOV sites. The platform supplies a permission result
for each byte using the issuing CPU's translation state. A failed probe
enters the page fault gate before any data transfer. The instruction layer
uses local virtual bytes. Physical coherence, non-page exceptions, register
allocation and the handler's choice of retry or fixup remain external. -/
namespace Solver.Isa.FaultMove
open Solver.Core Solver.Machine.Arch.X86 EnvSpec _root_.X86

inductive Direction where
  | load | store

structure Move where
  dir : Direction
  size : Size

/-- Canonical allocation for the assembler replay, with ModRM 00 001 110. -/
def Move.bytes (m : Move) : List (BitVec 8) :=
  let pre : List (BitVec 8) := match m.size with | .w => [0x66] | .q => [0x48] | _ => []
  let op : BitVec 8 := match m.dir with
    | .load => if m.size = .b then 0x8a else 0x8b
    | .store => if m.size = .b then 0x88 else 0x89
  pre ++ [op, 0x0e]

def Move.instr (m : Move) : Instr :=
  let mem := Operand.mem { base := some .rsi }
  let op := match m.dir with
    | .load => X86.Op.mov m.size (.reg .rcx) mem
    | .store => X86.Op.mov m.size mem (.reg .rcx)
  ⟨op, m.bytes.length⟩

def Move.transfer (m : Move) (cpu : Cpu) : Cpu :=
  let addr := cpu.regs.get .rsi
  let b := match m.dir with
    | .load => cpu.setReg m.size .rcx (cpu.readMem m.size addr)
    | .store => cpu.writeMem m.size addr (cpu.getReg m.size .rcx)
  b.advance m.bytes.length

theorem Move.checked (m : Move) :
    Klean.Isa.IsaDischarge.x86 [m.instr] m.transfer := by
  apply Klean.Isa.IsaDischarge.x86_one
  intro s live
  cases m with | mk dir sz =>
    cases dir <;> refine ⟨?_, live⟩ <;>
      simp [instr, transfer, X86.step, live, Cpu.readOperand, Cpu.writeOperand,
        wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Cpu.setRip, Cpu.advance]

structure Fault where
  gate : Gate
  code : Val

abbrev Probe := CpuId → State → Tlb → Direction → VirtAddr → Option Fault

variable {p : Platform}
abbrev Local (p : Platform) := CpuState (platform p)

def address (a : State) (k : Nat) : VirtAddr :=
  ((a.isa.regs.get .rsi) + BitVec.ofNat 64 k).toNat.toUInt64

def Allowed (m : Move) (probe : Probe) (i : CpuId) (c : Local p) : Prop :=
  ∀ k : Fin m.size.bytes, probe i c.arch c.tlb m.dir (address c.arch k) = none

/-- A split access must pass on both pages. Multiple denied bytes allow
any reported failing byte. The compiler marker belongs to completion. -/
def issue (m : Move) (probe : Probe) (site : Asm.Site) (i : CpuId)
    (f : Cpu → Cpu) : CpuRule (platform p) :=
  fun j c l d =>
    let a : State := c.arch
    j = i ∧ a.isa.stopped = false ∧
      ((Allowed m probe i c ∧ l = marker site i ∧ d = { c with arch := retire a (f a.isa) }) ∨
        ∃ (k : Fin m.size.bytes) (fault : Fault),
          probe i a c.tlb m.dir (address a k) = some fault ∧
          l = .vis (.exceptionEnter i 14 fault.code.toNat.toUInt64) ∧
          d = { c with arch := pageFault a fault.gate (address a k) fault.code })

def machine (m : Move) (probe : Probe) (site : Asm.Site) (i : CpuId) :=
  CpuRule.machine (issue (p := p) m probe site i (X86.step m.instr))

def simulation (p : Platform) (m : Move) (probe : Probe) (site : Asm.Site) (i : CpuId) :
    ForwardSim (machine (p := p) m probe site i)
      (CpuRule.machine (issue (p := p) m probe site i m.transfer)) some :=
  CpuRule.refine (by
    rintro j c l d ⟨rfl, live, h⟩
    refine ⟨rfl, live, ?_⟩
    rcases h with ⟨ok, rfl, rfl⟩ | fault
    · exact Or.inl ⟨ok, rfl, congrArg (fun cpu => { c with arch := retire c.arch cpu })
        (m.checked (c.arch : State).isa live).1⟩
    · exact Or.inr fault)

variable (m : Move) (probe : Probe) (site : Asm.Site) (i : CpuId)
  (s : MachineState (platform p))

theorem success (live : ((s.cpus i).arch : State).isa.stopped = false)
    (ok : Allowed m probe i (s.cpus i)) :
    let a : State := (s.cpus i).arch
    ∃ t, (machine m probe site i).step s (marker site i) t ∧
      (t.cpus i).arch = retire a (m.transfer a.isa) ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb := by
  intro a
  refine ⟨_, ⟨i, _, ⟨rfl, live, Or.inl ⟨ok, rfl, rfl⟩⟩, rfl⟩, ?_⟩
  simp only [replaceCpu, ite_true]
  exact ⟨congrArg (retire a) (m.checked a.isa live).1, trivial, trivial⟩

theorem denied (live : ((s.cpus i).arch : State).isa.stopped = false)
    (k : Fin m.size.bytes) (f : Fault)
    (bad : probe i (s.cpus i).arch (s.cpus i).tlb m.dir (address (s.cpus i).arch k) = some f) :
    let a : State := (s.cpus i).arch
    ∃ t, (machine m probe site i).step s (.vis (.exceptionEnter i 14 f.code.toNat.toUInt64)) t ∧
      (t.cpus i).arch = pageFault a f.gate (address a k) f.code := by
  refine ⟨_, ⟨i, _, ⟨rfl, live, Or.inr ⟨k, f, bad, rfl, rfl⟩⟩, rfl⟩, ?_⟩
  simp [replaceCpu]
  rfl

/-- A denied access takes only the page fault gate, whatever the instruction
would have computed. The saved PC is the faulting instruction, CR2 identifies
a denied byte, and the virtual store and operand registers are unchanged. -/
theorem refused (f : Cpu → Cpu) {t : MachineState (platform p)} {l : Label}
    (bad : ¬Allowed m probe i (s.cpus i))
    (h : (CpuRule.machine (issue (p := p) m probe site i f)).step s l t) :
    let a : State := (s.cpus i).arch
    let b : State := (t.cpus i).arch
    (t.cpus i).control = (s.cpus i).control ∧ b.isa.mem = a.isa.mem ∧
    b.isa.regs.get .rax = a.isa.regs.get .rax ∧
    b.isa.regs.get .rcx = a.isa.regs.get .rcx ∧ b.shadow = false ∧
    ∃ (k : Fin m.size.bytes) (fault : Fault),
      probe i a (s.cpus i).tlb m.dir (address a k) = some fault ∧
      l = .vis (.exceptionEnter i 14 fault.code.toNat.toUInt64) ∧
      b.cr .cr2 = (address a k).toBitVec ∧ b.mode = .kernel ∧ b.isa.rip = fault.gate.target ∧
      b.frames.head? =
        some ⟨a.mode, a.isa.rip, a.isa.regs.get .rsp, flags a, 14, some fault.code⟩ := by
  obtain ⟨j, d, ⟨hj, _, step⟩, rfl⟩ := h
  subst j
  rcases step with ⟨ok, _⟩ | ⟨k, fault, hf, rfl, rfl⟩
  · exact (bad ok).elim
  simp only [replaceCpu, ite_true]
  refine ⟨trivial, ?_, ?_, ?_, ?_, k, fault, hf, rfl, fault_frame _ _ _ _⟩ <;>
    unfold pageFault enter <;> cases fault.gate.mask <;> rfl

/-- For every possible transition on a denied access, the saved PC is
the faulting instruction, CR2 identifies a denied byte, and neither
the load destination nor the virtual store has been committed. -/
theorem precise {t : MachineState (platform p)} {l : Label}
    (bad : ¬Allowed m probe i (s.cpus i)) (h : (machine m probe site i).step s l t) :
    let a : State := (s.cpus i).arch
    let b : State := (t.cpus i).arch
    (t.cpus i).control = (s.cpus i).control ∧ b.isa.mem = a.isa.mem ∧
    b.isa.regs.get .rcx = a.isa.regs.get .rcx ∧ b.shadow = false ∧
    ∃ (k : Fin m.size.bytes) (f : Fault),
      probe i a (s.cpus i).tlb m.dir (address a k) = some f ∧
      l = .vis (.exceptionEnter i 14 f.code.toNat.toUInt64) ∧
      b.cr .cr2 = (address a k).toBitVec ∧ b.mode = .kernel ∧ b.isa.rip = f.gate.target ∧
      b.frames.head? = some ⟨a.mode, a.isa.rip, a.isa.regs.get .rsp, flags a, 14, some f.code⟩ :=
  have ⟨control, mem, _, rcx, shadow, fault⟩ :=
    refused m probe site i s (X86.step m.instr) bad h
  ⟨control, mem, rcx, shadow, fault⟩

/-- A fixup changes the saved PC. Returning to the declared successor
requires the handler to supply that frame after removing the error word.
A retry at the original PC does not complete the site. -/
theorem resume (cfg : Config) (a : State) (target code : Val)
    (kernel : ((s.cpus i).arch : State).mode = .kernel)
    (frame : ((s.cpus i).arch : State).frames =
      ⟨a.mode, target, a.isa.regs.get .rsp, flags a, 14, some code⟩ :: a.frames) :
    let R : CpuRule (platform p) := rule cfg (fun j _ op => j = i ∧ op = .iretq)
    ∃ t, Steps (marked (CpuRule.machine R) site i) s
      (if target = a.isa.rip then [.vis (.exceptionReturn i)]
       else siteTrace site i (.vis (.exceptionReturn i))) t ∧
      let b : State := (t.cpus i).arch
      b.isa.rip = target ∧ b.isa.regs.get .rsp = a.isa.regs.get .rsp ∧ b.mode = a.mode ∧
        b.frames = a.frames ∧ irqEnabled b = irqEnabled a ∧ b.shadow = false := by
  intro R
  let f : Frame := ⟨a.mode, target, a.isa.regs.get .rsp, flags a, 14, some code⟩
  let c : Local p := { s.cpus i with arch := iretq (s.cpus i).arch f a.frames }
  have ret : (CpuRule.machine R).step s (.vis (.exceptionReturn i)) (replaceCpu s i c) := by
    refine ⟨i, c, ⟨.iretq, ⟨rfl, rfl⟩, ⟨kernel, by rw [frame]; simp⟩, ?_⟩, rfl⟩
    simp only [execute, frame]
    rfl
  refine ⟨replaceCpu s i c, ?_, ?_⟩
  · split
    · exact Steps.single (Or.inl ret)
    · exact marked_steps site i ret
  · simp [replaceCpu, c, f, iretq, restore, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
      Value.writeView, irqEnabled, flags_if]

def Effect (op : Move) (encoding : List (BitVec 8)) : Prop :=
  op.bytes = encoding ∧ Klean.Isa.IsaDischarge.x86 [op.instr] op.transfer ∧
  ∀ (base : Platform) (check : Probe) (site : Asm.Site) (cpu : CpuId),
    ∀ {s t : MachineState (platform base)} {tr : Trace},
      Steps (machine op check site cpu) s tr t →
      Steps (CpuRule.machine (issue op check site cpu op.transfer)) s tr t

theorem effect {encoding : List (BitVec 8)} (enc : m.bytes = encoding) : Effect m encoding := by
  refine ⟨enc, m.checked, ?_⟩
  intro base check asm cpu s t tr path
  obtain ⟨_, steps, rfl⟩ :=
    (simulation base m check asm cpu).sound_steps path (s₂ := s) rfl
  have keep : mapTrace some tr = tr := by
    clear path steps
    induction tr <;> simp_all [mapTrace]
  rwa [keep] at steps

end Solver.Isa.FaultMove
