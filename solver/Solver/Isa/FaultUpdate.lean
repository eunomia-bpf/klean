import Solver.Isa.FaultMove

/-! Faultable exchange, exchange-and-add and compare-exchange sites. Each one
reads and writes the same operand, so every byte is probed for a store before
any part of the instruction commits, including a compare that fails. The probe,
success and page fault rules are those of `FaultMove`. Atomicity under
interference, physical coherence, register allocation and the handler's
recovery remain external. -/
namespace Solver.Isa.FaultUpdate
open Solver.Core Solver.Machine.Arch.X86 EnvSpec _root_.X86

inductive Kind where
  | xchg | xadd | cmpxchg
deriving DecidableEq

structure Update where
  kind : Kind
  size : Size

/-- Canonical allocation for the assembler replay: the operand is `(%rsi)` and
the register source is RCX. XCHG locks memory without a prefix. -/
def Update.bytes (u : Update) : List (BitVec 8) :=
  let osize : List (BitVec 8) := if u.size = .w then [0x66] else []
  let lock : List (BitVec 8) := if u.kind = .xchg then [] else [0xf0]
  let rex : List (BitVec 8) := if u.size = .q then [0x48] else []
  let opcode : List (BitVec 8) := match u.kind with
    | .xchg => [if u.size = .b then 0x86 else 0x87]
    | .xadd => [0x0f, if u.size = .b then 0xc0 else 0xc1]
    | .cmpxchg => [0x0f, if u.size = .b then 0xb0 else 0xb1]
  osize ++ lock ++ rex ++ opcode ++ [0x0e]

def Update.instr (u : Update) : Instr :=
  let mem := Operand.mem { base := some .rsi, lock := decide (u.kind ≠ .xchg) }
  let op := match u.kind with
    | .xchg => X86.Op.xchg u.size mem (.reg .rcx)
    | .xadd => X86.Op.xadd u.size mem .rcx
    | .cmpxchg => X86.Op.cmpxchg u.size mem .rcx
  ⟨op, u.bytes.length⟩

/-- Registers, flags and the local store after a permitted access. -/
def Update.transfer (u : Update) (cpu : Cpu) : Cpu :=
  let addr := cpu.regs.get .rsi
  let old := cpu.readMem u.size addr
  let src := cpu.getReg u.size .rcx
  let acc := cpu.getReg u.size .rax
  let b := match u.kind with
    | .xchg => (cpu.writeMem u.size addr src).setReg u.size .rcx old
    | .xadd =>
      ((cpu.setFlags (Flags.add u.size old src cpu.flags)).setReg u.size .rcx old).writeMem
        u.size addr (Flags.addResult u.size old src)
    | .cmpxchg =>
      let c := cpu.setFlags (Flags.sub u.size acc old cpu.flags)
      if Value.trunc u.size acc == Value.trunc u.size old then c.writeMem u.size addr src
      else c.setReg u.size .rax old
  b.advance u.bytes.length

/-- The write permissions required before the instruction can retire. -/
def Update.access (u : Update) : FaultMove.Move := ⟨.store, u.size⟩

private theorem base_kept (s : Cpu) (sz : Size) (v : Val) :
    (s.setReg sz .rcx v).regs.get .rsi = s.regs.get .rsi := by
  simp [Cpu.setReg, Regs.get_set_ne]

private theorem source_kept (s : Cpu) (sz : Size) (f : Flags) :
    (s.setFlags f).getReg sz .rcx = s.getReg sz .rcx := rfl

theorem Update.checked (u : Update) :
    Klean.Isa.IsaDischarge.x86 [u.instr] u.transfer := by
  apply Klean.Isa.IsaDischarge.x86_one
  intro s live
  cases u with | mk kind sz =>
    cases kind
    case cmpxchg =>
      by_cases eq : Value.trunc sz (s.getReg sz .rax) =
          Value.trunc sz (s.readMem sz (s.regs.get .rsi))
      all_goals
        refine ⟨?_, ?_⟩
        · simp [instr, transfer, X86.step, X86.Op.lockIllegal, live, Cpu.readOperand,
            Cpu.writeOperand, Operand.isImm, Operand.isMem, Ea.addr, Ea.offset, Cpu.setRip, Cpu.advance, source_kept, eq]
        · simp only [transfer, beq_iff_eq, eq, ite_true, ite_false]
          exact live
    all_goals
      refine ⟨?_, live⟩
      simp [instr, transfer, X86.step, X86.Op.lockIllegal, live, Cpu.readOperand,
        Cpu.writeOperand, wellFormed2, Operand.isMem, Operand.isImm, Ea.addr, Ea.offset,
        Cpu.setRip, Cpu.advance, base_kept]

variable {p : Platform}

def machine (u : Update) (probe : FaultMove.Probe) (site : Asm.Site) (i : CpuId) :=
  CpuRule.machine (FaultMove.issue (p := p) u.access probe site i (X86.step u.instr))

def simulation (p : Platform) (u : Update) (probe : FaultMove.Probe) (site : Asm.Site)
    (i : CpuId) :
    ForwardSim (machine (p := p) u probe site i)
      (CpuRule.machine (FaultMove.issue (p := p) u.access probe site i u.transfer)) some :=
  CpuRule.refine (by
    rintro j c l d ⟨rfl, live, h⟩
    refine ⟨rfl, live, ?_⟩
    rcases h with ⟨ok, rfl, rfl⟩ | fault
    · exact Or.inl ⟨ok, rfl, congrArg (fun cpu => { c with arch := retire c.arch cpu })
        (u.checked (c.arch : State).isa live).1⟩
    · exact Or.inr fault)

variable (u : Update) (probe : FaultMove.Probe) (site : Asm.Site) (i : CpuId)
  (s : MachineState (platform p))

theorem success (live : ((s.cpus i).arch : State).isa.stopped = false)
    (ok : FaultMove.Allowed u.access probe i (s.cpus i)) :
    let a : State := (s.cpus i).arch
    ∃ t, (machine u probe site i).step s (marker site i) t ∧
      (t.cpus i).arch = retire a (u.transfer a.isa) ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb := by
  intro a
  refine ⟨_, ⟨i, _, ⟨rfl, live, Or.inl ⟨ok, rfl, rfl⟩⟩, rfl⟩, ?_⟩
  simp only [replaceCpu, ite_true]
  exact ⟨congrArg (retire a) (u.checked a.isa live).1, trivial, trivial⟩

/-- A denied byte leaves the operand, the accumulator and the source register
as they were, and saves the faulting instruction's address. -/
theorem precise {t : MachineState (platform p)} {l : Label}
    (bad : ¬FaultMove.Allowed u.access probe i (s.cpus i))
    (h : (machine u probe site i).step s l t) :
    let a : State := (s.cpus i).arch
    let b : State := (t.cpus i).arch
    (t.cpus i).control = (s.cpus i).control ∧ b.isa.mem = a.isa.mem ∧
    b.isa.regs.get .rax = a.isa.regs.get .rax ∧
    b.isa.regs.get .rcx = a.isa.regs.get .rcx ∧ b.shadow = false ∧
    ∃ (k : Fin u.size.bytes) (f : FaultMove.Fault),
      probe i a (s.cpus i).tlb .store (FaultMove.address a k) = some f ∧
      l = .vis (.exceptionEnter i 14 f.code.toNat.toUInt64) ∧
      b.cr .cr2 = (FaultMove.address a k).toBitVec ∧ b.mode = .kernel ∧
      b.isa.rip = f.gate.target ∧
      b.frames.head? = some ⟨a.mode, a.isa.rip, a.isa.regs.get .rsp, flags a, 14, some f.code⟩ :=
  FaultMove.refused u.access probe site i s (X86.step u.instr) bad h

def Effect (op : Update) (encoding : List (BitVec 8)) : Prop :=
  op.bytes = encoding ∧ Klean.Isa.IsaDischarge.x86 [op.instr] op.transfer ∧
  ∀ (base : Platform) (check : FaultMove.Probe) (site : Asm.Site) (cpu : CpuId),
    ∀ {s t : MachineState (platform base)} {tr : Trace},
      Steps (machine op check site cpu) s tr t →
      Steps (CpuRule.machine (FaultMove.issue op.access check site cpu op.transfer)) s tr t

theorem effect {encoding : List (BitVec 8)} (enc : u.bytes = encoding) : Effect u encoding := by
  refine ⟨enc, u.checked, ?_⟩
  intro base check asm cpu s t tr path
  obtain ⟨_, steps, rfl⟩ :=
    (simulation base u check asm cpu).sound_steps path (s₂ := s) rfl
  have keep : mapTrace some tr = tr := by
    clear path steps
    induction tr <;> simp_all [mapTrace]
  rwa [keep] at steps

end Solver.Isa.FaultUpdate
