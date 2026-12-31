import Solver.Machine.Arch.X86

/-! Successful scalar IN and OUT in long mode. A bus transition must
accept the very same port, byte width, direction and data as the CPU.
Access faults, virtualization and device behavior remain platform inputs. -/
namespace Solver.Machine.Arch.X86.PortIO
open Solver.Core _root_.X86

inductive Width where
  | byte | word | dword

def Width.size : Width → Size
  | .byte => .b
  | .word => .w
  | .dword => .d

inductive Direction where
  | input | output

structure Instruction where
  dir : Direction
  width : Width
  immediate : Option (BitVec 8)

/-- The operand-size override selects AX. An immediate port is zero-extended. -/
def Instruction.bytes (op : Instruction) : List (BitVec 8) :=
  let pre := match op.width with | .word => [0x66] | _ => []
  let wide := match op.width with | .byte => false | _ => true
  pre ++ match op.dir, op.immediate with
    | .input, none => [if wide then 0xed else 0xec]
    | .output, none => [if wide then 0xef else 0xee]
    | .input, some n => [if wide then 0xe5 else 0xe4, n]
    | .output, some n => [if wide then 0xe7 else 0xe6, n]

def Instruction.port (op : Instruction) (a : State) : UInt16 :=
  match op.immediate with
  | none => (a.isa.getReg .w .rdx).toNat.toUInt16
  | some n => n.toNat.toUInt16

def Instruction.event (op : Instruction) (i : CpuId) (a : State) (reply : Val) : Event :=
  let sz := op.width.size
  match op.dir with
  | .input => .portIn i (op.port a) sz.bytes (Value.trunc sz reply).toNat.toUInt64
  | .output => .portOut i (op.port a) sz.bytes (a.isa.getReg sz .rax).toNat.toUInt64

def Instruction.finish (op : Instruction) (a : State) (reply : Val) : State :=
  let cpu := match op.dir with
    | .input => a.isa.setReg op.width.size .rax reply
    | .output => a.isa
  retire a (cpu.advance op.bytes.length)

/-- The input preserves the high bits for AL/AX and clears them for EAX.
An output leaves the complete register file intact. -/
def Result (op : Instruction) (a b : State) (v : Val) : Prop :=
    b.isa.rip = a.isa.rip + BitVec.ofNat 64 op.bytes.length ∧
    b.isa.mem = a.isa.mem ∧ flags b = flags a ∧ b.shadow = false ∧
    b.isa.regs = match op.dir with
      | .input => a.isa.regs.set .rax (Value.writeView op.width.size (a.isa.regs.get .rax) v)
      | .output => a.isa.regs

theorem finish_effect (op : Instruction) (a : State) (v : Val) :
    Result op a (op.finish a v) v := by
  obtain ⟨dir, sz, port⟩ := op
  cases dir <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {p : Platform}

/-- No stand-alone device step or unconstrained read is inserted. The bus
may update shared state, including read-to-clear and posted writes. -/
def machine (bus : MachineSemantics (platform p)) (op : Instruction) :
    MachineSemantics (platform p) where
  step s l t := ∃ i v u,
    let a : State := (s.cpus i).arch
    a.mode = .kernel ∧ a.isa.stopped = false ∧
    l = .vis (op.event i a v) ∧ bus.step s l u ∧ u.cpus = s.cpus ∧
    t = replaceCpu u i { s.cpus i with arch := op.finish a v }

/-- Device behavior must refine the declared bus response on each I/O
event. Other kinds of transitions need no such premise for this slice. -/
def deviceSpec (actual spec : MachineSemantics (platform p)) : Assumption where
  name := "scalar port responses"
  kind := .deviceSpec
  proposition := ∀ (s : MachineState (platform p)) (op : Instruction) i v t,
    let l := Label.vis (op.event i (s.cpus i).arch v)
    actual.step s l t → spec.step s l t

def refine (actual spec : MachineSemantics (platform p)) (op : Instruction)
    (h : AllAssumptionsHold [deviceSpec actual spec]) :
    ForwardSim (machine actual op) (machine spec op) some where
  rel := Eq
  sim := by
    rintro s _ t _ rfl ⟨i, v, u, k, live, rfl, step, frame, eq⟩
    exact ⟨t, Steps.single (M := machine spec op)
      ⟨i, v, u, k, live, rfl, h.1 s op i v u step, frame, eq⟩, rfl⟩

/-- Every accepted event carries the exact accumulator view, including for
nondeterministic reads. Neither direction leaves the STI shadow active. -/
theorem transfer (bus : MachineSemantics (platform p)) (op : Instruction)
    {s t : MachineState (platform p)} {l : Label} (h : (machine bus op).step s l t) :
    ∃ i, let a : State := (s.cpus i).arch
         let b : State := (t.cpus i).arch
         let sz := op.width.size
         a.mode = .kernel ∧ b.shadow = false ∧
         l = .vis (match op.dir with
           | .input => .portIn i (op.port a) sz.bytes (b.isa.getReg sz .rax).toNat.toUInt64
           | .output => .portOut i (op.port a) sz.bytes (a.isa.getReg sz .rax).toNat.toUInt64) := by
  obtain ⟨i, v, u, k, _, rfl, _, _, rfl⟩ := h
  refine ⟨i, k, ?_⟩
  simp only [replaceCpu, ite_true]
  refine ⟨rfl, ?_⟩
  obtain ⟨dir, sz, port⟩ := op
  cases dir <;> simp [Instruction.event, Instruction.finish, retire, Cpu.advance,
    Cpu.getReg, Cpu.setReg]

theorem control_frame (bus : MachineSemantics (platform p)) (op : Instruction)
    {s t : MachineState (platform p)} {l : Label} (h : (machine bus op).step s l t)
    (j : CpuId) :
    (t.cpus j).control = (s.cpus j).control ∧
    irqEnabled (t.cpus j).arch = irqEnabled (s.cpus j).arch := by
  obtain ⟨i, v, u, _, _, _, _, frame, rfl⟩ := h
  by_cases eq : j = i
  · subst j
    simp [replaceCpu, irqEnabled, Instruction.finish, retire]
  · simp [replaceCpu, eq, frame]

end Solver.Machine.Arch.X86.PortIO
