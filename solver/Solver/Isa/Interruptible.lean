import Solver.Isa.Refinement
import Solver.Machine.Arch.Halt

/-! Instruction refinement in the presence of interrupt delivery. Program
binding must justify the enabled instruction at each PC, including in
handlers. The simulations preserve both IRQ and compiler events. -/
namespace Solver.Isa
open Solver.Core Solver.Machine EnvSpec Klean.Isa.IsaDischarge

variable {p : Platform}

def armIrqSim (p : Platform) (site : Asm.Site) (n : Nat)
    (vector : Nat → Arch.Arm.State → BitVec 64) {word : BitVec 32} {f : ArmState → ArmState}
    (checked : arm64 word f) :
    let env := Interrupt.semantics (Arch.Arm.irqPorts (p := p) n vector)
    ForwardSim (CpuRule.interleave (armRule (p := Interrupt.platform p) site word stepi) env)
      (CpuRule.interleave (armRule (p := Interrupt.platform p) site word f) env) some :=
  CpuRule.interleaveSim _ fun i c l d h => (arm_effect site checked i c l d h).1

open Arch.X86 Arch.X86.Halt

def running (site : Asm.Site) (f : X86.Cpu → X86.Cpu) : CpuRule (system p) :=
  fun i c l d => asleep c = false ∧
    x86Rule (p := Interrupt.platform (pending p)) site f i c l d

def x86IrqSim (cfg : Config) (site : Asm.Site) (q : Interrupt.Ports (base p))
    {op : X86.Instr} {f : X86.Cpu → X86.Cpu} (checked : x86 [op] f) :
    ForwardSim (CpuRule.interleave (running site (X86.step op)) (machine cfg q))
      (CpuRule.interleave (running site f) (machine cfg q)) some :=
  CpuRule.interleaveSim _ fun i c l d h =>
    ⟨h.1, (x86_effect (p := Interrupt.platform (pending p)) site checked i c l d h.2).1⟩

/-- The wait invariant also holds when the system admits ordinary
instructions on any CPU, including instructions with memory clobbers. -/
theorem waiting_step {cfg : Config} {site : Asm.Site} {q : Interrupt.Ports (base p)}
    {f : X86.Cpu → X86.Cpu} {s t : MachineState (system p)} {l : Label} {i : CpuId}
    (sleep : asleep (s.cpus i) = true)
    (step : (CpuRule.interleave (running site f) (machine cfg q)).step s l t) :
    t.cpus i = s.cpus i ∨ ∃ v, l = .vis (.irqDeliver i v) := by
  rcases step with ⟨j, d, ⟨awake, _⟩, rfl⟩ | h
  · have ne : i ≠ j := by
      rintro rfl
      exact Bool.noConfusion (sleep.symm.trans awake)
    exact Or.inl (by simp [replaceCpu, ne])
  · exact waiting sleep h

/-- With IF clear, HLT cannot be escaped by a maskable request. This
invariant is specific to the selected wake sources, with no fairness claim. -/
theorem masked_wait (cfg : Config) (n : Nat) (gate : Nat → State → Gate)
    (bad : Nat → State → State) (site : Asm.Site) (f : X86.Cpu → X86.Cpu)
    (s : MachineState (system p)) (i : CpuId)
    (sleep : asleep (s.cpus i) = true) (off : irqEnabled (s.cpus i).arch = false) :
    let q := ports (p := p) n gate bad
    let M := CpuRule.interleave (running site f) (machine cfg q)
    ∀ t, Reachable (marked M site i) s t → t.cpus i = s.cpus i := by
  intro q M
  refine Reachable.invariant_induction (Inv := fun t => t.cpus i = s.cpus i) rfl ?_
  rintro u l t eq (step | ⟨_, _, rfl⟩)
  · have asleepU : asleep (u.cpus i) = true := eq.symm ▸ sleep
    rcases waiting_step asleepU step with same | ⟨v, rfl⟩
    · exact same.trans eq
    rcases step with ⟨_, _, ⟨_, _, label, _⟩, _⟩ | ⟨_, _, ⟨_, label, _⟩, _⟩ | ⟨irq, _⟩
    · unfold marker at label
      split at label <;> cases label
    · cases label
    · obtain ⟨_, h, _⟩ := Interrupt.delivery_requires (p := q) irq
      have on : irqEnabled (u.cpus i).arch = true := h.2.1
      rw [eq, off] at on
      contradiction
  · exact eq

/-- The compiler marker, if present, follows the final retirement. -/
def HaltEffect (stiFirst : Bool) (bytes : List (BitVec 8)) : Prop :=
  bytes = (if stiFirst then [0xfb, 0xf4] else [0xf4]) ∧
  ∀ {P : Platform} (cfg : Config) (q : Interrupt.Ports (base P))
    (site : Asm.Site) (i : CpuId) (s : MachineState (system P)), ready (s.cpus i) →
    let a : State := (s.cpus i).arch
    let tr := (if stiFirst then [Label.tau] else []) ++ siteTrace site i .tau
    ∃ t, Steps (marked (machine cfg q) site i) s tr t ∧
      let b : State := (t.cpus i).arch
      asleep (t.cpus i) = true ∧ b.shadow = false ∧
      irqEnabled b = (stiFirst || irqEnabled a) ∧
      b.isa.rip = a.isa.rip + BitVec.ofNat 64 bytes.length ∧
      b.isa.regs = a.isa.regs ∧ b.isa.mem = a.isa.mem ∧
      (t.cpus i).control = (s.cpus i).control ∧ t.irq = s.irq

theorem halt_effect (stiFirst : Bool) {bytes : List (BitVec 8)}
    (enc : bytes = if stiFirst then [0xfb, 0xf4] else [0xf4]) : HaltEffect stiFirst bytes := by
  subst bytes
  refine ⟨rfl, ?_⟩
  intro P cfg q site i s r a tr
  let c := if stiFirst then enable cfg i (s.cpus i) else s.cpus i
  let m := replaceCpu s i c
  have hm : m.cpus i = c := by simp [m, replaceCpu]
  have next : ready c := by cases h : stiFirst <;> simp only [c, h] <;> exact r
  have first : Steps (marked (machine cfg q) site i) s (if stiFirst then [.tau] else []) m := by
    cases h : stiFirst
    · simp only [m, c, h, Bool.false_eq_true, ite_false, replaceCpu_self]
      exact Steps.refl _
    · exact Steps.single (Or.inl (Or.inl ⟨i, c, ⟨r, rfl, Or.inl (by simp [c, h])⟩, rfl⟩))
  refine ⟨replaceCpu m i (halt c), first.trans (marked_steps site i ?_), ?_⟩
  · refine Or.inl ⟨i, halt c, ?_, rfl⟩
    rw [hm]
    exact ⟨next, rfl, Or.inr rfl⟩
  · simp only [replaceCpu, ite_true]
    cases h : stiFirst
    · simp only [c, h, Bool.false_eq_true, ite_false]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [c, h, ite_true]
      refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
      · change irqEnabled (sti a) = true
        simp [irqEnabled, sti]
      · change (a.isa.rip + 1) + 1 = a.isa.rip + 2
        rw [BitVec.add_assoc]
        rfl

end Solver.Isa
