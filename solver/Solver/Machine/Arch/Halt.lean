import Solver.Machine.Arch.X86

/-! Long-mode HLT at CPL 0. The wait bit lives alongside the platform's
pending state. It is independent of software control and of ISA faults.
This slice handles maskable interrupts. NMI, SMI, reset, debug events,
virtualization and faulting execution require additional transitions. -/
namespace Solver.Machine.Arch.X86.Halt
open Solver.Core Solver.Machine.Interrupt

abbrev pending (p : Platform) : Platform := { p with PendingState := Bool × p.PendingState }
abbrev base (p : Platform) := X86.platform (pending p)
abbrev system (p : Platform) := Interrupt.platform (base p)

variable {p : Platform}

def asleep (c : CpuState (system p)) : Bool := c.pending.1

def halt (c : CpuState (system p)) : CpuState (system p) :=
  let a : State := c.arch
  { c with arch := retire a (a.isa.advance 1), pending := (true, c.pending.2) }

/-- Reuse the privileged STI transition including its IF-dependent shadow. -/
def enable (cfg : Config) (i : CpuId) (c : CpuState (system p)) : CpuState (system p) :=
  (execute (p := Interrupt.platform (pending p)) cfg i c .sti).2

def ready (c : CpuState (system p)) : Prop :=
  asleep c = false ∧ (c.arch : State).isa.stopped = false ∧ (c.arch : State).mode = .kernel

def instruction (cfg : Config) : CpuRule (system p) :=
  fun i c l d => ready c ∧ l = .tau ∧ (d = enable cfg i c ∨ d = halt c)

/-- Controller entry wakes the destination before the first handler
instruction. A sleeping CPU cannot issue an interrupt return. -/
def ports (n : Nat) (gate : Nat → State → Gate) (bad : Nat → State → State) :
    Ports (base p) :=
  let q := irqPorts (p := pending p) n gate bad
  { q with enter := fun v c => { q.enter v c with pending := (false, c.pending.2) } }

def controller (q : Ports (base p)) : MachineSemantics (system p) where
  step s l t := Interrupt.Step q s l t ∧
    ∀ i v, l = .vis (.irqReturn i v) → asleep (s.cpus i) = false

def machine (cfg : Config) (q : Ports (base p)) : MachineSemantics (system p) :=
  CpuRule.interleave (instruction cfg) (controller q)

/-- While waiting, even activity on other CPUs and new requests cannot
modify this CPU. Only delivery to this CPU can end the wait. -/
theorem waiting {cfg : Config} {q : Ports (base p)} {i : CpuId}
    {s t : MachineState (system p)} {l : Label}
    (sleep : asleep (s.cpus i) = true) (step : (machine cfg q).step s l t) :
    t.cpus i = s.cpus i ∨ ∃ v, l = .vis (.irqDeliver i v) := by
  rcases step with ⟨j, d, ⟨r, _⟩, rfl⟩ | ⟨h, ret⟩
  · have ne : i ≠ j := by
      rintro rfl
      exact Bool.noConfusion (sleep.symm.trans r.1)
    exact Or.inl (by simp [replaceCpu, ne])
  cases h with
  | raise => exact Or.inl rfl
  | @deliverIRQ j _ v _ =>
    by_cases eq : i = j
    · subst j
      exact Or.inr ⟨v, rfl⟩
    · exact Or.inl (by simp [deliver, switch, eq])
  | returnIRQ j v _ _ _ =>
    have ne : i ≠ j := by
      rintro rfl
      exact Bool.noConfusion (sleep.symm.trans (ret _ v rfl))
    exact Or.inl (by simp [switch, ne])

/-- Arbitration after a request is a controller obligation. IF and the
instruction shadow are checked separately by the CPU. -/
def selected (q : Controller) (i : CpuId) (dev : DeviceId) (v : Nat) : Prop :=
  Eligible q i dev v ∧ ∀ x w, Eligible q i x w → q.priority w ≤ q.priority v

/-- A request arriving between STI and HLT stays pending. With IF initially
clear, no maskable vector can be delivered in that interval. If the source
wins arbitration, the gate saves the address following HLT. -/
theorem sti_hlt_wake (cfg : Config) (n : Nat) (gate : Nat → State → Gate)
    (bad : Nat → State → State) (s : MachineState (system p)) (i : CpuId)
    (dev : DeviceId) (v : Nat) (r : ready (s.cpus i)) (off : irqEnabled (s.cpus i).arch = false)
    (online : i < n) (wins : selected (Controller.raise s.irq dev v) i dev v) :
    let M := machine (p := p) cfg (ports n gate bad)
    ∃ u w t, Steps M s [.tau, .vis (.irqRaise dev v)] u ∧
      u.irq.pending dev v = true ∧ (∀ j x, ¬ M.step u (.vis (.irqDeliver i j)) x) ∧
      M.step u .tau w ∧ asleep (w.cpus i) = true ∧ w.irq.pending dev v = true ∧
      M.step w (.vis (.irqDeliver i v)) t ∧ asleep (t.cpus i) = false ∧
      t.irq.pending dev v = false ∧ t.irq.inService i = v :: s.irq.inService i ∧
      (t.cpus i).control = (s.cpus i).control ∧
      ((t.cpus i).arch : State).frames.head?.map Frame.rip =
        some (((s.cpus i).arch : State).isa.rip + 2) := by
  intro M
  let q := ports (p := p) n gate bad
  let a := enable cfg i (s.cpus i)
  let m := replaceCpu s i a
  let u := { m with irq := Controller.raise s.irq dev v }
  let w := replaceCpu u i (halt a)
  let t := deliver q w i dev v
  have hu : u.cpus i = a := by simp [u, m, replaceCpu]
  have hw : w.cpus i = halt a := by simp [w, replaceCpu]
  have blocked : q.shadow (u.cpus i) = true := by
    rw [hu]
    exact congrArg Bool.not off
  have hd : Deliverable q w i dev v := by
    refine ⟨online, ?_, ?_, wins.1, wins.2⟩
    · rw [hw]
      change irqEnabled (sti (s.cpus i).arch) = true
      simp [sti, irqEnabled]
    · rw [hw]
      rfl
  have req : u.irq.pending dev v = true := by simp [u, Controller.raise]
  refine ⟨u, w, t, Steps.step (s₂ := m) ?_ (Steps.single ?_), req, ?_, ?_, ?_, req,
    Or.inr ⟨Interrupt.Step.deliverIRQ hd, by intro j k he; cases he⟩, ?_⟩
  · exact Or.inl ⟨i, a, ⟨r, rfl, Or.inl rfl⟩, rfl⟩
  · exact Or.inr ⟨Interrupt.Step.raise m dev v, by intro j k he; cases he⟩
  · rintro j x (⟨_, _, ⟨_, eq, _⟩, _⟩ | ⟨step, _⟩)
    · cases eq
    · obtain ⟨_, h, _⟩ := delivery_requires (p := q) step
      exact Bool.noConfusion (blocked.symm.trans h.2.2.1)
  · refine Or.inl ⟨i, halt a, ?_, rfl⟩
    rw [hu]
    exact ⟨r, rfl, Or.inr rfl⟩
  · rw [hw]
    rfl
  · simp only [t, deliver, switch, ite_true, hw, and_self, true_and]
    refine ⟨rfl, rfl, rfl, ?_⟩
    let b : State := (halt a).arch
    have pc : b.isa.rip = ((s.cpus i).arch : State).isa.rip + 2 := by
      change (((s.cpus i).arch : State).isa.rip + 1) + 1 = _
      rw [BitVec.add_assoc]
      rfl
    change (enter b (gate v b) v none).frames.head?.map Frame.rip = _
    unfold enter
    cases (gate v b).mask <;> exact congrArg some pc

end Solver.Machine.Arch.X86.Halt
