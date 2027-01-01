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

/-- The STI shadow survives every controller step of a CPU in normal
context. A request routed only to that CPU also stays pending. -/
theorem shadowed {q : Ports (base p)} {i : CpuId} {s t : MachineState (system p)} {l : Label}
    (blocked : q.shadow (s.cpus i) = true) (idle : s.irq.inService i = [])
    (step : (controller q).step s l t) :
    t.cpus i = s.cpus i ∧ t.irq.inService i = [] ∧ t.irq.routing = s.irq.routing ∧
      ∀ d v, (∀ j, s.irq.routing d v j = true → j = i) →
        s.irq.pending d v = true → t.irq.pending d v = true := by
  cases step.1 with
  | raise =>
    exact ⟨rfl, idle, rfl, fun _ _ _ h => by simp [Controller.raise, h]⟩
  | @deliverIRQ j dev vec hd =>
    have ne : i ≠ j := by
      rintro rfl
      exact Bool.noConfusion (blocked.symm.trans hd.2.2.1)
    refine ⟨by simp [deliver, switch, ne], by simp [deliver, switch, ne, idle], rfl, ?_⟩
    intro d v only pend
    have diff : ¬ (d = dev ∧ v = vec) := by
      rintro ⟨rfl, rfl⟩
      exact ne (only j hd.2.2.2.1.2.1).symm
    change (if d = dev ∧ v = vec then false else s.irq.pending d v) = true
    rw [ite_eq_right diff]
    exact pend
  | returnIRQ j _ _ _ top =>
    have ne : i ≠ j := by
      rintro rfl
      simp [idle] at top
    exact ⟨by simp [switch, ne], by simp [switch, ne, idle], rfl, fun _ _ _ h => h⟩

theorem shadowed_run {q : Ports (base p)} {i : CpuId} {s t : MachineState (system p)}
    {tr : List Label} (blocked : q.shadow (s.cpus i) = true) (idle : s.irq.inService i = [])
    (run : Steps (controller q) s tr t) :
    t.cpus i = s.cpus i ∧ ∀ d v, (∀ j, s.irq.routing d v j = true → j = i) →
      s.irq.pending d v = true → t.irq.pending d v = true := by
  induction run with
  | refl => exact ⟨rfl, fun _ _ _ h => h⟩
  | step h _ ih =>
    obtain ⟨same, empty, route, keep⟩ := shadowed blocked idle h
    obtain ⟨rest, later⟩ := ih (by rw [same]; exact blocked) empty
    exact ⟨rest.trans same, fun d v only pend =>
      later d v (by rw [route]; exact only) (keep d v only pend)⟩

/-- One STI, request, HLT and delivery run of `M`, saving the address after
the two one-byte instructions. -/
def Wake (M : MachineSemantics (system p)) (s : MachineState (system p)) (i : CpuId)
    (dev : DeviceId) (v : Nat) : Prop :=
  ∃ u w t, Steps M s [.tau, .vis (.irqRaise dev v)] u ∧
    u.irq.pending dev v = true ∧ (∀ j x, ¬ M.step u (.vis (.irqDeliver i j)) x) ∧
    M.step u .tau w ∧ asleep (w.cpus i) = true ∧ w.irq.pending dev v = true ∧
    M.step w (.vis (.irqDeliver i v)) t ∧ asleep (t.cpus i) = false ∧
    t.irq.pending dev v = false ∧ t.irq.inService i = v :: s.irq.inService i ∧
    (t.cpus i).control = (s.cpus i).control ∧
    ((t.cpus i).arch : State).frames.head?.map Frame.rip =
      some (((s.cpus i).arch : State).isa.rip + 2)

/-- Any machine which issues these two instructions and admits the
controller steps, without adding deliveries, has the wake-up run. -/
theorem wake_of (M : MachineSemantics (system p)) (cfg : Config) (n : Nat)
    (gate : Nat → State → Gate) (bad : Nat → State → State)
    (s : MachineState (system p)) (i : CpuId) (dev : DeviceId) (v : Nat)
    (off : irqEnabled (s.cpus i).arch = false) (online : i < n)
    (wins : selected (Controller.raise s.irq dev v) i dev v)
    (first : M.step s .tau (replaceCpu s i (enable cfg i (s.cpus i))))
    (second : ∀ u : MachineState (system p), u.memory = s.memory →
      u.cpus i = enable cfg i (s.cpus i) → M.step u .tau (replaceCpu u i (halt (u.cpus i))))
    (env : ∀ a l b, (controller (ports n gate bad)).step a l b → M.step a l b)
    (only : ∀ a j b, M.step a (.vis (.irqDeliver i j)) b →
      (controller (ports (p := p) n gate bad)).step a (.vis (.irqDeliver i j)) b) :
    Wake M s i dev v := by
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
  have sleep : M.step u .tau w := by
    have h := second u rfl hu
    rwa [hu] at h
  refine ⟨u, w, t,
    Steps.step (s₂ := m) first (Steps.single
      (env _ _ _ ⟨Interrupt.Step.raise m dev v, by intro j k he; cases he⟩)),
    req, ?_, sleep, ?_, req,
    env _ _ _ ⟨Interrupt.Step.deliverIRQ hd, by intro j k he; cases he⟩, ?_⟩
  · intro j x h
    obtain ⟨_, ready, _, _⟩ := delivery_requires (p := q) (only _ _ _ h).1
    exact Bool.noConfusion (blocked.symm.trans ready.2.2.1)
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

/-- A request arriving between STI and HLT stays pending. With IF initially
clear, no maskable vector can be delivered in that interval. If the source
wins arbitration, the gate saves the address following HLT. -/
theorem sti_hlt_wake (cfg : Config) (n : Nat) (gate : Nat → State → Gate)
    (bad : Nat → State → State) (s : MachineState (system p)) (i : CpuId)
    (dev : DeviceId) (v : Nat) (r : ready (s.cpus i)) (off : irqEnabled (s.cpus i).arch = false)
    (online : i < n) (wins : selected (Controller.raise s.irq dev v) i dev v) :
    Wake (machine (p := p) cfg (ports n gate bad)) s i dev v := by
  refine wake_of _ cfg n gate bad s i dev v off online wins
    (Or.inl ⟨i, _, ⟨r, rfl, Or.inl rfl⟩, rfl⟩) ?_ (fun _ _ _ h => Or.inr h) ?_
  · intro u _ hu
    refine Or.inl ⟨i, _, ⟨?_, rfl, Or.inr rfl⟩, rfl⟩
    rw [hu]
    exact r
  · rintro a j x (⟨_, _, ⟨_, eq, _⟩, _⟩ | h)
    · cases eq
    · exact h

/-- The instruction at the current address selects STI or HLT. -/
def fetched (cfg : Config) (q : Ports (base p)) : MachineSemantics (system p) where
  step s l t := (CpuRule.interleave (fun i c l d => ready c ∧ l = .tau ∧
    ((s.memory (UInt64.ofNat (c.arch : State).isa.rip.toNat) = 0xfb ∧ d = enable cfg i c) ∨
      (s.memory (UInt64.ofNat (c.arch : State).isa.rip.toNat) = 0xf4 ∧ d = halt c)))
    (controller q)).step s l t

theorem fetched_refines {cfg : Config} {q : Ports (base p)} {s t : MachineState (system p)}
    {l : Label} (h : (fetched cfg q).step s l t) : (machine cfg q).step s l t := by
  rcases h with ⟨i, d, ⟨r, tau, byte⟩, eq⟩ | h
  · exact Or.inl ⟨i, d, ⟨r, tau, byte.imp And.right And.right⟩, eq⟩
  · exact Or.inr h

/-- The wake-up run when both instruction bytes are read from memory. -/
theorem fetched_wake (cfg : Config) (n : Nat) (gate : Nat → State → Gate)
    (bad : Nat → State → State) (s : MachineState (system p)) (i : CpuId)
    (dev : DeviceId) (v : Nat) {pc : Nat} (fits : pc + 1 < 2^64)
    (rip : ((s.cpus i).arch : State).isa.rip.toNat = pc)
    (sti_byte : s.memory (UInt64.ofNat pc) = 0xfb)
    (hlt_byte : s.memory (UInt64.ofNat (pc + 1)) = 0xf4)
    (r : ready (s.cpus i)) (off : irqEnabled (s.cpus i).arch = false)
    (online : i < n) (wins : selected (Controller.raise s.irq dev v) i dev v) :
    Wake (fetched (p := p) cfg (ports n gate bad)) s i dev v := by
  have next : ((enable cfg i (s.cpus i)).arch : State).isa.rip.toNat = pc + 1 := by
    change (((s.cpus i).arch : State).isa.rip + 1).toNat = _
    simp [BitVec.toNat_add, rip, Nat.mod_eq_of_lt fits]
  refine wake_of _ cfg n gate bad s i dev v off online wins
    (Or.inl ⟨i, _, ⟨r, rfl, Or.inl ⟨by rw [rip, sti_byte], rfl⟩⟩, rfl⟩) ?_
    (fun _ _ _ h => Or.inr h) ?_
  · intro u mem hu
    refine Or.inl ⟨i, _, ⟨?_, rfl, Or.inr ⟨?_, rfl⟩⟩, rfl⟩
    · rw [hu]
      exact r
    · rw [hu, next, mem, hlt_byte]
  · rintro a j x (⟨_, _, ⟨_, eq, _⟩, _⟩ | h)
    · cases eq
    · exact h

end Solver.Machine.Arch.X86.Halt
