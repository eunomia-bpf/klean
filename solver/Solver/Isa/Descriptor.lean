import Solver.Isa.Retirement
import Solver.Machine.Arch.Descriptor

namespace Solver.Isa.Descriptor
open Solver.Core Solver.Machine Solver.Machine.Arch.X86.Descriptor EnvSpec
open Retirement (machine pending put)

variable {p : Platform}

def action (p : Platform) (op : Transfer) : Retirement.Action (platform p) where
  effect a b := op.enabled a ∧ b = op.finish a

def contract (p : Platform) (op : Transfer) : Retirement.Action (platform p) where
  effect a b := op.enabled a ∧ op.result a b

/-- Lift the byte-store implementation to the table and register equations.
Both transitions require the same outstanding compiler marker. -/
def simulation (p : Platform) (site : Asm.Site) (i : CpuId) (op : Transfer) :
    ForwardSim (machine site i (action p op)) (machine site i (contract p op)) some :=
  Retirement.refine site i rfl (fun _ => id) (by
    rintro a _ ⟨h, rfl⟩
    exact ⟨h, op.correct a⟩)

def Effect (op : Transfer) (bytes : List (BitVec 8)) : Prop :=
  op.bytes = bytes ∧ ∀ {base : Platform} (site : Asm.Site) (i : CpuId)
      (s : Retirement.State (platform base)),
    pending s i = false → op.enabled (s.cpus i).arch →
    ∃ t, Steps (machine site i (action base op)) s (siteTrace site i .tau) t ∧
      op.result (s.cpus i).arch (t.cpus i).arch ∧ pending t i = false ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb ∧
      t.irq = s.irq ∧ ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem effect (op : Transfer) {bytes : List (BitVec 8)} (enc : op.bytes = bytes) :
    Effect op bytes := by
  refine ⟨enc, ?_⟩
  intro base site i s start ok
  refine ⟨_, Retirement.complete site i (action base op) s (op.finish (s.cpus i).arch)
    start trivial ⟨ok, rfl⟩, ?_⟩
  simp only [pending, put, replaceCpu, ite_true]
  exact ⟨op.correct _, trivial, trivial, trivial, trivial, fun j hj => by simp [hj]⟩

abbrev cpu (p : Platform) := Retirement.platform (platform p)
abbrev System (p : Platform) := MachineState (Interrupt.platform (cpu p))

/-- Gate decoding and stack selection are supplied by the platform.
The address argument is the linear address of the selected IDT slot. -/
structure Gates (p : Platform) where
  count : Nat
  decode : File → X86.Val → Arch.X86.Gate
  valid : File → X86.Val → Prop
  resume : Nat → CpuState (Interrupt.platform (cpu p)) → CpuState (Interrupt.platform (cpu p))

def Gates.ports (g : Gates p) : Interrupt.Ports (cpu p) where
  cpuCount := g.count
  enabled c := Arch.X86.irqEnabled (c.arch : File).core
  shadow c := (c.arch : File).core.shadow
  enter v c :=
    let a : File := c.arch
    let gate := g.decode a ((a.tables .idt).slot v)
    { c with arch := { a with core := Arch.X86.enter a.core gate v none } }
  resume := g.resume

/-- Successful controller transitions. A malformed or inaccessible gate
requires a separate exception path. Raising a request never reads the IDT. -/
def controller (g : Gates p) : MachineSemantics (Interrupt.platform (cpu p)) where
  step s l t := Interrupt.Step g.ports s l t ∧
    match l with
    | .vis (.irqDeliver i v) =>
      let a : File := (s.cpus i).arch
      (a.tables .idt).covers v ∧ g.valid a ((a.tables .idt).slot v)
    | _ => True

/-- Table bounds and gate validation constrain delivery in addition to
routing, priority, IF and the shadow. A valid request can actually enter. -/
theorem deliver_iff (g : Gates p) (s : System p) (i : CpuId) (v : Nat) :
    let a : File := (s.cpus i).arch
    (∃ t, (controller g).step s (.vis (.irqDeliver i v)) t) ↔
      (∃ d, Interrupt.Deliverable g.ports s i d v) ∧
      (a.tables .idt).covers v ∧ g.valid a ((a.tables .idt).slot v) := by
  constructor
  · rintro ⟨_, h, ok⟩
    obtain ⟨d, ready, _⟩ := Interrupt.delivery_requires h
    exact ⟨⟨d, ready⟩, ok⟩
  · rintro ⟨⟨d, ready⟩, ok⟩
    exact ⟨_, Interrupt.Step.deliverIRQ ready, ok⟩

/-- An IRQ accepted immediately after LIDT uses the newly loaded base and
inclusive limit. This also covers retirement under an STI shadow. -/
theorem delivery_after_lidt (g : Gates p) (site : Asm.Site) (i : CpuId) (v : Nat)
    {s t u : System p}
    (load : (machine site i (action (Interrupt.platform p) (.load .idt))).step s .tau t)
    (irq : (controller g).step t (.vis (.irqDeliver i v)) u) :
    let a : File := (s.cpus i).arch
    let b : File := (t.cpus i).arch
    let c : File := (u.cpus i).arch
    let r := read a.core.isa.mem a.address
    r.covers v ∧ g.valid b (r.slot v) ∧ Arch.X86.irqEnabled a.core = true ∧
      b.core.shadow = false ∧ c.core.isa.rip = (g.decode b (r.slot v)).target ∧
      (u.cpus i).control = (s.cpus i).control ∧
      ∃ d, s.irq.pending d v = true ∧ u.irq.pending d v = false := by
  intro a b c r
  have ht : b = (Transfer.load .idt).finish a ∧
      (t.cpus i).control = (s.cpus i).control ∧ t.irq = s.irq := by
    simp only [machine] at load
    split at load
    · obtain ⟨mem, eq, _⟩ := load
      simp [marker, mem] at eq
    · obtain ⟨_, _, _, ⟨_, rfl⟩, rfl⟩ := load
      simp [b, a, put, replaceCpu]
      rfl
  have hr : b.tables .idt = r := by rw [ht.1]; rfl
  obtain ⟨step, bound, valid⟩ := irq
  obtain ⟨d, ready, cleared, _⟩ := Interrupt.delivery_requires step
  have enabled : Arch.X86.irqEnabled b.core = true := ready.2.1
  rw [ht.1] at enabled
  refine ⟨hr ▸ bound, ?_, enabled, by rw [ht.1]; rfl, ?_, ?_, d, ?_, cleared⟩
  · rw [← hr]; exact valid
  · rw [← hr]
    cases step
    simp only [c, Interrupt.deliver, Interrupt.switch, ite_true, Gates.ports]
    unfold Arch.X86.enter
    split <;> rfl
  · cases step
    simpa [Interrupt.deliver, Interrupt.switch, Gates.ports] using ht.2.1
  · rw [← ht.2.2]
    exact ready.2.2.2.1.1

end Solver.Isa.Descriptor
