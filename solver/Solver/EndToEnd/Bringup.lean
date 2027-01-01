import Solver.EndToEnd.Boot

/-!
Bring-up of several processors from one linked image. Each processor has its own
entry certificate and start address, and stays parked until some step of the
machine releases it. The certificates may use different instruction sets.

The premises about write protection, instruction execution and release need only
hold in states where the sealed bytes are intact and every processor is accounted
for by its own certificate. This is what lets one processor rely on the others: interference is
bounded by their certificates, not assumed harmless in arbitrary states.
Release order and termination are not forced; `released_after` records what held
at a release.
-/
namespace Solver.EndToEnd.Bringup
open Solver.Core Solver.Machine.Image Solver.EndToEnd.Boot

variable {P : Platform}

/-- The machine restricted to steps taken from states satisfying `J`. -/
def guard (M : MachineSemantics P) (J : MachineState P → Prop) : MachineSemantics P :=
  ⟨fun s l t => J s ∧ M.step s l t⟩

theorem reachable_trans {M : MachineSemantics P} {a b c : MachineState P}
    (h : Reachable M a b) (k : Reachable M b c) : Reachable M a c :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  ⟨_, h.trans k⟩

/-- If `J` holds wherever the restricted machine can go, the restriction removes
    no execution. So premises may assume `J` without assuming it is invariant. -/
theorem guard_complete {M : MachineSemantics P} {J : MachineState P → Prop}
    {init : MachineState P} (holds : ∀ s, Reachable (guard M J) init s → J s) :
    ∀ s, Reachable M init s → Reachable (guard M J) init s := by
  apply Reachable.invariant_induction
  · exact .refl _
  · intro s l t reached step
    exact reached.step ⟨holds s reached, step⟩

theorem guard_sound {M : MachineSemantics P} {J : MachineState P → Prop}
    {init : MachineState P} :
    ∀ s, Reachable (guard M J) init s → Reachable M init s := by
  apply Reachable.invariant_induction
  · exact .refl _
  · intro _ _ _ reached step
    exact reached.step step.2

/-- One processor: its instruction set, certificate, start address, reset state
    and the states in which it has not been released. -/
structure Processor (P : Platform) where
  isa : Isa P
  domain : Domain isa
  cert : Cert domain
  start : Nat
  reset : domain.A
  dormant : MachineState P → Prop

namespace Processor
variable (p : Processor P)

/-- The certificate is checked against the shared image from this start address. -/
def check (img : Image) (keep : Nat → Bool) : Bool :=
  Boot.check p.domain { img with entry := p.start } keep p.reset p.cert

def Woken (s : MachineState P) : Prop :=
  p.isa.pc s = p.start ∧ p.domain.holds p.reset s

/-- A step from a parked state leaves the processor parked or at its start. -/
def Wakes (M : MachineSemantics P) (init : MachineState P) : Prop :=
  ∀ s l t, Reachable M init s → p.dormant s → M.step s l t →
    p.dormant t ∨ p.Woken t

/-- Parked, inside its entry code, or past a declared exit of it. -/
def Status (img : Image) (keep : Nat → Bool) (M : MachineSemantics P)
    (init s : MachineState P) : Prop :=
  p.dormant s ∨ InEntry p.domain p.cert s ∨
    ∃ h, Reachable M init h ∧ AtExit p.domain img keep p.cert h ∧ Reachable M h s

theorem status {M : MachineSemantics P} {init : MachineState P} {img : Image}
    {keep : Nat → Bool}
    (ok : p.check img keep = true)
    (loaded : Sealed img keep init.memory)
    (protects : Protects M init img keep)
    (runs : Executes p.domain M init p.cert)
    (first : p.dormant init ∨ p.Woken init)
    (wakes : p.Wakes M init) :
    ∀ s, Reachable M init s → p.Status img keep M init s := by
  have history : ∀ s, Reachable M init s → Reachable M init s ∧
      (p.dormant s ∨ ∃ w, Reachable M init w ∧ p.Woken w ∧ Reachable M w s) := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, first.imp_right fun woken => ⟨init, .refl _, woken, .refl _⟩⟩
    rintro s l t ⟨reached, here⟩ step
    refine ⟨reached.step step, ?_⟩
    rcases here with parked | ⟨w, before, woken, rest⟩
    · exact (wakes s l t reached parked step).imp_right fun woken =>
        ⟨t, reached.step step, woken, .refl _⟩
    · exact Or.inr ⟨w, before, woken, rest.step step⟩
  intro s reached
  rcases (history s reached).2 with parked | ⟨w, before, woken, rest⟩
  · exact Or.inl parked
  have later : ∀ {x}, Reachable M w x → Reachable M init x := reachable_trans before
  refine Or.inr ?_
  rcases reach_split p.domain (M := M) (init := w) (img := { img with entry := p.start })
      ok (protects.reachable loaded w before)
      (fun x l y r step => protects x l y (later r) step)
      (fun x l y r here step => runs x l y (later r) here step)
      woken.1 woken.2 s rest with inside | ⟨h, exit, at_, after⟩
  · exact Or.inl inside
  · exact Or.inr ⟨h, later exit, at_, after⟩

theorem Status.unguard {img : Image} {keep : Nat → Bool} {M : MachineSemantics P}
    {J : MachineState P → Prop} {init s : MachineState P}
    (h : p.Status img keep (guard M J) init s) : p.Status img keep M init s := by
  refine h.imp_right (Or.imp_right ?_)
  rintro ⟨x, before, exit, after⟩
  exact ⟨x, guard_sound _ before, exit, guard_sound _ after⟩

/-- Whatever holds at every releasing step holds at some state before any state
    in which an initially parked processor is no longer parked. -/
theorem released_after {M : MachineSemantics P} {init : MachineState P}
    {Gate : MachineState P → Prop} (parked : p.dormant init)
    (release : ∀ s l t, Reachable M init s → p.dormant s → M.step s l t →
      p.dormant t ∨ Gate s) :
    ∀ s, Reachable M init s →
      p.dormant s ∨ ∃ g, Reachable M init g ∧ Gate g ∧ Reachable M g s := by
  have both : ∀ s, Reachable M init s → Reachable M init s ∧
      (p.dormant s ∨ ∃ g, Reachable M init g ∧ Gate g ∧ Reachable M g s) := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, Or.inl parked⟩
    rintro s l t ⟨reached, here⟩ step
    refine ⟨reached.step step, ?_⟩
    rcases here with still | ⟨g, before, gate, rest⟩
    · exact (release s l t reached still step).imp_right fun gate =>
        ⟨s, reached, gate, (Reachable.refl s).step step⟩
    · exact Or.inr ⟨g, before, gate, rest.step step⟩
  exact fun s reached => (both s reached).2

end Processor

variable {ι : Type}

/-- The sealed bytes are intact and every processor is accounted for. Premises of
    the composition may use this of the state a step is taken from. -/
def Joint (cpu : ι → Processor P) (img : Image) (keep : Nat → Bool)
    (M : MachineSemantics P) (init s : MachineState P) : Prop :=
  Sealed img keep s.memory ∧ ∀ i, (cpu i).Status img keep M init s

/-- The certificates of all processors compose in every interleaving. -/
theorem all_joint {M : MachineSemantics P} {init : MachineState P} {img : Image}
    {keep : Nat → Bool} (cpu : ι → Processor P)
    (ok : ∀ i, (cpu i).check img keep = true)
    (loaded : Sealed img keep init.memory)
    (protects : Protects (guard M (Joint cpu img keep M init)) init img keep)
    (runs : ∀ i, Executes (cpu i).domain (guard M (Joint cpu img keep M init)) init (cpu i).cert)
    (first : ∀ i, (cpu i).dormant init ∨ (cpu i).Woken init)
    (wakes : ∀ i, (cpu i).Wakes (guard M (Joint cpu img keep M init)) init) :
    ∀ s, Reachable M init s → Joint cpu img keep M init s := by
  have inside : ∀ s, Reachable (guard M (Joint cpu img keep M init)) init s →
      Joint cpu img keep M init s := fun s reached =>
    ⟨protects.reachable loaded s reached, fun i =>
      ((cpu i).status (ok i) loaded protects (runs i) (first i) (wakes i) s reached).unguard⟩
  exact fun s reached => inside s (guard_complete inside s reached)

/-- The same composition from the ELF file, concluding a safety property from the
    joint position of the processors. -/
theorem elf_bringup_safety {M : MachineSemantics P} {init : MachineState P}
    {file : ByteArray} {physical : Bool} {img : Image} {before : PhysicalMemory}
    {keep : Nat → Bool} {Safe : MachineState P → Prop} (cpu : ι → Processor P)
    (parsed : parse file physical = some img)
    (ok : ∀ i, (cpu i).check img keep = true)
    (memory : init.memory = load img before)
    (protects : Protects (guard M (Joint cpu img keep M init)) init img keep)
    (runs : ∀ i, Executes (cpu i).domain (guard M (Joint cpu img keep M init)) init (cpu i).cert)
    (first : ∀ i, (cpu i).dormant init ∨ (cpu i).Woken init)
    (wakes : ∀ i, (cpu i).Wakes (guard M (Joint cpu img keep M init)) init)
    (safe : ∀ s, Reachable M init s → Joint cpu img keep M init s → Safe s) :
    ∀ s, Reachable M init s → Safe s := fun s reached =>
  safe s reached (all_joint cpu ok
    (memory ▸ (load_loaded (parse_check parsed) before).sealed keep)
    protects runs first wakes s reached)

end Solver.EndToEnd.Bringup
