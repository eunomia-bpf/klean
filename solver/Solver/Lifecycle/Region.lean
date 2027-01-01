import Solver.Lifecycle.Machine
import Solver.Machine.Memory.Region

namespace Klean.Lifecycle
open Solver.Core Solver.Machine

/-- Each region is bound to one allocation generation by the caller.
The service projection excludes fabricated returns on non-controller steps.
DMA and device effects outside the byte rules still require a frame. -/
structure RegionLink {P : Platform} {m : Memory.MemoryModel} {N : Nat}
    (ports : Interrupt.Ports (Memory.platform P m))
    (M : MachineSemantics (Memory.platform (Interrupt.platform P) m))
    (a : Accounting (Memory.platform (Interrupt.platform P) m) N) : Prop where
  protocol : Link M a
  hardware : HardwareFrame ports M a
  order : OrderFrame ports M
  service : Interrupt.Frame ports M

/-- At the cut all handler stacks are empty. Later delivery is permitted.
Every byte retains its own two observations throughout any finite suffix. -/
def RegionSafe {P : Platform} {m : Memory.MemoryModel} {N : Nat}
    (a : Accounting (Memory.platform (Interrupt.platform P) m) N)
    (i : Fin N) (r : Memory.Region) (s t : Memory.State (Interrupt.platform P) m)
    (after : Trace) : Prop :=
  (∀ c, s.irq.inService c = []) ∧
  (∀ l ∈ after, ¬ a.access i l) ∧
  ∀ x, r.contains x = true → Memory.Stable t x (s.memory x) (Memory.dmaView s x)

theorem region_retirement {P : Platform} {m : Memory.MemoryModel} {N : Nat}
    {ports : Interrupt.Ports (Memory.platform P m)}
    {M : MachineSemantics (Memory.platform (Interrupt.platform P) m)}
    {a : Accounting (Memory.platform (Interrupt.platform P) m) N}
    {r : Memory.Region} {script : Trace}
    (checked : r.check m script = true)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual → RegionLink ports M a)
    {start s t before after} (initial : a.project start = init N)
    (idle : ∀ c, start.irq.inService c = [])
    (prior : Steps M start before s) (binding : before.filter Memory.Region.relevant = script)
    (later : Steps M s after t) (i : Fin N) (dead : a.slot s i = .freed)
    (inside : ∀ x, r.contains x = true → a.overlaps i x 1)
    (clean : ∀ x, r.contains x = true → Memory.DrainedAt start.memorySys x) :
    RegionSafe a i r s t after := by
  subst script
  obtain ⟨quiet, drained⟩ := Memory.Region.check_sound checked
  have out := Interrupt.Service.check_sound (implementation holds).service prior idle quiet
  have perByte (x : PhysAddr) (hx : r.contains x = true) :=
    checked_retirement ports a residual holds
      (fun h => ⟨(implementation h).protocol, (implementation h).hardware, (implementation h).order⟩)
      initial (by simp [Interrupt.Nested, idle]) prior later i dead x
      (inside x hx) (clean x hx) (drained x hx)
  have base : r.contains r.base = true := by
    simp [Memory.Region.check] at checked
    simp [Memory.Region.contains, checked.1.1.1]
  exact ⟨out, (perByte _ base).2.1, fun x hx => (perByte x hx).2.2⟩

end Klean.Lifecycle
