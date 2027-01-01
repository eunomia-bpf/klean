import Solver.Lifecycle.Reception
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

namespace Reclamation
open Reception

variable {P : Platform} {m : Memory.MemoryModel} {N : Nat}
  {M : MachineSemantics (System P m)} {ports : Interrupt.Ports (Memory.platform P m)}
  {a : Accounting (System P m) N} {pending : MachineState (System P m) → List Transfer}
  {r : Memory.Region} {vectors : List Nat} {script : Trace}

/-- Check service order across vectors, pending bits per selected vector,
and both CPU and physical DMA queues using a single projected history. -/
def check (m : Memory.MemoryModel) (r : Memory.Region) (vectors : List Nat)
    (script : Trace) : Bool :=
  r.check m (script.filter Memory.Region.relevant) &&
    vectors.all (fun v => Interrupt.checkQuiet v script) && r.unpinned script

/-- Later deliveries and disjoint DMA remain possible. The claims about
memory and access hold at every reachable state after reclamation. -/
def Safe (M : MachineSemantics (System P m)) (a : Accounting (System P m) N)
    (pending : MachineState (System P m) → List Transfer)
    (r : Memory.Region) (vectors : List Nat) (s : MachineState (System P m)) (i : Fin N) : Prop :=
  (∀ c, s.irq.inService c = []) ∧ (∀ v ∈ vectors, Interrupt.Quiescent s.irq v) ∧
  ∀ t, Reachable M s t →
    (∀ tx ∈ pending t, r.contains tx.pa = false) ∧
    (∀ x, r.contains x = true → Memory.Stable t x (s.memory x) (Memory.dmaView s x)) ∧
    a.cpu t i = 0 ∧ a.irq t i = 0 ∧ a.dma t i = 0 ∧
    ∀ l u, M.step t l u → ¬ a.access i l

private theorem preserve {s t : MachineState (System P m)} {l : Label}
    (impl : Implementation M ports a pending) (step : M.step s l t)
    (pins : ∀ tx ∈ pending s, r.contains tx.pa = false)
    {x ram dma} (hit : r.contains x = true) (noWrite : ¬ Memory.WritesByte x l)
    (stable : Memory.Stable s x ram dma) : Memory.Stable t x ram dma := by
  rcases impl.memory _ _ _ step with ⟨u, mem, eq, bytes⟩ | ⟨eq, _, effect⟩
  · simpa only [Memory.Stable, Memory.dmaView, eq, bytes] using
      Memory.stable_step mem stable noWrite
  · have same : t.memory x = s.memory x := by
      cases l with
      | tau => exact congrFun effect x
      | vis e =>
        cases e <;> try exact congrFun effect x
        case dmaCompletion =>
          obtain ⟨tx, mem, _, _, commit, _⟩ := effect
          have ne : x ≠ tx.pa := by intro h; rw [h, pins tx mem] at hit; contradiction
          cases payload : tx.payload <;> simp [commit, DMA.commit, payload, ne]
    simpa only [Memory.Stable, Memory.dmaView, eq,
      apply_ite (fun f : PhysicalMemory => f x), same] using stable

def Verified (M : MachineSemantics (System P m))
    (a : Accounting (System P m) N) (pending : MachineState (System P m) → List Transfer)
    (r : Memory.Region) (vectors : List Nat) (script : Trace) : Prop :=
  ∀ {start s tr}, a.project start = init N → (∀ c, start.irq.inService c = []) →
    (∀ v ∈ vectors, ∀ d, start.irq.pending d v = false) → pending start = [] →
    Steps M start tr s → tr.filter Memory.Region.observed = script →
    ∀ (i : Fin N), a.slot s i = .freed → (∀ x, r.contains x = true → a.overlaps i x 1) →
    (∀ x, r.contains x = true → Memory.DrainedAt start.memorySys x) →
    Safe M a pending r vectors s i

theorem sound (ok : check m r vectors script = true)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual →
      Implementation M ports a pending ∧ Memory.TransferFrame M pending) :
    Verified M a pending r vectors script := by
  intro start s tr initial idle quiet empty run binding i dead inside clean
  subst script
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨region, irqs⟩, dma⟩ := ok
  obtain ⟨impl, transfers⟩ := implementation holds
  have subset : (tr.filter Memory.Region.observed).filter Memory.Region.relevant =
      tr.filter Memory.Region.relevant := by
    rw [List.filter_filter]
    congr 1
    funext l
    cases h : Memory.Region.relevant l <;> simp [Memory.Region.observed, h]
  rw [subset] at region
  obtain ⟨exits, drains⟩ := Memory.Region.check_sound region
  refine ⟨Interrupt.Service.check_sound impl.irq run idle exits,
    Interrupt.Service.quiet_vectors impl.irq run idle quiet ?_ irqs, ?_⟩
  · intro v _ l skip
    cases l with
    | tau => rfl
    | vis e => cases e <;> first | rfl | contradiction
  · have pins := Memory.Region.unpinned_sound transfers run empty dma
    let inv := fun t => Reachable M start t ∧ a.slot t i = .freed ∧
      (∀ tx ∈ pending t, r.contains tx.pa = false) ∧
      ∀ x, r.contains x = true → Memory.Stable t x (s.memory x) (Memory.dmaView s x)
    have base : inv s := ⟨⟨tr, run⟩, dead, pins, fun x hx =>
      ⟨Memory.projected_drain impl.memory.queues run (clean x hx) (drains x hx), rfl, rfl⟩⟩
    have safe {u} (reach : Reachable M start u) := driver_no_access_after_free a residual
      (fun _ => impl.link) holds initial reach
    have next : ∀ u l w, inv u → M.step u l w → inv w := by
      rintro u l w ⟨reach, retired, away, stable⟩ hs
      have noAccess := (safe reach i retired).2.2.2 l w hs
      refine ⟨reach.step hs, retired_suffix a impl.link (Steps.single hs) i retired, ?_, ?_⟩
      · have step := transfers _ _ _ hs
        generalize pending u = xs at step away
        generalize pending w = ys at step ⊢
        intro tx mem
        cases step with
        | frame => exact away tx mem
        | complete => exact away tx (List.mem_of_mem_erase mem)
        | submit y =>
          rcases List.mem_cons.mp mem with rfl | prev
          · apply Bool.eq_false_iff.mpr
            intro hit
            unfold DMA.transferEvent at noAccess
            split at noAccess <;> exact noAccess (inside _ hit)
          · exact away tx prev
      · intro x hit
        apply preserve impl hs away hit _ (stable x hit)
        intro write
        apply noAccess
        unfold Memory.WritesByte at write
        split at write <;> first | contradiction | simp [Accounting.access, write, inside x hit]
    intro t ht
    obtain ⟨reach, retired, away, stable⟩ := Reachable.invariant_induction base next t ht
    exact ⟨away, stable, safe reach i retired⟩

end Reclamation

end Klean.Lifecycle
