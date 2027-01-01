import Solver.Certificate.Execution
import Solver.Machine.DMA

/-! Refine logical reclamation into revocation, cache flush and physical
release. A completion may change memory without issuing a new access. -/
namespace Solver.Machine.Transaction
open Solver.Core Solver.EndToEnd

variable {base : Platform} {d : DeviceSpec} {P : Platform}

/-- At the logical release point the allocator still owns the pages.
Any remaining reference (including a handler's) or pinned transfer to
these pages must be reflected in the transaction. -/
def tracking (read : MachineState P → State) (a : Allocation P)
    (before : MachineState P → DMA.State base d) (r : Region) : Contract P where
  pre _ := True
  post s := a.reclaimed s →
    (∀ addr, r addr = true ↔ a.overlaps addr 1) ∧
    (∀ c addr, addr ∈ (before s).memorySys.refs c → a.overlaps addr 1 →
      (read s).code ≠ [] ∨ (read s).irq ≠ []) ∧
    (∀ tx ∈ (before s).iommu.outstanding, a.overlaps tx.pa 1 → (read s).bus ≠ .idle)
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

/-- This includes hidden writes on completion as well as labelled reads
and writes. No bound on the number of subsequent hardware steps. -/
theorem isolated_suffix {s t : DMA.State base d} {r : Region} {tr : Trace}
    (isolated : DMA.Isolated s r) (path : Steps (DMA.machine base d) s tr t) :
    DMA.Isolated t r ∧ (∀ l ∈ tr, DMA.Avoids r l) ∧
      ∀ addr, r addr = true → t.memory addr = s.memory addr := by
  induction path with
  | refl => exact ⟨isolated, by simp, fun _ _ => rfl⟩
  | step hs _ ih =>
    obtain ⟨avoids, stable⟩ := DMA.isolated_access isolated hs
    obtain ⟨last, rest, same⟩ := ih (DMA.isolated_step isolated hs)
    refine ⟨last, ?_, fun addr ha => (same addr ha).trans (stable addr ha)⟩
    intro l mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact avoids
    · exact rest l tail

def physicalRelease (s : DMA.State base d) (r : Region) : Prop :=
  ∃ t, Steps (DMA.machine base d) s [.tau, .tau, .tau] t ∧ DMA.Free t r ∧
    ∀ tr u, Steps (DMA.machine base d) t tr u →
      DMA.Isolated u r ∧ (∀ l ∈ tr, DMA.Avoids r l) ∧
        ∀ addr, r addr = true → u.memory addr = t.memory addr

variable (M : MachineSemantics P) (init : MachineState P) (read : MachineState P → State)
  (p : Program) (a : Allocation P) (before : MachineState P → DMA.State base d) (r : Region)

/-- The drained condition is derived from replay and accounting. Revocation
and a full acknowledged flush are a sufficient physical implementation. -/
theorem reclaim_sound {n : Nat} (ok : check p n = true)
    (h : AllAssumptionsHold (requiresContract M init "allocation accounting"
      (tracking read a before r) :: residual M init read p a)) :
    noAccessAfterFree M init a ∧
      ∀ s, Reachable M init s → a.reclaimed s → physicalRelease (before s) r := by
  refine ⟨driver_no_access_after_free M init read p a ok h.2, ?_⟩
  intro s hr freed
  have hf := (h.2.1.reachPost s hr).mp freed
  obtain ⟨hc, hd⟩ := reachable_safe M init read p a ok h.2 s hr
  simp [cpuSafe, dmaSafe, hf] at hc hd
  obtain ⟨bytes, refs, transfers⟩ := h.1.reachPost s hr freed
  have drained : DMA.drained (before s) r := by
    simp only [DMA.drained, List.any_eq_false]
    constructor
    · intro c addr mem hit
      obtain ⟨_, ⟨⟨⟨⟨⟨code, irq⟩, _⟩, _⟩, _⟩, _⟩⟩ := hc
      exact (refs c addr mem ((bytes addr).mp hit)).elim (· code) (· irq)
    · intro tx mem hit
      exact transfers tx mem ((bytes tx.pa).mp hit) hd.2.2
  obtain ⟨t, steps, free, isolated⟩ := DMA.teardown_reaches_free (before s) r drained
  exact ⟨t, steps, free, fun _ _ path => isolated_suffix isolated path⟩

/-- Both software proofs must refer to the same initial state and machine.
The device specification remains a separate premise. -/
theorem reclaim_refined {n : Nat} (ok : check p n = true)
    (accounted : ContractSatisfied M init (tracking read a before r))
    (implemented : ContractSatisfied M init (software M read p a))
    (h : AllAssumptionsHold [hardware M init read p a]) :
    noAccessAfterFree M init a ∧
      ∀ s, Reachable M init s → a.reclaimed s → physicalRelease (before s) r :=
  discharge (name := "projected software effects")
    (discharge (name := "allocation accounting")
      (reclaim_sound M init read p a before r ok) accounted) implemented h

end Solver.Machine.Transaction
