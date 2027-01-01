import Solver.Machine.Interrupt

namespace Solver.Machine.Interrupt
open Solver.Core

variable {P : Platform} {ports : Ports P} {M : MachineSemantics (platform P)}
  {s t : MachineState (platform P)} {tr : Trace} {v d c : Nat}

/-- A pending bit must have existed at entry or have been raised since.
Masking and routing changes do not create new pending bits. -/
theorem pending_origin (frame : Frame ports M) (run : Steps M s tr t)
    (pending : t.irq.pending d v = true) :
    s.irq.pending d v = true ∨ .vis (.irqRaise d v) ∈ tr := by
  induction run with
  | refl => exact .inl pending
  | @step a b _ l _ hs _ ih =>
    rcases ih pending with bit | later
    · rcases frame a l b hs with ⟨out, irq, same⟩ | ⟨same, _⟩
      · rw [same] at bit
        cases irq with
        | raise =>
          simp [Controller.raise] at bit
          grind
        | deliverIRQ =>
          simp only [deliver] at bit
          split at bit <;> simp_all
        | returnIRQ => exact .inl bit
      · rw [same] at bit
        exact .inl bit
    · exact .inr (List.mem_cons_of_mem _ later)

/-- Use the routing at delivery. Other sources can share the vector,
including pending requests at the start of the interval. Only a source
that could actually reach this CPU needs to be disambiguated. -/
theorem routed_delivery {u : MachineState (platform P)}
    (frame : Frame ports M) (run : Steps M s tr t)
    (fresh : s.irq.pending d v = false)
    (unique : ∀ j, t.irq.routing j v c = true → t.irq.pending j v = true → j = d)
    (entry : M.step t (.vis (.irqDeliver c v)) u) :
    .vis (.irqRaise d v) ∈ tr ∧ Deliverable ports t c d v ∧
      u.irq.pending d v = false ∧ u.irq.inService c = v :: t.irq.inService c := by
  rcases frame _ _ _ entry with ⟨out, irq, same⟩ | ⟨_, _, _, other⟩
  · obtain ⟨j, ready, clear, stack⟩ := delivery_requires irq
    obtain ⟨bit, route, _⟩ := ready.2.2.2.1
    have eq := unique j route bit
    subst j
    rw [same]
    exact ⟨(pending_origin frame run bit).resolve_left (by simp [fresh]), ready, clear, stack⟩
  · exact (other _ rfl rfl).elim

/-- Delivery hides the device identity. Recover it from a fresh vector
and the sources observed during the wait, even with coalesced requests. -/
theorem attributed_delivery {u : MachineState (platform P)}
    (frame : Frame ports M) (run : Steps M s tr t)
    (fresh : ∀ j, s.irq.pending j v = false)
    (unique : ∀ j, .vis (.irqRaise j v) ∈ tr → j = d)
    (entry : M.step t (.vis (.irqDeliver c v)) u) :
    .vis (.irqRaise d v) ∈ tr ∧ Deliverable ports t c d v ∧
      u.irq.pending d v = false ∧ u.irq.inService c = v :: t.irq.inService c := by
  apply routed_delivery frame run (fresh d) _ entry
  intro j _ bit
  exact unique j ((pending_origin frame run bit).resolve_left (by simp [fresh]))

end Solver.Machine.Interrupt
