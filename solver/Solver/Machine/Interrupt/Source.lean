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

/-- A trace with a state predicate holding at every boundary. -/
inductive Throughout {Q : Platform} (M : MachineSemantics Q) (live : MachineState Q → Prop) :
    MachineState Q → Trace → MachineState Q → Prop where
  | done {s : MachineState Q} (bit : live s) : Throughout M live s [] s
  | step {s u t : MachineState Q} {l : Label} {tr : Trace} (bit : live s) (hs : M.step s l u)
      (tail : Throughout M live u tr t) : Throughout M live s (l :: tr) t

/-- The request remains set even if a different source on this vector is delivered. -/
abbrev PendingThroughout (M : MachineSemantics (platform P)) (d v : Nat) :=
  Throughout M (fun s => s.irq.pending d v = true)

/-- Locate the transition from clear to set. A repeated raise cannot
move the beginning of this interval past an intervening write. -/
theorem pending_since (frame : Frame ports M) (run : Steps M s tr t)
    (pending : t.irq.pending d v = true) :
    PendingThroughout M d v s tr t ∨
    ∃ pre before raised wait, tr = pre ++ .vis (.irqRaise d v) :: wait ∧
      Steps M s pre before ∧ before.irq.pending d v = false ∧
      M.step before (.vis (.irqRaise d v)) raised ∧ PendingThroughout M d v raised wait t := by
  induction run with
  | refl => exact .inl (.done pending)
  | @step a b _ l tr hs _ ih =>
    rcases ih pending with held | ⟨pre, before, raised, wait, rfl, prior, off, first, rest⟩
    · cases bit : a.irq.pending d v with
      | true => exact .inl (.step bit hs held)
      | false =>
        have on : b.irq.pending d v = true := by cases held <;> assumption
        have eq := (pending_origin frame (Steps.single hs) on).resolve_left (by simp [bit])
        obtain rfl := List.mem_singleton.mp eq
        exact .inr ⟨[], a, b, tr, rfl, .refl _, bit, hs, held⟩
    · exact .inr ⟨l :: pre, before, raised, wait, rfl, .step hs prior, off, first, rest⟩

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
