import Solver.Certificate.Execution
import Solver.Certificate.Path

/-! Transfer an implementation proof along a simulation. Hidden instructions
may stutter but may not touch the tracked allocation. Hardware behavior on the
concrete machine remains a separate premise. -/
namespace Solver.EndToEnd
open Solver.Core Solver.Machine.Transaction Solver.Certificate.Path

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}
  {read : MachineState P → State} {a : Allocation P}
  {b : Binding} {regs : Registers} {p : Program}

/-- State and label obligations of a translation to a projected transaction.
The projection may rename addresses and forget unrelated instructions. -/
structure TransactionRefinement (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (b : Binding) (regs : Registers) (p : Program) where
  project : Label → Option Label
  simulation : ForwardSim M (execution b regs p) project
  start : simulation.rel init (encode (initial p))
  states : ∀ s u, simulation.rel s u →
    read s = decode b u ∧ (a.reclaimed s ↔ (region b).reclaimed u)
  effects : ∀ l, autonomous l = false →
    match project l with
    | none => ¬ touches a l
    | some e => autonomous e = false ∧ (touches a l → touches (region b) e)

theorem TransactionRefinement.satisfied
    (r : TransactionRefinement M init read a b regs p) :
    ContractSatisfied M init (software M read p a) := by
  have impl := implementation b regs p
  have lift : ∀ s, Reachable M init s → ∃ u,
      Reachable (execution b regs p) (encode (initial p)) u ∧ r.simulation.rel s u := by
    rintro s ⟨tr, steps⟩
    obtain ⟨u, trace, rel⟩ := r.simulation.sound_steps steps r.start
    exact ⟨u, ⟨_, trace⟩, rel⟩
  constructor
  · exact (r.states _ _ r.start).1.trans impl.initPre
  · intro s _ t hr _ l step source
    obtain ⟨u, hu, rel⟩ := lift s hr
    obtain ⟨v, trace, after⟩ := r.simulation.sim _ _ _ _ rel step
    have labels := r.effects l source
    change (read t = read s ∨ read t ∈ cpu p (read s)) ∧ _
    rw [(r.states _ _ rel).1, (r.states _ _ after).1]
    cases he : r.project l with
    | none =>
      simp only [mapTrace, he] at trace labels
      cases trace
      exact ⟨Or.inl rfl, fun access => False.elim (labels access)⟩
    | some e =>
      simp only [mapTrace, he] at trace labels
      cases trace with
      | step edge rest =>
        cases rest
        have ok := impl.stepGuar _ _ _ hu edge e edge labels.1
        exact ⟨ok.1, fun access => ok.2 (labels.2 access)⟩
  · intro s hr
    obtain ⟨u, hu, rel⟩ := lift s hr
    obtain ⟨eq, freed⟩ := r.states _ _ rel
    exact freed.trans ((impl.reachPost u hu).trans (by rw [eq]))
  · exact fun _ _ _ => trivial

def translation (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (b : Binding) (regs : Registers) (p : Program) : Assumption :=
  ⟨"transaction simulation and physical footprint", .binaryBinding,
    Nonempty (TransactionRefinement M init read a b regs p)⟩

/-- Transfer the checked witness to any derivation of these paths under
the same ordering and drain settings. The remaining obligations concern
the actual translation and device, independently of the search procedure. -/
theorem linked_transaction {s : Slice} {q : Program} {n : Nat}
    (witness : Realizes s p) (ok : check p n = true) (derived : Realizes s q)
    (release : p.releaseOrders = q.releaseOrders) (reset : p.resetDrains = q.resetDrains)
    (h : AllAssumptionsHold [translation M init read a b regs q, hardware M init read q a]) :
    noAccessAfterFree M init a := by
  obtain rfl := witness.unique derived release reset
  obtain ⟨r⟩ := h.1
  exact discharge (name := "projected software effects")
    (driver_no_access_after_free M init read p a ok) r.satisfied h.2

end Solver.EndToEnd
