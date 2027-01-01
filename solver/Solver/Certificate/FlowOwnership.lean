import Solver.EndToEnd.Flow
import Solver.ThirdParty.Iris

/-! Interpret a checked Flow holding as an Iris resource. The interpretation
must justify individual action updates. Control flow and block effects use
the same residual assumptions as the underlying balance certificate. -/
namespace Solver.Certificate.FlowOwnership
open Solver.Core Solver.EndToEnd.Flow Klean.Flow Iris

variable {A : Type _} [UORA A] (resource : List String → A)

/-- The caller supplies the resource semantics of each successful action.
An acquisition, in particular, does not grant arbitrary ghost ownership. -/
def ActionUpdates (cfg : Cfg) : Prop :=
  ∀ b, ∀ act ∈ actionsAt cfg b, ∀ held next,
    balanceStepK held act = some next → resource held ~~> resource next

/-- Exclusive ghost state tracks the complete list, including repeated kinds.
The token records the observation without conferring rights over physical memory. -/
def snapshot (held : List String) : Option (Excl (DiscreteO (List String))) :=
  some (.excl ⟨held⟩)

theorem snapshot_updates (cfg : Cfg) : ActionUpdates snapshot cfg := by
  intro b act member held next step
  exact Update.option _ _ (Update.exclusive (by trivial))

theorem snapshot_exclusive (held other : List String) :
    UPred.ownM (snapshot held) ∗ UPred.ownM (snapshot other) ⊢ False :=
  (UPred.ownM_op _ _).mpr.trans (UPred.ownM_invalid _ (fun h => h))

private theorem list_update {cfg : Cfg} (actions : ActionUpdates resource cfg)
    {held next acts : List String} {b : Nat} (subset : acts ⊆ actionsAt cfg b)
    (ok : balanceListK held acts = some next) :
    resource held ~~> resource next := by
  induction acts generalizing held with
  | nil =>
    simp only [balanceListK, Option.some.injEq] at ok
    exact ok ▸ Update.id
  | cons act rest ih =>
    cases step : balanceStepK held act with
    | none => simp [balanceListK, step] at ok
    | some mid =>
      simp only [balanceListK, step] at ok
      have first := actions b act (subset List.mem_cons_self) held mid step
      exact first.trans (ih (fun _ h => subset (List.mem_cons_of_mem _ h)) ok)

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}
    {cfg : Cfg} {inv : Inv} {entry post : List String}

/-- Every reachable holding can replace the entry resource under an arbitrary
separate assertion. Failed effects remain observable through the option type. -/
theorem verified (actions : ActionUpdates resource cfg)
    (read : MachineState P → Point) (bound : cfg.entry < cfg.n)
    (checked : checkInvE cfg inv entry post = true)
    (ledger : AllAssumptionsHold (residual M init read cfg entry)) (frame : UPred A) :
    ∀ s, Reachable M init s → ∃ held, (read s).held = some held ∧
      (UPred.ownM (resource entry) ∗ frame ⊢ |==> (UPred.ownM (resource held) ∗ frame)) := by
  have cert := Solver.EndToEnd.Flow.verified bound checked M init read ledger
  have start : read init = ⟨some cfg.entry, some entry⟩ := cert.initPre
  let Inv s := Reachable M init s ∧ ∃ held, (read s).held = some held ∧
    (resource entry ~~> resource held)
  have initial : Inv init := ⟨.refl _, entry, by rw [start], Update.id⟩
  have step : ∀ s l t, Inv s → M.step s l t → Inv t := by
    rintro s l t ⟨hr, held, eq, upd⟩ edge
    refine ⟨hr.step edge, ?_⟩
    rcases cert.stepGuar s l t hr edge with same | ⟨⟨b, pc, _⟩, effect⟩
    · exact ⟨held, by rw [same, eq], upd⟩
    have good : safe cfg post (read s) := cert.reachPost s hr
    simp only [safe, pc, eq, Option.some.injEq] at good
    obtain ⟨_, rfl, _, ⟨out, done⟩, _⟩ := good
    have result := effect b pc
    rw [eq, Option.bind_some, done] at result
    have block := list_update resource actions (b := b)
      (fun _ h => (List.mem_filter.mp h).1) done
    exact ⟨out, result, upd.trans block⟩
  intro s hr
  obtain ⟨_, held, eq, upd⟩ := Reachable.invariant_induction initial step s hr
  exact ⟨held, eq, UPred.ownM_update_frame upd frame⟩

/-- Transfer a framed update through a forward simulation. Hidden steps are
allowed, but related states must agree on the holding observation. -/
theorem refined {Q : Platform} {N : MachineSemantics Q} {proj : Label → Option Label}
    (actions : ActionUpdates resource cfg) (sim : ForwardSim N M proj)
    {start : MachineState Q} (related : sim.rel start init)
    (read : MachineState P → Point) (observe : MachineState Q → Option (List String))
    (agree : ∀ t s, sim.rel t s → observe t = (read s).held)
    (bound : cfg.entry < cfg.n) (checked : checkInvE cfg inv entry post = true)
    (ledger : AllAssumptionsHold (residual M init read cfg entry))
    (frame : UPred A) :
    ∀ t, Reachable N start t → ∃ held, observe t = some held ∧
      (UPred.ownM (resource entry) ∗ frame ⊢ |==> (UPred.ownM (resource held) ∗ frame)) := by
  refine sim.sound_safety related ?_ (verified resource actions read bound checked ledger frame)
  intro t s rel h
  rw [agree t s rel]
  exact h

end Solver.Certificate.FlowOwnership
