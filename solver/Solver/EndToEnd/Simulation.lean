import Solver.EndToEnd.Transport

/-! Discharge a software contract by implementation refinement. A forward
simulation may relate the two machines by any relation, and may hide concrete
instructions as abstract stutters. `PreservesSteps` requires a state function
and identical labels. Nothing here assumes that contracts survive a simulation
without state correspondence: that correspondence is the `Transfers` premise. -/
namespace Solver.EndToEnd.Simulation
open Solver.Core

variable {P Q : Platform} {M : MachineSemantics P} {N : MachineSemantics Q}
  {proj : Label → Option Label} {init : MachineState P} {abstractInit : MachineState Q}

/-- What the concrete contract `d` may conclude from the abstract contract `c`
across the relation of `S`. Each field may use reachability of both states. -/
structure Transfers (S : ForwardSim M N proj) (init : MachineState P)
    (abstractInit : MachineState Q) (c : Contract Q) (d : Contract P) : Prop where
  pre : c.pre abstractInit → d.pre init
  /-- One concrete step against its abstract image. A hidden step leaves the
  abstract state unchanged, so the abstract guarantee says nothing about it. -/
  step : ∀ s l t u v, Reachable M init s → Reachable N abstractInit u →
    S.rel s u → S.rel t v → M.step s l t → Steps N u (mapTrace proj [l]) v →
    (u = v ∨ c.guarantee u v) → d.guarantee s t
  post : ∀ s u, Reachable M init s → Reachable N abstractInit u →
    S.rel s u → c.post u → d.post s
  trace : ∀ tr s, Steps M init tr s → c.traceSafe (mapTrace proj tr) → d.traceSafe tr

/-- Every concrete execution has a related abstract one. -/
theorem reachable_image (S : ForwardSim M N proj) (start : S.rel init abstractInit)
    {s : MachineState P} (reach : Reachable M init s) :
    ∃ u, Reachable N abstractInit u ∧ S.rel s u := by
  obtain ⟨tr, run⟩ := reach
  obtain ⟨u, path, related⟩ := S.sound_steps run start
  exact ⟨u, ⟨_, path⟩, related⟩

/-- A proof about the abstract machine yields the concrete contract. -/
theorem satisfied (S : ForwardSim M N proj) (start : S.rel init abstractInit)
    {c : Contract Q} {d : Contract P} (transfers : Transfers S init abstractInit c d)
    (impl : ContractSatisfied N abstractInit c) : ContractSatisfied M init d where
  initPre := transfers.pre impl.initPre
  stepGuar s l t reach step := by
    obtain ⟨u, hu, related⟩ := reachable_image S start reach
    obtain ⟨v, path, after⟩ := S.sim s l t u related step
    refine transfers.step s l t u v reach hu related after step path ?_
    cases he : proj l with
    | none =>
      simp only [mapTrace, he] at path
      cases path
      exact Or.inl rfl
    | some e =>
      simp only [mapTrace, he] at path
      cases path with
      | step edge rest =>
        cases rest
        exact Or.inr (impl.stepGuar _ _ _ hu edge)
  reachPost s reach := by
    obtain ⟨u, hu, related⟩ := reachable_image S start reach
    exact transfers.post s u reach hu related (impl.reachPost u hu)
  traceOk tr s run := by
    obtain ⟨u, path, _⟩ := S.sound_steps run start
    exact transfers.trace tr s run (impl.traceOk _ _ path)

/-- A contract stated over an observation of the machine state. -/
def observed {X : Type} (observe : MachineState P → X) (pre post : X → Prop)
    (guarantee : X → X → Prop) (traceSafe : Trace → Prop) : Contract P where
  pre s := pre (observe s)
  post s := post (observe s)
  rely _ _ := True
  guarantee s t := guarantee (observe s) (observe t)
  traceSafe := traceSafe

/-- When related states agree on an observation and the guarantee admits
stuttering, the same observable contract holds on the concrete machine. The
trace property is read through the label projection. -/
theorem satisfied_observed (S : ForwardSim M N proj) (start : S.rel init abstractInit)
    {X : Type} {observe : MachineState P → X} {view : MachineState Q → X}
    (agree : ∀ s u, S.rel s u → observe s = view u)
    {pre post : X → Prop} {guarantee : X → X → Prop} {safe : Trace → Prop}
    (stutter : ∀ x, guarantee x x)
    (impl : ContractSatisfied N abstractInit (observed view pre post guarantee safe)) :
    ContractSatisfied M init
      (observed observe pre post guarantee fun tr => safe (mapTrace proj tr)) := by
  refine satisfied S start ⟨?_, ?_, ?_, fun _ _ _ h => h⟩ impl
  · intro h
    change pre (observe init)
    rw [agree _ _ start]
    exact h
  · intro s _ t u v _ _ before after _ _ abstract
    change guarantee (observe s) (observe t)
    rw [agree s u before, agree t v after]
    rcases abstract with rfl | h
    · exact stutter _
    · exact h
  · intro s u _ _ related h
    change post (observe s)
    rw [agree s u related]
    exact h

/-- Build a simulation whose step obligation may assume that both states are
reachable, so that implementation invariants are available to it. -/
def ofReachable (rel : MachineState P → MachineState Q → Prop)
    (sim : ∀ s l t u, Reachable M init s → Reachable N abstractInit u → rel s u →
      M.step s l t → ∃ v, Steps N u (mapTrace proj [l]) v ∧ rel t v) :
    ForwardSim M N proj where
  rel s u := Reachable M init s ∧ Reachable N abstractInit u ∧ rel s u
  sim s l t u held step := by
    obtain ⟨hs, hu, related⟩ := held
    obtain ⟨v, path, after⟩ := sim s l t u hs hu related step
    obtain ⟨before, run⟩ := hu
    exact ⟨v, path, hs.step step, ⟨_, run.trans path⟩, after⟩

theorem ofReachable_start {rel : MachineState P → MachineState Q → Prop}
    {sim : ∀ s l t u, Reachable M init s → Reachable N abstractInit u → rel s u →
      M.step s l t → ∃ v, Steps N u (mapTrace proj [l]) v ∧ rel t v}
    (start : rel init abstractInit) :
    (ofReachable rel sim).rel init abstractInit :=
  ⟨.refl _, .refl _, start⟩

/-- Replace a caller's software premise by the refinement and the abstract
implementation proof. Both keep their own dependencies in the ledger. -/
theorem discharge_refinement {name : String} {goal : Prop} {c : Contract Q}
    {d : Contract P} {refinement implementation rest : List Assumption}
    (caller : AllAssumptionsHold (requiresContract M init name d :: rest) → goal)
    (refines : AllAssumptionsHold refinement →
      ∃ S : ForwardSim M N proj,
        S.rel init abstractInit ∧ Transfers S init abstractInit c d)
    (proves : AllAssumptionsHold implementation → ContractSatisfied N abstractInit c)
    (ledger : AllAssumptionsHold (refinement ++ (implementation ++ rest))) : goal := by
  have split : ∀ xs ys : List Assumption, AllAssumptionsHold (xs ++ ys) →
      AllAssumptionsHold xs ∧ AllAssumptionsHold ys := by
    intro xs
    induction xs with
    | nil => exact fun _ h => ⟨trivial, h⟩
    | cons _ _ ih =>
      intro ys h
      exact ⟨⟨h.1, (ih ys h.2).1⟩, (ih ys h.2).2⟩
  obtain ⟨first, tail⟩ := split _ _ ledger
  obtain ⟨second, others⟩ := split _ _ tail
  obtain ⟨S, start, transfers⟩ := refines first
  exact discharge caller (satisfied S start transfers (proves second)) others

/-- Sample the abstract machine at cutpoints. A transition can stutter or
consume a finite internal path. It cannot hide any visible event. -/
def silent (N : MachineSemantics Q) : MachineSemantics Q :=
  ⟨fun u l v => l = .tau ∧ ∃ n, Steps N u (List.replicate n .tau) v⟩

/-- A finite certificate covers *all* successors, including at its endpoint.
The extra edge predicate records the application-specific cutpoint checks. -/
inductive Alignment (M : MachineSemantics P) (N : MachineSemantics Q)
    (agree : MachineState P → MachineState Q → Prop)
    (cut : MachineState P → MachineState Q → MachineState Q → Prop) :
    MachineState P → MachineState Q → Prop where
  | done {s u} : agree s u → (∀ l t, ¬M.step s l t) → Alignment M N agree cut s u
  | move {s u t v} : agree s u → cut s u v → M.step s .tau t →
    (∀ l z, M.step s l z → l = .tau ∧ z = t) →
    (silent N).step u .tau v → Alignment M N agree cut t v → Alignment M N agree cut s u

variable {agree : MachineState P → MachineState Q → Prop}
  {cut : MachineState P → MachineState Q → MachineState Q → Prop}

def cutView (M : MachineSemantics P) (N : MachineSemantics Q)
    (agree : MachineState P → MachineState Q → Prop)
    (cut : MachineState P → MachineState Q → MachineState Q → Prop) : View M where
  AbsState := MachineState Q
  represents u s := Alignment M N agree cut s u
  transfer := (silent N).step
  sim u s l z h edge := by
    cases h with
    | done _ stop => exact False.elim (stop _ _ edge)
    | move _ _ _ det path tail =>
      obtain ⟨rfl, rfl⟩ := det _ _ edge
      exact ⟨_, path, tail⟩

def cutpoints (M : MachineSemantics P) (N : MachineSemantics Q)
    (agree : MachineState P → MachineState Q → Prop)
    (cut : MachineState P → MachineState Q → MachineState Q → Prop) :
    ForwardSim M (silent N) some where
  rel := Alignment M N agree cut
  sim s l t u h edge := by
    obtain ⟨v, path, tail⟩ := (cutView M N agree cut).sim u s l t h edge
    exact ⟨v, Steps.single path, tail⟩

theorem Alignment.agrees {s u} (h : Alignment M N agree cut s u) : agree s u := by
  cases h <;> assumption

/-- A deterministic internal execution ending at a terminal state fixes
every observable result, even when sampled with different step counts. -/
theorem suffix {s t z : MachineState Q} {tr ts}
    (det : ∀ a l b k c, N.step a l b → N.step a k c → b = c)
    (stop : ∀ l a, ¬N.step z l a)
    (run : Steps N s tr z) (path : Steps N s ts t) : Reachable N t z := by
  induction path generalizing tr with
  | refl => exact ⟨_, run⟩
  | step edge _ ih =>
    cases run with
    | refl => exact False.elim (stop _ _ edge)
    | step first rest =>
      cases det _ _ _ _ _ edge first
      exact ih rest

theorem silent_reachable {s t : MachineState Q} (h : Reachable (silent N) s t) :
    Reachable N s t := by
  refine Reachable.invariant_induction (Inv := Reachable N s) (.refl _) ?_ _ h
  rintro _ _ _ ⟨_, pre⟩ ⟨_, _, path⟩
  exact ⟨_, pre.trans path⟩

end Solver.EndToEnd.Simulation
