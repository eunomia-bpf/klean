import Solver.CallGraph.Match
import Solver.CallGraph.IndirectTarget

namespace Solver.CallGraph
open Solver.Core

/-- Ranks increase from callees to callers. Within a rank only strictly
shorter prefixes may be used, even for a singleton self-loop. -/
theorem bottomUp {I : Type} (rank : I → Nat) (claim : I → Nat → Prop)
    (step : ∀ i n, (∀ j, rank j < rank i → ∀ m, claim j m) →
      (∀ j, rank j = rank i → ∀ m, m < n → claim j m) → claim i n) :
    ∀ i n, claim i n := by
  suffices ∀ r n i, rank i = r → claim i n from fun i n => this _ n i rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r lower =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n shorter =>
      intro i hi
      exact step i n (fun j h m => lower _ (hi ▸ h : rank j < r) m j rfl)
        (fun j h m hm => shorter m hm j (h.trans hi))

variable {P : Platform} {Input I : Type} {M : MachineSemantics P}

/-- All finite prefixes through n transitions. The last guarantee is
checked only if its destination is also in the prefix. -/
def Summary.Through (s : Summary P Input) (M : MachineSemantics P) (n : Nat) : Prop :=
  ∀ x init, (s.contract x init).pre init → s.rely x init →
    ∀ t u, Steps M init t u → t.length ≤ n →
      (s.contract x init).post u ∧ (s.contract x init).traceSafe t ∧
      (t.length < n → ∀ l v, M.step u l v → (s.contract x init).guarantee u v)

theorem Summary.complete {s : Summary P Input} (all : ∀ n, s.Through M n) :
    s.Valid M := by
  intro x init pre rely
  refine ⟨pre, ?_, ?_, ?_⟩
  · rintro u l v ⟨t, h⟩ edge
    exact (all (t.length + 1) x init pre rely t u h (by omega)).2.2 (by omega) l v edge
  · rintro u ⟨t, h⟩
    exact (all _ x init pre rely t u h (Nat.le_refl _)).1
  · intro t u h
    exact (all _ x init pre rely t u h (Nat.le_refl _)).2.1

/-- One unfolding of the body transformer must refine the proposed
summary. Lower components supply complete implementation proofs. -/
theorem close (rank : I → Nat) (spec : I → Summary P Input) (machine : I → MachineSemantics P)
    (unfoldBody : ∀ i n, (∀ j, rank j < rank i → (spec j).Valid (machine j)) →
      (∀ j, rank j = rank i → ∀ m, m < n → (spec j).Through (machine j) m) →
      (spec i).Through (machine i) n) : ∀ i, (spec i).Valid (machine i) :=
  fun i => Summary.complete (bottomUp rank (fun j => (spec j).Through (machine j))
    (fun j n prior => unfoldBody j n (fun k h => Summary.complete (prior k h))) i)

/-! Reflective instance for projected effects. An arbitrary return does
not imply a change to memory or a resource. An unresolved call still
needs a binding for every excluded effect. -/

inductive Effect where
  | result | write | resource
  deriving DecidableEq, Repr

inductive Site where
  | known (abi : Nat) (table : Table)
  | unknown (mayWrite mayChangeResource : Bool)

def Site.fallback (write resource : Bool) : List Effect :=
  [.result] ++ (if write then [.write] else []) ++ (if resource then [.resource] else [])

structure Row where
  /-- Digest of the unit and definition. The binding premise connects it
  to execution, independently of any source name. -/
  implementation : Nat
  rank : Nat
  abi : Nat
  direct : List Effect
  sites : List Site
  effects : List Effect

/-- Balanced by the producer. Each leaf checks its own key, so a bad pivot
can only cause a failed lookup. Subtrees can be replayed separately. -/
inductive Graph where
  | leaf (key : Nat) (row : Row)
  | fork (pivot : Nat) (left right : Graph)

def Graph.toList : Graph → List Row
  | .leaf _ r => [r]
  | .fork _ a b => a.toList ++ b.toList

def Graph.lookup (i : Nat) : Graph → Option Row
  | .leaf key r => if i == key then some r else none
  | .fork k a b => if i < k then a.lookup i else b.lookup i

theorem Graph.member {g : Graph} {i : Nat} {r : Row} (found : g.lookup i = some r) :
    r ∈ g.toList := by
  induction g with
  | leaf key row => simp [lookup] at found; simp [toList, found.2]
  | fork k a b left right =>
    simp only [lookup] at found
    simp only [toList, List.mem_append]
    split at found
    · exact .inl (left found)
    · exact .inr (right found)

def covers (xs ys : List Effect) : Bool := xs.all fun e => decide (e ∈ ys)

def checkSite (g : Graph) (r : Row) : Site → Bool
  | .unknown w c => covers (Site.fallback w c) r.effects
  | .known abi t => t.check && t.targets.all fun j =>
    match g.lookup j with
    | none => false
    | some b => (b.abi == abi && decide (b.rank ≤ r.rank)) && covers b.effects r.effects

def checkPart (g : Graph) (part : Graph) : Bool :=
  part.toList.all fun r => covers r.direct r.effects && r.sites.all (checkSite g r)

theorem combine {g a b : Graph} (k : Nat) (left : checkPart g a = true)
    (right : checkPart g b = true) : checkPart g (.fork k a b) = true := by
  simp only [checkPart, Graph.toList, List.all_append, Bool.and_eq_true]
  exact ⟨left, right⟩

def check (g : Graph) : Bool := checkPart g g

structure Observations where
  hit : Row → Table → Nat → Prop
  external : Row → Bool → Bool → Effect → Prop

def ExternalsBound (g : Graph) (obs : Observations) : Prop :=
  ∀ r ∈ g.toList, ∀ w c, Site.unknown w c ∈ r.sites →
    ∀ e, obs.external r w c e → e ∈ Site.fallback w c

/-- A finite call prefix ending at an observable effect. The local projection
overapproximates all control paths and can include any number of prior returns. -/
inductive Emits (g : Graph) (obs : Observations) : Row → Nat → Effect → Prop where
  | here {r e} : e ∈ r.direct → Emits g obs r 0 e
  | external {r w c e} : Site.unknown w c ∈ r.sites → obs.external r w c e → Emits g obs r 0 e
  | call {r abi t j b n e} : Site.known abi t ∈ r.sites → obs.hit r t j →
      g.lookup j = some b → Emits g obs b n e → Emits g obs r (n + 1) e

variable {g : Graph}

private theorem covered {xs ys : List Effect} (h : covers xs ys = true) :
    ∀ e ∈ xs, e ∈ ys :=
  fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

theorem sound (ok : check g = true) {obs : Observations}
    (external : ExternalsBound g obs)
    (targets : ∀ r ∈ g.toList, ∀ abi t, Site.known abi t ∈ r.sites → t.check = true →
      ∀ j, obs.hit r t j → j ∈ t.targets) :
    ∀ r n, r ∈ g.toList → ∀ e, Emits g obs r n e → e ∈ r.effects := by
  apply bottomUp Row.rank
  intro r n prior shorter mem e run
  obtain ⟨own, calls⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r mem)
  cases run with
  | here h => exact covered own e h
  | external site h => exact covered (List.all_eq_true.mp calls _ site) e (external r mem _ _ site e h)
  | @call _ abi t j b m _ site target found nested =>
    have good := List.all_eq_true.mp calls _ site
    unfold checkSite at good
    obtain ⟨table, edges⟩ := Bool.and_eq_true_iff.mp good
    have edge := List.all_eq_true.mp edges j (targets r mem abi t site table j target)
    simp only [found, Bool.and_eq_true, decide_eq_true_eq] at edge
    have inGraph := Graph.member found
    apply covered edge.2
    rcases Nat.lt_or_eq_of_le edge.1.2 with lt | eq
    · exact prior b lt m inGraph e nested
    exact shorter b eq m (Nat.lt_succ_self _) inGraph e nested

/-- The observation can select an arbitrary region or resource. Its entry
value is universally quantified and no return value is constrained. -/
def frame {R : Type} (read : MachineState P → R) (value : R) : Contract P where
  pre s := read s = value
  post s := read s = value
  rely _ _ := True
  guarantee u v := read v = read u
  traceSafe _ := True

/-- The projection records actual calls independently of the proposed sets.
Each table can have its own selector, memory projection and ownership token. -/
def TablesBound (g : Graph) (M : MachineSemantics P) (init : MachineState P)
    (obs : Observations) : Prop :=
  ∀ r ∈ g.toList, ∀ abi t, Site.known abi t ∈ r.sites →
    ∃ read owns, ∃ actual : MachineState P → Option Nat, Binding M init t read owns ∧
      (∀ s j, Reachable M init s → actual s = some j →
        ∃ i, i < t.initial.length ∧ read s i = j) ∧
      ∀ j, obs.hit r t j → ∃ s, Reachable M init s ∧ actual s = some j

def Verified (g : Graph) : Prop :=
  ∀ {P : Platform} {R : Type} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → R) (obs : Observations) (r : Row) (e : Effect), r ∈ g.toList → e ∉ r.effects →
    AllAssumptionsHold [⟨"initializer, ownership and dispatch binding", .binaryBinding,
      TablesBound g M init obs⟩, ⟨"unresolved call effects", .softwareContract,
      ExternalsBound g obs⟩, ⟨"implementation and effect projection", .binaryBinding,
      ∀ s l u, Reachable M init s → M.step s l u → read u ≠ read s → ∃ n, Emits g obs r n e⟩] →
    ContractSatisfied M init (frame read (read init))

theorem verified (ok : check g = true) : Verified g := by
  intro P R M init read obs r e mem absent ledger
  have safe := sound ok (obs := obs) ledger.2.1 (by
    intro b hb abi t site table j taken
    obtain ⟨readSlot, owns, actual, bound, dispatch, occurs⟩ := ledger.1 b hb abi t site
    obtain ⟨s, hr, called⟩ := occurs j taken
    exact included table bound dispatch s j hr called)
  have same : ∀ s l u, Reachable M init s → M.step s l u → read u = read s := by
    intro s l u hr edge
    apply Classical.byContradiction
    intro h
    obtain ⟨n, emitted⟩ := ledger.2.2.1 s l u hr edge h
    exact absent (safe r n mem e emitted)
  refine ⟨rfl, same, ?_, fun _ _ _ => trivial⟩
  suffices ∀ s, Reachable M init s → Reachable M init s ∧ read s = read init from
    fun s h => (this s h).2
  apply Reachable.invariant_induction
  · exact ⟨.refl _, rfl⟩
  rintro s l u ⟨hr, ih⟩ edge
  exact ⟨hr.step edge, (same s l u hr edge).trans ih⟩

end Solver.CallGraph
