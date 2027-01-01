import Solver.EndToEnd.Flow

/-! A resource frame for an entire set of mutually recursive functions.
Each row overapproximates the calls possible anywhere in a body. Open
effects permit arbitrary changes, including failure of the resource
interpreter. They cannot be treated as silent returns. -/
namespace Solver.EndToEnd.CallFrame
open Solver.Core Klean.Flow

structure Body where
  cfg : Cfg
  openEffects : Nat
  calls : List Nat

abbrev Graph := List Body

def silent (cfg : Cfg) : Bool := cfg.actions.all (fun a => a.2 == "ret")

/-- Dense indices in the proposed set. Each outgoing edge must stay inside. -/
def check (g : Graph) (n : Nat) : Bool :=
  g.length == n && g.all fun b =>
    (b.openEffects == 0 && silent b.cfg) && b.calls.all (· < n)

structure Point (R : Type) where
  stack : List Nat
  held : R

variable {R : Type} {g : Graph} {n : Nat}

/-- A caller can issue calls in any order and any number of times.
The empty stack denotes completion of this invocation. -/
inductive Move (g : Graph) : Point R → Point R → Prop where
  | call {i tail r b j} : g[i]? = some b → j ∈ b.calls →
      Move g ⟨i :: tail, r⟩ ⟨j :: i :: tail, r⟩
  | ret {i tail r} : Move g ⟨i :: tail, r⟩ ⟨tail, r⟩
  | unknown {i tail r y} : (∀ b, g[i]? = some b → (b.openEffects == 0 && silent b.cfg) ≠ true) →
      Move g ⟨i :: tail, r⟩ y

def intact (n : Nat) (r : R) (x : Point R) : Prop :=
  (∀ i ∈ x.stack, i < n) ∧ x.held = r

theorem preserve (ok : check g n = true) {x y : Point R} {r : R}
    (hx : intact n r x) (step : Move g x y) : intact n r y := by
  obtain ⟨len, rows⟩ := Bool.and_eq_true_iff.mp ok
  have row := List.all_eq_true.mp rows
  cases step with
  | call found edge =>
    have closed := (Bool.and_eq_true_iff.mp (row _ (List.mem_of_getElem? found))).2
    refine ⟨fun k mem => ?_, hx.2⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact of_decide_eq_true (List.all_eq_true.mp closed _ edge)
    · exact hx.1 k rest
  | ret => exact ⟨fun i mem => hx.1 i (List.mem_cons_of_mem _ mem), hx.2⟩
  | @unknown i tail held y openRow =>
    have bound : i < g.length := by
      rw [beq_iff_eq.mp len]
      exact hx.1 i (List.mem_cons_self ..)
    exact False.elim (openRow _ (List.getElem?_eq_getElem bound)
      (Bool.and_eq_true_iff.mp (row _ (List.getElem_mem bound))).1)

variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point R)

/-- The contract covers every nested activation, including nonterminating
executions. The entry resource value need not be empty. -/
def frame (read : MachineState P → Point R) (n i : Nat) (r : R) : Contract P where
  pre s := read s = ⟨[i], r⟩
  post s := intact n r (read s)
  rely _ _ := True
  guarantee s t := (read t).held = (read s).held
  traceSafe _ := True

def residual (g : Graph) (i : Nat) (r : R) : List Assumption :=
  [⟨"invocation entry and call, return, effect and interference binding", .binaryBinding,
    read init = ⟨[i], r⟩ ∧ ∀ s l t, M.step s l t →
      read t = read s ∨ Move g (read s) (read t)⟩]

def Verified (g : Graph) (n : Nat) : Prop :=
  ∀ {P : Platform} {R : Type} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point R) (i : Nat) (r : R), i < n →
    AllAssumptionsHold (residual M init read g i r) →
    ContractSatisfied M init (frame read n i r)

theorem verified (ok : check g n = true) : Verified g n := by
  intro P R M init read i r bound ledger
  have start : read init = ⟨[i], r⟩ := ledger.1.1
  have initial : intact n r (read init) := by
    rw [start]
    exact ⟨by simpa using bound, rfl⟩
  have post := View.frameLift_sound (M := M) read (fun x _ y => Move g x y)
    ledger.1.2 initial (fun _ _ _ h step => preserve ok h step)
  exact ⟨start, fun s _ t hr step => (post t (hr.step step)).2.trans (post s hr).2.symm,
    post, fun _ _ _ => trivial⟩

private theorem neutral {cfg : Cfg} (quiet : silent cfg = true) (b : Nat)
    (h : List String) : excludesList h (actionsAt cfg b) = true ∧
      blockEffect h (actionsAt cfg b) = some h := by
  have only : ∀ a ∈ actionsAt cfg b, a = "ret" := by
    intro a mem
    obtain ⟨pair, hit, rfl⟩ := List.mem_map.mp mem
    exact beq_iff_eq.mp (List.all_eq_true.mp quiet pair (List.mem_filter.mp hit).1)
  generalize actionsAt cfg b = acts at *
  induction acts with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    have hr := ih (fun x hx => only x (List.mem_cons_of_mem _ hx))
    have := only a (List.mem_cons_self ..)
    subst a
    exact hr

variable (obs : MachineState P → Flow.Point) (stack : MachineState P → List Nat)

def observe (s : MachineState P) : Point (Option (List String)) :=
  ⟨stack s, (obs s).held⟩

/-- Resource preservation implements the precise block effect contract
for bodies whose only projected actions are returns. -/
theorem effects {cfg : Cfg} {i : Nat} {entry : List String} (quiet : silent cfg = true)
    (impl : ContractSatisfied M init (frame (observe obs stack) n i (some entry))) :
    ContractSatisfied M init (Flow.effects cfg obs) := by
  refine ⟨trivial, ?_, fun _ _ => trivial, fun _ _ _ => trivial⟩
  intro s l t hr step _ b _
  have keep : (obs t).held = (obs s).held := impl.stepGuar s l t hr step
  rw [keep]
  cases (obs s).held with
  | none => rfl
  | some h => exact (neutral quiet b h).2.symm

def bindings (g : Graph) (i : Nat) (cfg : Cfg) (entry : List String) : List Assumption :=
  ⟨"block entry and control-flow binding", .binaryBinding,
    obs init = ⟨some cfg.entry, some entry⟩ ∧
    ∀ s l t, M.step s l t → obs t ≠ obs s → Flow.control cfg (obs s) (obs t)⟩ ::
    residual M init (observe obs stack) g i (some entry)

def Balanced (g : Graph) (n : Nat) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (obs : MachineState P → Flow.Point) (stack : MachineState P → List Nat)
    (i : Nat) (b : Body) (entry : List String), i < n → g[i]? = some b →
    AllAssumptionsHold (bindings M init obs stack g i b.cfg entry) →
    ContractSatisfied M init (Flow.balance b.cfg entry entry obs)

/-- For a return-only action list, the constant incoming resource list
is an invariant at every block, independent of the control-flow shape. -/
theorem silent_verified {cfg : Cfg} (quiet : silent cfg = true) (entry : List String) :
    Flow.Verified cfg entry entry := by
  intro P M init obs deps
  have start : obs init = ⟨some cfg.entry, some entry⟩ := deps.1.1
  have impl : ContractSatisfied M init (Flow.effects cfg obs) := deps.2.1
  have step : ∀ s l t, Reachable M init s → M.step s l t →
      (Flow.balance cfg entry entry obs).guarantee s t := by
    intro s l t hr edge
    by_cases same : obs t = obs s
    · exact Or.inl same
    exact Or.inr ⟨deps.1.2 _ _ _ edge same, impl.stepGuar s l t hr edge same⟩
  refine ⟨start, step, ?_, fun _ _ _ => trivial⟩
  intro s hr
  have held : (obs s).held = some entry := by
    suffices ∀ t, Reachable M init t → Reachable M init t ∧ (obs t).held = some entry from
      (this s hr).2
    apply Reachable.invariant_induction
    · exact ⟨.refl _, by rw [start]⟩
    rintro t l u ⟨ht, before⟩ edge
    refine ⟨ht.step edge, ?_⟩
    rcases step t l u ht edge with same | ⟨⟨b, pc, _⟩, update⟩
    · exact (congrArg Flow.Point.held same).trans before
    rw [update b pc, before]
    exact (neutral quiet b entry).2
  change Flow.safe cfg entry (obs s)
  unfold Flow.safe
  cases (obs s).pc with
  | none => exact held
  | some k =>
    have good := neutral quiet k entry
    exact ⟨entry, held, good.1, ⟨entry, good.2⟩, fun _ => good.2⟩

/-- One certificate covers every root and every incoming resource list.
Only control and projection bindings survive the effect discharge. -/
theorem balanced (ok : check g n = true) : Balanced g n := by
  intro P M init obs stack i b entry bound found ledger
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b (List.mem_of_getElem? found)
  have quiet : silent b.cfg = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).2
  have impl := verified ok M init (observe obs stack) i (some entry) bound ledger.2
  exact silent_verified quiet entry M init obs
    ⟨ledger.1, effects M init obs stack quiet impl, trivial⟩

end Solver.EndToEnd.CallFrame
