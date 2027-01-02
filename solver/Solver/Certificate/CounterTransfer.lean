import Solver.Certificate.FlowOwnership
import Solver.Resource.MoverBridge
import Solver.Resource.Flag
import Solver.Iris.Adequacy

/-! Transfer a guarded acquire/release block and its return to a concrete
invocation. The counter at the interior cut backs the acquired fragment.
Commutation concerns distinct owned cells, not arbitrary memory accesses. -/

namespace Solver.Certificate.CounterTransfer
open Solver.Core Solver.Resource Solver.Resource.Shared Solver.EndToEnd
open Klean.Flow MoverLogic _root_.Iris _root_.Iris.ORA

/-- The actual observed transition is an action and can be moved across
a second thread's enabled counter operation, with the same final store. -/
def Moves (i : Tid) (before after : Nat) (op : (Tid → Var) → Action) : Prop :=
  ∀ (cell : Tid → Var), (∀ t u, cell t = cell u → t = u) →
  ∀ σ : Store, σ (cell i) = before →
    let mid := upd σ (cell i) after
    op cell i σ mid ∧
    ∀ (D : BodyEnv) (ts : List (Stmt × Phase)) (j : Tid) (other : Action) (last : Store),
      i ≠ j → ts[i]? = some (.act (op cell), .B) → ts[j]? = some (.act other, .B) →
      (other = bump cell ∨ other = drop cell) → other j mid last →
      let step := IStep (counterMovers cell) D
      let done : Stmt × Phase := (.skip, .B)
      let endState : IState := ⟨(ts.set i done).set j done, last⟩
      ∃ alt, step ⟨ts, σ⟩ ⟨ts.set i done, mid⟩ ∧ step ⟨ts.set i done, mid⟩ endState ∧
        step ⟨ts, σ⟩ ⟨ts.set j done, alt⟩ ∧ step ⟨ts.set j done, alt⟩ endState

theorem moves {i : Tid} {before after : Nat} {op : (Tid → Var) → Action}
    (kind : op = bump ∨ op = drop)
    (act : ∀ (cell : Tid → Var) (σ : Store), σ (cell i) = before →
      op cell i σ (upd σ (cell i) after)) : Moves i before after op := by
  intro cell inj σ initial mid
  have first := act cell σ initial
  refine ⟨first, ?_⟩
  intro D ts j other last ne hi hj second run
  have a : ∀ s, counterMovers cell (op cell) i s = .B := by
    rcases kind with rfl | rfl <;> simp [counterMovers]
  have b : ∀ s, counterMovers cell other j s = .B := by
    simp [counterMovers, second]
  have swap := right_commute_state (D := D) (counter_valid cell inj) ne hi hj
    (actionLike_action (E := .hole) (A := op cell))
    (actionLike_action (E := .hole) (A := other))
    (by rw [a]; decide) first (by rw [a]; decide) run (by rw [b]; decide)
  simp only [a, b] at swap
  exact swap

/-- Publish the two observed actions as one yielding thread. Drop may
block in general, so both instructions are typed at the right-mover bound. -/
def transaction (cell : Tid → Var) : Stmt :=
  .seq .yield (.seq (.act (bump cell)) (.act (drop cell)))

def Reducible (i : Tid) (before peak after : Nat) : Prop :=
  ∀ (cell : Tid → Var), (∀ t u, cell t = cell u → t = u) →
  ∀ σ : Store, σ (cell i) = before →
    let mid := upd σ (cell i) peak
    bump cell i σ mid ∧ drop cell i mid (upd mid (cell i) after) ∧
    ∃ R G P Q e, Judg (counterMovers cell) (fun _ => none) R G (transaction cell) P Q e ∧
      e ≠ Effect.E ∧ ∀ es : List Effect, Effect.seqFold es = e → Effect.accepts es

theorem reducible {i : Tid} {before peak after : Nat}
    (up : Moves i before peak bump) (down : Moves i peak after drop) :
    Reducible i before peak after := by
  intro cell inj σ initial mid
  refine ⟨(up cell inj σ initial).1, (down cell inj mid (by simp [mid, upd])).1, ?_⟩
  let threads := List.replicate (i + 1) (transaction cell)
  let any : Pred2 := fun _ _ _ => True
  have action (P : Pred2) (A : Action) (ok : A = bump cell ∨ A = drop cell) :
      Judg (counterMovers cell) (fun _ => none) any any (.act A) P (compPA P A) .R := by
    apply Judg.action
    · apply sSup_le
      rintro _ ⟨t, s, _, _, rfl⟩
      simp [counterMovers, ok]
      <;> decide
    · exact fun h => absurd h (by decide)
  have verified : StateValid (counterMovers cell) (fun _ => none) ⟨threads, σ⟩ := by
    refine ⟨any, any, by simp, counter_valid cell inj, fun _ _ => trivial, ?_,
      fun _ _ _ _ _ _ => trivial⟩
    intro t stmt hit
    have eq : stmt = transaction cell :=
      (List.mem_replicate.mp (List.mem_of_getElem? hit)).2
    subst stmt
    have start : Judg (counterMovers cell) (fun _ => none) any any .yield any
        (yieldP any any) .Y := .yield (fun _ _ _ h => h) rfl
    exact ⟨_, _, _, .seq start (.seq (action _ _ (.inl rfl)) (action _ _ (.inr rfl))),
      by decide, fun _ _ _ _ => trivial, ⟨.seqL .hole _, rfl⟩, trivial⟩
  exact thread_effect_reducible verified (i := i) (s := transaction cell) (by simp [threads])

variable {P : Platform}

/-- The two edges are the concrete block endpoints of one execution. -/
def cuts (s u v : MachineState P) : MachineSemantics P where
  step x l y := l = .tau ∧ ((x = s ∧ y = u) ∨ (x = u ∧ y = v))

def observe (pc : MachineState P → Option Nat) (count : MachineState P → Nat)
    (frame : Nat) (x : MachineState P) : Flow.Point :=
  ⟨pc x, if count x = frame then some [] else none⟩

def accepts (cfg : Cfg) (dst : Nat) (key : String) : Bool :=
  cfg.entry < cfg.n && (cfg.entry, dst) ∈ cfg.edges && isExit cfg dst &&
  actionsAt cfg cfg.entry == ["ban:" ++ key, "acq:" ++ key, "rel:" ++ key] &&
  actionsAt cfg dst == ["ret"] &&
  balanceListK [] ["ban:" ++ key, "acq:" ++ key] == some [key] &&
  balanceStepK [key] ("rel:" ++ key) == some [] &&
  blockEffect [] (actionsAt cfg cfg.entry) == some [] &&
  blockEffect [] (actionsAt cfg dst) == some []

/-- The same readout supplies the Flow holding and the authoritative
counter. No control or effects assumption is passed on to the caller. -/
structure Transfer (cfg : Cfg) (key : String) (i : Tid) (s h u v : MachineState P)
    (pc : MachineState P → Option Nat) (count : MachineState P → Nat) : Prop where
  balanced : ContractSatisfied (cuts s u v) s (Flow.balance cfg [] [] (observe pc count (count s)))
  ownership : ∀ (R : UPred (Option (Excl (DiscreteO (List String))))) x,
    Reachable (cuts s u v) s x → ∃ held, (observe pc count (count s) x).held = some held ∧
      (UPred.ownM (FlowOwnership.snapshot []) ∗ R ⊢
        |==> (UPred.ownM (FlowOwnership.snapshot held) ∗ R))
  interior : balanceListK [] ((actionsAt cfg cfg.entry).take 2) = some [key] ∧
    balanceListK [key] ((actionsAt cfg cfg.entry).drop 2) = some [] ∧
    count h = count s + 1 ∧ count u = count s
  valid : ✓ view (count h) 1
  acquire : ∀ R : UPred (Auth Nat), StateInterp count s 0 ∗ R ⊢ |==> (StateInterp count h 1 ∗ R)
  release : ∀ R : UPred (Auth Nat), StateInterp count h 1 ∗ R ⊢ |==> (StateInterp count u 0 ∗ R)
  inc : Moves i (count s) (count h) bump
  dec : Moves i (count h) (count u) drop
  reduction : Reducible i (count s) (count h) (count u)
  flags : ∀ bits, count s % 2 ^ bits + 1 < 2 ^ bits → count h / 2 ^ bits = count s / 2 ^ bits
  restored : count v = count s

theorem transfer {cfg : Cfg} {inv : Inv} {dst : Nat} {key : String} {i : Tid}
    {s h u v : MachineState P} {pc : MachineState P → Option Nat} {count : MachineState P → Nat}
    (checked : checkInvE cfg inv [] [] = true) (ok : accepts cfg dst key = true)
    (entry : pc s = some cfg.entry) (branch : pc u = some dst) (ret : pc v = none)
    (up : count h = count s + 1) (down : count u = count s) (kept : count v = count u) :
    Transfer cfg key i s h u v pc count := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨bound, edge⟩, exit⟩, acts⟩, _⟩, gain⟩, lose⟩, start⟩, finish⟩ := ok
  let read := observe pc count (count s)
  have first : read s = ⟨some cfg.entry, some []⟩ := by simp [read, observe, entry]
  have next : read u = ⟨some dst, some []⟩ := by simp [read, observe, branch, down]
  have last : read v = ⟨none, some []⟩ := by simp [read, observe, ret, kept, down]
  have ledger : AllAssumptionsHold (Flow.residual (cuts s u v) s read cfg []) := by
    refine ⟨⟨first, ?_⟩, ⟨trivial, ?_, fun _ _ => trivial, fun _ _ _ => trivial⟩, trivial⟩
    · rintro _ _ _ ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ _
      · rw [first, next]; exact ⟨_, rfl, edge⟩
      · rw [next, last]; exact ⟨_, rfl, exit⟩
    · rintro _ _ _ _ ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ _
      · simp [Flow.update, first, next, start]
      · simp [Flow.update, next, last, finish]
  have inc : Moves i (count s) (count h) bump := by
    apply moves (.inl rfl)
    intro cell σ val
    simp [bump, val, up]
  have dec : Moves i (count h) (count u) drop := by
    apply moves (.inr rfl)
    intro cell σ val
    simp [drop, val, down, up]
  refine ⟨Flow.verified bound checked _ _ _ ledger,
    FlowOwnership.verified _ (FlowOwnership.snapshot_updates cfg) read bound checked ledger,
    ⟨by rw [acts]; exact gain, by simp [acts, balanceListK, lose], up, down⟩,
    view_valid_iff.mpr (by omega), stateInterp_update (frame := count s) rfl up,
    stateInterp_update up down, inc, dec, reducible inc dec, fun _ => acquire_high up, kept.trans down⟩

/-- Contract silent SSA blocks on either side of the release branch. Keep
the original walk and its invariant in addition to the two observed cuts. -/
structure Route where
  before : List Nat
  after : List Nat

def Route.blocks (r : Route) := r.before ++ r.after

def Route.project (r : Route) (cfg : Cfg) : Cfg :=
  ⟨2, 0, [(0, 1)], (r.before.flatMap (actionsAt cfg)).map (0, ·) ++
    (r.after.flatMap (actionsAt cfg)).map (1, ·)⟩

def connects (cfg : Cfg) : List Nat → Bool
  | a :: b :: rest => decide ((a, b) ∈ cfg.edges) && connects cfg (b :: rest)
  | _ => true

theorem connects_walk {cfg : Cfg} {b : Nat} {bs : List Nat}
    (ok : connects cfg (b :: bs) = true) : WalkFrom cfg b (b :: bs) := by
  induction bs generalizing b with
  | nil => exact .here _
  | cons d rest ih =>
    simp only [connects, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact .step ok.1 (ih ok.2)

def Route.check (r : Route) (cfg : Cfg) (key : String) : Bool :=
  cfg.entry < cfg.n && r.blocks.head? == some cfg.entry && connects cfg r.blocks &&
  isExit cfg r.blocks.getLast! && accepts (r.project cfg) 1 key &&
  checkInvE (r.project cfg) #[some [], some []] [] []

structure Routed (r : Route) (cfg : Cfg) (key : String) (i : Tid)
    (s h u v : MachineState P) (pc : MachineState P → Option Nat)
    (count : MachineState P → Nat) : Prop where
  walk : WalkFrom cfg cfg.entry r.blocks
  safe : foldExcludes cfg r.blocks [] = true
  exit : foldEffects cfg r.blocks [] = some []
  concrete : Transfer (r.project cfg) key i s h u v pc count

/-- Preserve the original walk and expose the checked two-block projection
for the concrete machine transfer. -/
theorem Route.sound {r : Route} {cfg : Cfg} {inv : Inv} {key : String}
    (checked : checkInvE cfg inv [] [] = true) (ok : r.check cfg key = true) :
    WalkFrom cfg cfg.entry r.blocks ∧ foldExcludes cfg r.blocks [] = true ∧
    foldEffects cfg r.blocks [] = some [] ∧
    checkInvE (r.project cfg) #[some [], some []] [] [] = true ∧
    accepts (r.project cfg) 1 key = true := by
  simp only [Route.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨bound, start⟩, edges⟩, last⟩, acts⟩, cert⟩ := ok
  have walk : WalkFrom cfg cfg.entry r.blocks := by
    cases eq : r.blocks with
    | nil => simp [eq] at start
    | cons b bs =>
      rw [eq] at start edges
      cases Option.some.inj start
      exact connects_walk edges
  obtain ⟨_, safe, finish⟩ := checkInvE_sound cfg inv [] [] checked _ _ _ walk bound
    (checkInvE_entry _ _ _ _ checked)
  obtain ⟨_, done, rfl⟩ := finish last
  exact ⟨walk, safe, done, cert, acts⟩

theorem routed {r : Route} {cfg : Cfg} {inv : Inv} {key : String} {i : Tid}
    {s h u v : MachineState P} {pc : MachineState P → Option Nat} {count : MachineState P → Nat}
    (checked : checkInvE cfg inv [] [] = true) (ok : r.check cfg key = true)
    (entry : pc s = some 0) (branch : pc u = some 1) (ret : pc v = none)
    (up : count h = count s + 1) (down : count u = count s) (kept : count v = count u) :
    Routed r cfg key i s h u v pc count := by
  obtain ⟨walk, safe, done, cert, acts⟩ := Route.sound checked ok
  exact ⟨walk, safe, done, transfer cert acts entry branch ret up down kept⟩

end Solver.Certificate.CounterTransfer
