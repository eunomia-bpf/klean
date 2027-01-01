import Solver.Certificate.FlowOwnership
import Solver.Resource.MoverBridge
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
  refine ⟨Flow.verified bound checked _ _ _ ledger,
    FlowOwnership.verified _ (FlowOwnership.snapshot_updates cfg) read bound checked ledger,
    ⟨by rw [acts]; exact gain, by simp [acts, balanceListK, lose], up, down⟩,
    view_valid_iff.mpr (by omega), stateInterp_update (frame := count s) rfl up,
    stateInterp_update up down, moves (.inl rfl) ?_, moves (.inr rfl) ?_, kept.trans down⟩
  · intro cell σ val
    simp [bump, val, up]
  · intro cell σ val
    simp [drop, val, down, up]

/-- The resource row of the checked pair: one acquire, one release, return. -/
def pairBlock : Resource.Block := ⟨[.acq 1, .rel 1], [], true, [0]⟩
def pairFn : Resource.Fn := ⟨⟨0, 1, [0]⟩, [pairBlock]⟩

/-- One invocation observed at all three block boundaries, including the
interior one where the counter is raised. -/
def invocation (s h u v : MachineState P) : MachineSemantics P where
  step x l y := l = .tau ∧ ((x = s ∧ y = h) ∨ (x = h ∧ y = u) ∨ (x = u ∧ y = v))

/-- Counter and resource stack, both read from the state. A raised word means
the release is still pending. A state without a location has returned. -/
def readout (entry : Nat) (pc : MachineState P → Option Nat) (count : MachineState P → Nat)
    (before : Nat) (x : MachineState P) : World :=
  ⟨count x, false, [match pc x with
    | none => []
    | some l =>
      if count x = before + 1 then [⟨0, 0, [.rel 1]⟩]
      else if l = entry then [⟨0, 0, pairBlock.acts⟩] else [⟨0, 0, []⟩]]⟩

/-- The acquiring function is adequate for every split of the entry word into
the invocation's share and a frame owned elsewhere. -/
theorem adequate {s h u v : MachineState P} {pc : MachineState P → Option Nat}
    {count : MachineState P → Nat} {entry dst : Nat} (ne : dst ≠ entry)
    (first : pc s = some entry) (inner : pc h = some dst) (branch : pc u = some dst)
    (ret : pc v = none) (up : count h = count s + 1) (down : count u = count s)
    (kept : count v = count u) {frame held : Nat} (split : count s = frame + held) :
    Adequate (invocation s h u v) s (readout entry pc count (count s)) frame
      ⟨0, pairFn, pairBlock, held⟩ := by
  refine Shared.adequate (t := .leaf 0 pairFn) (by decide)
    ⟨rfl, rfl, Nat.zero_le _⟩ rfl ?_
  have a : readout entry pc count (count s) s =
      ⟨count s, false, [[⟨0, 0, [.acq 1, .rel 1]⟩]]⟩ := by
    simp [readout, first, pairBlock]
  have b : readout entry pc count (count s) h =
      ⟨count s + 1, false, [[⟨0, 0, [.rel 1]⟩]]⟩ := by
    simp [readout, inner, up]
  have c : readout entry pc count (count s) u =
      ⟨count s, false, [[⟨0, 0, []⟩]]⟩ := by
    simp [readout, branch, down, ne]
  have d : readout entry pc count (count s) v = ⟨count s, false, [[]]⟩ := by
    simp [readout, ret, kept, down]
  refine ⟨?_, ?_, trivial⟩
  · rw [a]
    simp [start, Thread.start, initial, pairBlock, split]
  · rintro _ _ _ _ ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [a, b]
      exact .tail (.refl _) (.thread [] [] .acq)
    · rw [b, c]
      exact .tail (.refl _) (.thread [] [] (.rel (Nat.le_add_left 1 _)))
    · rw [c, d]
      exact .tail (.refl _)
        (.thread [] [] (.ret (F := pairFn) (B := pairBlock) rfl rfl rfl))

end Solver.Certificate.CounterTransfer
