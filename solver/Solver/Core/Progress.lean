import Solver.Core.Step

/-! Liveness over the authoritative step relation. A run is infinite and may
stutter, so terminating executions are included. Fairness is an explicit
property of a run, stated per action; no scheduler is assumed to be fair.

The proof rule is the ranked rule for weak fairness: while the goal is pending,
a well-founded rank never increases, and at each rank one enabled action either
reaches the goal or lowers the rank. -/
namespace Solver.Core

variable {P : Platform} {M : MachineSemantics P}

/-- A set of transitions, such as the steps of one agent. -/
abbrev StepSet (P : Platform) := MachineState P → Label → MachineState P → Prop

structure Run (M : MachineSemantics P) where
  state : Nat → MachineState P
  label : Nat → Label
  next : ∀ n, M.step (state n) (label n) (state (n + 1)) ∨
    (label n = .tau ∧ state (n + 1) = state n)

/-- Position `n` of the run is a machine step belonging to `A`. -/
def Run.Takes (r : Run M) (A : StepSet P) (n : Nat) : Prop :=
  M.step (r.state n) (r.label n) (r.state (n + 1)) ∧
    A (r.state n) (r.label n) (r.state (n + 1))

def Enabled (M : MachineSemantics P) (A : StepSet P) (s : MachineState P) : Prop :=
  ∃ l t, M.step s l t ∧ A s l t

/-- An action which stays enabled from some position on is eventually taken. -/
def Run.WeaklyFair (r : Run M) (A : StepSet P) : Prop :=
  ∀ n, (∀ m, n ≤ m → Enabled M A (r.state m)) → ∃ m, n ≤ m ∧ r.Takes A m

theorem Run.reachable (r : Run M) : ∀ n, Reachable M (r.state 0) (r.state n)
  | 0 => .refl _
  | n + 1 => by
    rcases r.next n with step | ⟨_, same⟩
    · exact (r.reachable n).step step
    · exact same ▸ r.reachable n

/-- Ranked leads-to rule. `pending k s` says that the goal is still owed in `s`
with rank `k`, and `helpful k` names the fair action responsible at that rank.
The premises are local to single steps of reachable states. -/
theorem Run.eventually_takes {α ι : Type} {lt : α → α → Prop} (wf : WellFounded lt)
    (r : Run M) (A : ι → StepSet P) (helpful : α → ι)
    (fair : ∀ i, r.WeaklyFair (A i))
    (pending : α → MachineState P → Prop) (goal : StepSet P)
    (enabled : ∀ k s, Reachable M (r.state 0) s → pending k s →
      Enabled M (A (helpful k)) s)
    (advance : ∀ k s l t, Reachable M (r.state 0) s → pending k s → M.step s l t →
      goal s l t ∨ (∃ k', lt k' k ∧ pending k' t) ∨
        (pending k t ∧ ¬ A (helpful k) s l t))
    {n : Nat} {k : α} (start : pending k (r.state n)) :
    ∃ m, n ≤ m ∧ r.Takes goal m := by
  induction k using wf.induction generalizing n with
  | _ k lower =>
    apply Classical.byContradiction
    intro never
    -- What one position does while the goal is never taken.
    have stays : ∀ m, n ≤ m → pending k (r.state m) →
        pending k (r.state (m + 1)) ∧ ¬ r.Takes (A (helpful k)) m := by
      intro m after held
      rcases r.next m with step | ⟨quiet, same⟩
      · rcases advance k _ _ _ (r.reachable m) held step with
          done | ⟨k', smaller, next⟩ | ⟨next, idle⟩
        · exact (never ⟨m, after, step, done⟩).elim
        · obtain ⟨j, later, taken⟩ := lower k' smaller next
          exact (never ⟨j, by omega, taken⟩).elim
        · exact ⟨next, fun taken => idle taken.2⟩
      · refine ⟨same ▸ held, fun taken => ?_⟩
        rcases advance k _ _ _ (r.reachable m) held taken.1 with
          done | ⟨k', smaller, next⟩ | ⟨_, idle⟩
        · exact never ⟨m, after, taken.1, done⟩
        · obtain ⟨j, later, reached⟩ := lower k' smaller next
          exact never ⟨j, by omega, reached⟩
        · exact idle taken.2
    have forever : ∀ d, pending k (r.state (n + d)) := by
      intro d
      induction d with
      | zero => exact start
      | succ d ih => exact (stays (n + d) (by omega) ih).1
    have held : ∀ m, n ≤ m → pending k (r.state m) := fun m after => by
      have := forever (m - n)
      rwa [Nat.add_sub_cancel' after] at this
    obtain ⟨m, after, taken⟩ := fair (helpful k) n
      (fun m after => enabled k _ (r.reachable m) (held m after))
    exact (stays m after (held m after)).2 taken

/-- Every `p` position is followed by a `q` position, possibly itself. -/
def Run.LeadsTo (r : Run M) (p q : MachineState P → Prop) : Prop :=
  ∀ n, p (r.state n) → ∃ m, n ≤ m ∧ q (r.state m)

theorem Run.LeadsTo.trans {r : Run M} {p q s : MachineState P → Prop}
    (first : r.LeadsTo p q) (second : r.LeadsTo q s) : r.LeadsTo p s := by
  intro n held
  obtain ⟨m, later, middle⟩ := first n held
  obtain ⟨j, after, done⟩ := second m middle
  exact ⟨j, Nat.le_trans later after, done⟩

theorem Run.LeadsTo.cases {r : Run M} {p₁ p₂ q : MachineState P → Prop}
    (left : r.LeadsTo p₁ q) (right : r.LeadsTo p₂ q) :
    r.LeadsTo (fun s => p₁ s ∨ p₂ s) q :=
  fun n held => held.elim (left n) (right n)

/-- The state form of the ranked rule. -/
theorem Run.leadsTo_ranked {α ι : Type} {lt : α → α → Prop} (wf : WellFounded lt)
    (r : Run M) (A : ι → StepSet P) (helpful : α → ι)
    (fair : ∀ i, r.WeaklyFair (A i))
    (pending : α → MachineState P → Prop) (q : MachineState P → Prop)
    (enabled : ∀ k s, Reachable M (r.state 0) s → pending k s →
      Enabled M (A (helpful k)) s)
    (advance : ∀ k s l t, Reachable M (r.state 0) s → pending k s → M.step s l t →
      q t ∨ (∃ k', lt k' k ∧ pending k' t) ∨
        (pending k t ∧ ¬ A (helpful k) s l t)) :
    r.LeadsTo (fun s => ∃ k, pending k s) q := by
  intro n ⟨k, start⟩
  obtain ⟨m, after, _, done⟩ := r.eventually_takes wf A helpful fair pending
    (fun _ _ t => q t) enabled advance start
  exact ⟨m + 1, by omega, done⟩

end Solver.Core
