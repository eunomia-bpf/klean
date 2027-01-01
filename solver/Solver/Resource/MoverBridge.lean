import Solver.ThirdParty.MoverLogic

/-! Operations on a thread-owned counter form a valid mover specification in
which each is a both-mover. Every other action is an error, so the
specification makes no claim about shared effects. -/

namespace Solver.Resource
open MoverLogic

variable (cell : Tid → Var)

def bump : Action := fun t σ σ' => σ' = upd σ (cell t) (σ (cell t) + 1)

def drop : Action := fun t σ σ' => 0 < σ (cell t) ∧ σ' = upd σ (cell t) (σ (cell t) - 1)

open Classical in
noncomputable def counterMovers : MoverSpec :=
  fun A _ _ => if A = bump cell ∨ A = drop cell then .B else .E

private theorem owned {A : Action} {t σ} {e : Effect} (h : counterMovers cell A t σ ⊑ e)
    (ne : e ≠ .E) : A = bump cell ∨ A = drop cell := by
  unfold counterMovers at h
  split at h
  · assumption
  · cases e <;> first | exact absurd rfl ne | exact absurd h (by decide)

/-- A counter step reads and writes only the acting thread's cell. -/
private theorem framed {A : Action} (op : A = bump cell ∨ A = drop cell) {t u σ σ'}
    (ne : cell t ≠ cell u) (h : A t σ σ') : σ' (cell u) = σ (cell u) := by
  rcases op with rfl | rfl
  · rw [h]; simp [upd, Ne.symm ne]
  · rw [h.2]; simp [upd, Ne.symm ne]

private theorem commute {A C : Action} (a : A = bump cell ∨ A = drop cell)
    (c : C = bump cell ∨ C = drop cell) {t u σ σ' σ''} (ne : cell t ≠ cell u)
    (first : A t σ σ') (second : C u σ' σ'') : ∃ m, C u σ m ∧ A t m σ'' := by
  have swap : ∀ (x y : Int), upd (upd σ (cell t) x) (cell u) y =
      upd (upd σ (cell u) y) (cell t) x := by
    intro x y
    funext v
    simp only [upd]
    by_cases hu : v = cell u
    · subst hu; simp [Ne.symm ne]
    · simp [hu]
  rcases a with rfl | rfl <;> rcases c with rfl | rfl <;>
    simp only [bump, drop] at first second ⊢
  · subst first; subst second
    refine ⟨_, rfl, ?_⟩
    simp [upd, ne, Ne.symm ne, swap] <;> exact swap _ _
  · obtain ⟨pos, rfl⟩ := second; subst first
    refine ⟨_, ⟨by simpa [upd, Ne.symm ne] using pos, rfl⟩, ?_⟩
    simp [upd, ne, Ne.symm ne] <;> exact swap _ _
  · obtain ⟨pos, rfl⟩ := first; subst second
    refine ⟨_, rfl, by simpa [upd, ne] using pos, ?_⟩
    simp [upd, ne, Ne.symm ne] <;> exact swap _ _
  · obtain ⟨pos, rfl⟩ := first; obtain ⟨pos', rfl⟩ := second
    refine ⟨_, ⟨by simpa [upd, Ne.symm ne] using pos', rfl⟩, by simpa [upd, ne] using pos, ?_⟩
    simp [upd, ne, Ne.symm ne] <;> exact swap _ _

/-- Distinct threads own distinct cells, so every counter step commutes. -/
theorem counter_valid (inj : ∀ t u, cell t = cell u → t = u) : Valid (counterMovers cell) := by
  have apart : ∀ t u : Tid, t ≠ u → cell t ≠ cell u := fun t u ne h => ne (inj t u h)
  constructor
  · intro t u A C σ σ' σ'' ne ma first mc second
    exact commute cell (owned cell ma (by decide)) (owned cell mc (by decide)) (apart t u ne)
      first second
  · intro t u A C σ σ' σ'' ne ma first mc second
    exact commute cell (owned cell ma (by decide)) (owned cell mc (by decide)) (apart t u ne)
      first second
  · intro t u A C σ σ' e _ _ _ h
    exact h
  · intro t u A C σ σ' σ'' ne ma first mc second
    have a := owned cell ma (e := .N) (by decide)
    have c := owned cell mc (e := .L) (by decide)
    have kept := framed cell a (apart t u ne) first
    have after : ∃ m, C u σ' m := by
      rcases c with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, by rw [kept]; exact second.1, rfl⟩
    obtain ⟨m, run⟩ := after
    have kept' := framed cell c (Ne.symm (apart t u ne)) second
    refine ⟨m, run, ?_⟩
    have other : ∃ w, A t σ'' w := by
      rcases a with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, by rw [kept']; exact first.1, rfl⟩
    obtain ⟨w, late⟩ := other
    obtain ⟨z, early, last⟩ := commute cell c a (Ne.symm (apart t u ne)) second late
    have same : z = σ' := by
      rcases a with rfl | rfl
      · exact early.trans first.symm
      · exact early.2.trans first.2.symm
    have det : w = m := by
      rw [same] at last
      rcases c with rfl | rfl
      · exact last.trans run.symm
      · exact last.2.trans run.2.symm
    exact det ▸ late

end Solver.Resource
