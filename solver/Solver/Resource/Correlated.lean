/-!
# Checked branch correlation

A conditional branch on an SSA value proves the value's truth on each edge.
A later branch on the same value, or on a value defined as `xor i1 %x, true`
(the negation), uses that fact, with the polarity reversed for the negation.
The fact is dropped when the value is redefined, and is never carried through
a `freeze`: a frozen value only observes the original, and no fact about the
original is inferred from it.

`Fact` is the relation a checked counter path split records on an edge,
normalized to the base value: a branch on `xor i1 %x, true` records a fact
about `%x` with the assumed truth reversed. `neg` reverses the assumed
truth; `compatible` says two facts about one base value agree. A `Split` is
a pair of edges whose facts are compatible, so both can be taken on one
path; a fact and its negation never are.
-/

namespace Solver.Resource.Correlated

/-- One fact about one base SSA value: the value, and the truth assumed on
the edge that proved it. -/
structure Fact where
  value : Nat
  assumed : Bool
  deriving Repr, DecidableEq

/-- The negation of a fact: same base value, opposite assumed truth. -/
def neg (f : Fact) : Fact := ⟨f.value, !f.assumed⟩

/-- Two facts about the same base value agree; facts about different base
values are independent. -/
def compatible (a b : Fact) : Bool :=
  a.value != b.value || a.assumed == b.assumed

theorem compatible_iff {a b : Fact} :
    compatible a b = true ↔ a.value ≠ b.value ∨ a.assumed = b.assumed := by
  simp [compatible, beq_iff_eq, Bool.or_eq_true]

theorem neg_neg (f : Fact) : neg (neg f) = f := by
  obtain ⟨v, b⟩ := f
  cases b <;> rfl

theorem compatible_refl (f : Fact) : compatible f f = true := by
  rw [compatible_iff]
  exact Or.inr rfl

theorem compatible_symm {a b : Fact} (h : compatible a b = true) :
    compatible b a = true := by
  rw [compatible_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem neg_compatible {a b : Fact} (h : compatible a b = true) :
    compatible (neg a) (neg b) = true := by
  rw [compatible_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · obtain ⟨av, ab⟩ := a
    obtain ⟨bv, bb⟩ := b
    simp only [neg] at h ⊢
    exact Or.inr (by cases ab <;> cases bb <;> simp_all)

/-- A fact and its negation never agree. -/
theorem compatible_neg_self (f : Fact) : compatible f (neg f) = false := by
  obtain ⟨v, b⟩ := f
  unfold compatible neg
  cases b <;> simp

/-- A split of two edges: each edge's fact is known, and the two facts are
compatible, so a path may take both. -/
structure Split where
  left : Fact
  right : Fact
  compatible : compatible left right = true

/-- Negating both facts of a split keeps it a split. -/
def Split.negBoth (s : Split) : Split :=
  ⟨neg s.left, neg s.right, neg_compatible s.compatible⟩

/-- A fact about a value redefined is dropped: the new definition has no
fact about it. `drop` removes every fact on `v` from a list. -/
def drop (v : Nat) : List Fact → List Fact
  | [] => []
  | f :: rest => if f.value == v then drop v rest else f :: drop v rest

theorem drop_idem (v : Nat) (fs : List Fact) : drop v (drop v fs) = drop v fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hstep : drop v (f :: fs) = if (f.value == v) = true then drop v fs else f :: drop v fs := rfl
    rw [hstep]
    by_cases hv : f.value == v
    · rw [ite_eq_left hv, ih]
    · rw [ite_eq_right hv]
      have hstep2 : drop v (f :: drop v fs) = f :: drop v (drop v fs) := by
        rw [show drop v (f :: drop v fs) =
          (if (f.value == v) = true then drop v (drop v fs) else f :: drop v (drop v fs)) from rfl,
          ite_eq_right hv]
      rw [hstep2, ih]

theorem drop_none (v : Nat) (fs : List Fact) :
    ∀ f ∈ drop v fs, f.value ≠ v := by
  induction fs with
  | nil => simp [drop]
  | cons f fs ih =>
    by_cases hv : f.value == v
    · have hdrop : drop v (f :: fs) = drop v fs := by
        rw [show drop v (f :: fs) =
          (if (f.value == v) = true then drop v fs else f :: drop v fs) from rfl,
          ite_eq_left hv]
      rw [hdrop]
      exact ih
    · have hdrop : drop v (f :: fs) = f :: drop v fs := by
        rw [show drop v (f :: fs) =
          (if (f.value == v) = true then drop v fs else f :: drop v fs) from rfl,
          ite_eq_right hv]
      rw [hdrop]
      intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · have hne : g.value ≠ v := by
          intro h
          exact hv (by simp [h])
        exact hne
      · exact ih g hg

end Solver.Resource.Correlated
