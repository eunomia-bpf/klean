import Solver.Lifecycle

/-!
Generic parameterized lifecycle protocol verifier.

A `Protocol` describes resource stages, a reference count discipline (work adds a
reference), and RCU-like free: an entry is freeable only at the terminal stage
with zero readers.
-/
namespace Klean.Lifecycle

/-- Ordered lifecycle stages of a resource. -/
inductive Stage where
  | fresh | live | detached | freed
  deriving DecidableEq, Repr

/-- A protocol description: allowed stage transitions and the reader invariant
(`readerOk`). -/
structure Protocol where
  /-- allowed successor stages -/
  next : Stage → Stage → Prop
  /-- terminal stage -/
  dead : Stage → Prop
  /-- reader conservation -/
  readerOk : Stage → Nat → Prop

/-- A protocol state on `N` entries. -/
structure PState (P : Protocol) (N : Nat) where
  stage : Fin N → Stage
  readers : Fin N → Nat

/-- A protocol keeps the invariant when dead entries have no readers and every
entry satisfies `P.readerOk`. -/
def PInv (P : Protocol) {N : Nat} (s : PState P N) : Prop :=
  (∀ i, P.dead (s.stage i) → s.readers i = 0) ∧
  (∀ i, P.readerOk (s.stage i) (s.readers i))

/-- A generic protocol step: take/release a reader, or move an entry's stage. -/
inductive PStep (P : Protocol) {N : Nat} : PState P N → PState P N → Prop where
  | reader (s : PState P N) (i : Fin N) :
      PStep P s { s with readers := fun j => if j = i then s.readers j + 1 else s.readers j }
  | release (s : PState P N) (i : Fin N) (h : s.readers i > 0) :
      PStep P s { s with readers := fun j => if j = i then s.readers j - 1 else s.readers j }
  | advance (s : PState P N) (i : Fin N) (st' : Stage) (hnext : P.next (s.stage i) st') :
      PStep P s { s with stage := fun j => if j = i then st' else s.stage j }

/-- A reader step on entry `i` leaves other entries' readers unchanged. -/
theorem readerStep_other {P : Protocol} {N : Nat} (s : PState P N) (i : Fin N)
    {j : Fin N} (hij : j ≠ i) :
    (fun k => if k = i then s.readers k + 1 else s.readers k) j = s.readers j := by
  simp [hij]

/-- A release step on entry `i` leaves other entries' readers unchanged. -/
theorem releaseStep_other {P : Protocol} {N : Nat} (s : PState P N) (i : Fin N)
    {j : Fin N} (hij : j ≠ i) :
    (fun k => if k = i then s.readers k - 1 else s.readers k) j = s.readers j := by
  simp [hij]

/-- Advancing entry `i` to `st'` leaves other entries' stages unchanged. -/
theorem advanceStep_other {P : Protocol} {N : Nat} (s : PState P N) (i : Fin N)
    (st' : Stage) {j : Fin N} (hij : j ≠ i) :
    (fun k => if k = i then st' else s.stage k) j = s.stage j := by
  simp [hij]

/-- A reader step preserves the dead-entries-have-no-readers half of `PInv` when
readers are only taken on non-dead entries. -/
theorem readerStep_preserves {P : Protocol} {N : Nat} {s : PState P N}
    (hdead : ∀ i, P.dead (s.stage i) → s.readers i = 0)
    (i : Fin N) (hlive : ¬ P.dead (s.stage i)) :
    ∀ j, P.dead (s.stage j) →
      (if j = i then s.readers j + 1 else s.readers j) = 0 := by
  intro j hj
  by_cases hji : j = i
  · subst hji
    exact absurd hj hlive
  · simp [hji, hdead j hj]

/-- A stage advance preserves the dead-entries-have-no-readers invariant if the
new stage is dead only when the entry has no readers. -/
theorem advanceStep_preserves {P : Protocol} {N : Nat} {s : PState P N}
    (hdead : ∀ j, P.dead (s.stage j) → s.readers j = 0)
    (i : Fin N) (st' : Stage) (hnew : P.dead st' → s.readers i = 0) :
    ∀ j, P.dead (if j = i then st' else s.stage j) →
      s.readers j = 0 := by
  intro j hj
  by_cases hji : j = i
  · subst hji
    simpa using hnew (by simpa using hj)
  · simp [hji] at hj
    exact hdead j hj

/-- The raw `Read`/`Release` interface is total: a release is enabled only
with a positive reader count, and taking a reader never decreases it. -/
theorem release_only_positive {P : Protocol} {N : Nat} {s s' : PState P N}
    (h : PStep P s s') (i : Fin N) (hdec : s'.readers i < s.readers i) :
    s.readers i > 0 := by
  cases h with
  | reader i' =>
      by_cases hii : i = i'
      · subst hii; omega
      · simp [hii] at hdec
  | release i' hpos =>
      by_cases hii : i = i'
      · subst hii; exact hpos
      · simp [hii] at hdec
  | advance i' _ _ =>
      by_cases hii : i = i'
      · subst hii; simp at hdec
      · simp [hii] at hdec

/-- Entries are independent: steps on distinct entries commute in the reader
counter (the protocol analogue of `Lifecycle.lookup_commute`). -/
theorem reader_commute {N : Nat} (s : PState P N) {i j : Fin N} (hij : i ≠ j) :
    (fun k => if k = j then (if k = i then s.readers k + 1 else s.readers k) + 1
      else (if k = i then s.readers k + 1 else s.readers k)) =
    (fun k => if k = i then (if k = j then s.readers k + 1 else s.readers k) + 1
      else (if k = j then s.readers k + 1 else s.readers k)) := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij, hij.symm]
  · by_cases hkj : k = j
    · subst hkj; simp [hij, hki]
    · simp [hki, hkj]

/-- A concrete reader protocol from `bpf_wq`: the pending reference is a
reader, the owner contributes one reference, freeable only with no readers. -/
def wqProtocol : Protocol :=
  { next := fun a b => (a = .fresh ∧ b = .live) ∨ (a = .live ∧ b = .detached),
    dead := fun s => s = .freed,
    readerOk := fun _ _ => True }

end Klean.Lifecycle
