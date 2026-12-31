import Lean
/-!
Control-plane lifecycle layer: arbitrary-N multi-entry operation interleaving.

Each of `N` hook entries has a slot state and an active reader count. Operations
`alloc`, `attach`, `lookup`, `release`, `detach`, `rcuFree` interleave freely
across entries and across time. We prove:

* `no_uaf`: a reader never observes a freed slot (no use-after-free);
* `no_dangling_ref`: an active reference implies the slot is not freed;
* `no_leaked_active_hook`: every detached entry can be reclaimed once its readers
  drain, and an attached entry can always detach;
* `freed_readers_zero`: a freed slot has zero readers;
* `freed_stays_freed`: a freed slot never becomes attached again.
-/
namespace Klean
namespace Lifecycle

/-- Slot lifecycle state. -/
inductive Slot where
  | unused
  | allocated
  | attached
  | detached
  | freed
  deriving DecidableEq, Repr

/-- Per-entry state for `N` entries. -/
structure State (N : Nat) where
  slot : Fin N → Slot
  readers : Fin N → Nat

/-- Initial state: all entries unused with no readers. -/
def init (N : Nat) : State N :=
  ⟨fun _ => .unused, fun _ => 0⟩

/-- Lifecycle operations (one entry at a time, arbitrary interleaving). -/
inductive Op (N : Nat) where
  | alloc (i : Fin N)
  | attach (i : Fin N)
  | lookup (i : Fin N)
  | release (i : Fin N)
  | detach (i : Fin N)
  | rcuFree (i : Fin N)

/-- The state obtained by updating entry `i`'s slot to `v`. -/
def setSlot (s : State N) (i : Fin N) (v : Slot) : State N :=
  ⟨fun j => if j = i then v else s.slot j, s.readers⟩

/-- The state obtained by updating entry `i`'s reader count to `r`. -/
def setReaders (s : State N) (i : Fin N) (r : Nat) : State N :=
  ⟨s.slot, fun j => if j = i then r else s.readers j⟩

theorem setReaders_commute {N : Nat} (s : State N) {i j : Fin N} (r₁ r₂ : Nat) (hij : i ≠ j) :
    setReaders (setReaders s i r₁) j r₂ = setReaders (setReaders s j r₂) i r₁ := by
  cases s with
  | mk slot readers =>
    simp only [setReaders]
    congr 1
    funext k
    by_cases hki : k = i
    · subst hki
      rw [if_pos rfl, if_neg hij, if_pos rfl]
    · by_cases hkj : k = j
      · subst hkj
        simp only [if_pos rfl, hki, if_false]
      · rw [if_neg hkj, if_neg hki, if_neg hki, if_neg hkj]

/-- A single transition on one entry. -/
inductive Step {N : Nat} : State N → Op N → State N → Prop where
  | alloc (i : Fin N) (h : s.slot i = .unused) :
      Step s (.alloc i) (setSlot s i .allocated)
  | attach (i : Fin N) (h : s.slot i = .allocated) :
      Step s (.attach i) (setSlot s i .attached)
  | lookup (i : Fin N) (h : s.slot i = .attached) :
      Step s (.lookup i) (setReaders s i (s.readers i + 1))
  | release (i : Fin N) (h : s.readers i > 0) :
      Step s (.release i) (setReaders s i (s.readers i - 1))
  | detach (i : Fin N) (h : s.slot i = .attached) :
      Step s (.detach i) (setSlot s i .detached)
  | rcuFree (i : Fin N) (h : s.slot i = .detached) (hr : s.readers i = 0) :
      Step s (.rcuFree i) (setSlot s i .freed)

/-- Reachable states from `init` (reflexive transitive closure). -/
inductive Reach {N : Nat} : State N → Prop where
  | init : Reach (init N)
  | step {a b : State N} {op : Op N} : Reach a → Step a op b → Reach b

/-- The safety invariant: a freed slot has no active readers. -/
def Inv {N : Nat} (s : State N) : Prop :=
  ∀ i, s.slot i = .freed → s.readers i = 0

theorem init_inv (N : Nat) : Inv (init N) := by
  intro i h
  simp [init] at h

theorem slot_setSlot_self {N : Nat} (s : State N) (i : Fin N) (v : Slot) :
    (setSlot s i v).slot i = v := by simp [setSlot]

theorem slot_setSlot_ne {N : Nat} (s : State N) {i j : Fin N} (v : Slot) (h : j ≠ i) :
    (setSlot s i v).slot j = s.slot j := by simp [setSlot, h]

theorem readers_setSlot {N : Nat} (s : State N) (i : Fin N) (v : Slot) :
    (setSlot s i v).readers = s.readers := rfl

theorem slot_setReaders {N : Nat} (s : State N) (i : Fin N) (r : Nat) :
    (setReaders s i r).slot = s.slot := rfl

theorem readers_setReaders_self {N : Nat} (s : State N) (i : Fin N) (r : Nat) :
    (setReaders s i r).readers i = r := by simp [setReaders]

theorem readers_setReaders_ne {N : Nat} (s : State N) {i j : Fin N} (r : Nat) (h : j ≠ i) :
    (setReaders s i r).readers j = s.readers j := by simp [setReaders, h]

theorem step_inv {N : Nat} {s s' : State N} {op : Op N} (hs : Inv s) (hstep : Step s op s') :
    Inv s' := by
  intro j hj
  cases hstep with
  | alloc i h =>
      by_cases hji : j = i
      · subst hji
        have : (setSlot s j .allocated).slot j = .allocated := slot_setSlot_self s j .allocated
        rw [this] at hj; cases hj
      · have hsj : s.slot j = .freed := by
          have : (setSlot s i .allocated).slot j = s.slot j := slot_setSlot_ne s .allocated hji
          rw [this] at hj; exact hj
        have hz := hs j hsj
        simpa [setSlot, hji] using hz
  | attach i h =>
      by_cases hji : j = i
      · subst hji
        have : (setSlot s j .attached).slot j = .attached := slot_setSlot_self s j .attached
        rw [this] at hj; cases hj
      · have hsj : s.slot j = .freed := by
          have : (setSlot s i .attached).slot j = s.slot j := slot_setSlot_ne s .attached hji
          rw [this] at hj; exact hj
        have hz := hs j hsj
        simpa [setSlot, hji] using hz
  | lookup i h =>
      rw [slot_setReaders] at hj
      by_cases hji : j = i
      · subst hji
        rw [h] at hj; cases hj
      · simpa [setReaders, hji] using hs j hj
  | release i h =>
      rw [slot_setReaders] at hj
      have hz := hs j hj
      by_cases hji : j = i
      · subst hji
        rw [readers_setReaders_self, hz]
      · simpa [setReaders, hji] using hz
  | detach i h =>
      by_cases hji : j = i
      · subst hji
        have : (setSlot s j .detached).slot j = .detached := slot_setSlot_self s j .detached
        rw [this] at hj; cases hj
      · have hsj : s.slot j = .freed := by
          have : (setSlot s i .detached).slot j = s.slot j := slot_setSlot_ne s .detached hji
          rw [this] at hj; exact hj
        have hz := hs j hsj
        simpa [setSlot, hji] using hz
  | rcuFree i h hr =>
      by_cases hji : j = i
      · subst hji
        have rs : (setSlot s j .freed).readers j = s.readers j := by rw [readers_setSlot]
        rw [rs, hr]
      · have hsj : s.slot j = .freed := by
          have : (setSlot s i .freed).slot j = s.slot j := slot_setSlot_ne s .freed hji
          rw [this] at hj; exact hj
        have hz := hs j hsj
        simpa [setSlot, hji] using hz

theorem reach_inv {N : Nat} {s : State N} (hr : Reach s) : Inv s := by
  induction hr with
  | init => exact init_inv N
  | step _ hstep ih => exact step_inv ih hstep

theorem reader_not_freed {N : Nat} {s : State N} (hr : Reach s) {i : Fin N}
    (h : s.readers i > 0) : s.slot i ≠ .freed := by
  intro hf
  have hz := reach_inv hr i hf
  omega

theorem freed_readers_zero {N : Nat} {s : State N} (hr : Reach s) {i : Fin N}
    (h : s.slot i = .freed) : s.readers i = 0 :=
  reach_inv hr i h

/-- No use-after-free: an active reader never sees a freed slot. -/
theorem no_uaf {N : Nat} {s : State N} (hr : Reach s) {i : Fin N}
    (h : s.readers i > 0) : s.slot i ≠ .freed :=
  reader_not_freed hr h

/-- No dangling reference: a reader active while the slot is freed is impossible. -/
def DanglingRef {N : Nat} (s : State N) (i : Fin N) : Prop :=
  s.readers i > 0 ∧ s.slot i = .freed

theorem no_dangling_ref {N : Nat} {s : State N} (hr : Reach s) {i : Fin N} :
    ¬ DanglingRef s i := by
  intro hd
  exact reader_not_freed hr hd.1 hd.2

/-- Lifecycle rank, nondecreasing under every transition. -/
def rank : Slot → Nat
  | .unused => 0
  | .allocated => 1
  | .attached => 2
  | .detached => 3
  | .freed => 4

theorem step_rank {N : Nat} {s s' : State N} {op : Op N} (hstep : Step s op s') :
    ∀ i, rank (s.slot i) ≤ rank (s'.slot i) := by
  cases hstep with
  | alloc i h =>
      intro j
      by_cases hji : j = i
      · subst hji; rw [slot_setSlot_self]; simp [h, rank]
      · rw [slot_setSlot_ne s .allocated hji]; exact Nat.le_refl _
  | attach i h =>
      intro j
      by_cases hji : j = i
      · subst hji; rw [slot_setSlot_self]; simp [h, rank]
      · rw [slot_setSlot_ne s .attached hji]; exact Nat.le_refl _
  | lookup i h =>
      intro j
      rw [slot_setReaders]; exact Nat.le_refl _
  | release i h =>
      intro j
      rw [slot_setReaders]; exact Nat.le_refl _
  | detach i h =>
      intro j
      by_cases hji : j = i
      · subst hji; rw [slot_setSlot_self]; simp [h, rank]
      · rw [slot_setSlot_ne s .detached hji]; exact Nat.le_refl _
  | rcuFree i h hr =>
      intro j
      by_cases hji : j = i
      · subst hji; rw [slot_setSlot_self]; simp [h, rank]
      · rw [slot_setSlot_ne s .freed hji]; exact Nat.le_refl _

/-- Detached entries can be reclaimed once their readers drain. -/
theorem detached_reclaimable {N : Nat} {s : State N} {i : Fin N}
    (h : s.slot i = .detached) (hr : s.readers i = 0) :
    ∃ s', Step s (.rcuFree i) s' ∧ s'.slot i = .freed := by
  refine ⟨_, Step.rcuFree i h hr, slot_setSlot_self s i .freed⟩

/-- Attached entries can always detach, so no active hook is stuck attached. -/
theorem attached_detachable {N : Nat} {s : State N} {i : Fin N}
    (h : s.slot i = .attached) :
    ∃ s', Step s (.detach i) s' ∧ s'.slot i = .detached := by
  refine ⟨_, Step.detach i h, slot_setSlot_self s i .detached⟩

/-- No leaked active hook: an attached entry is live and never freed in the same state. -/
theorem attached_not_freed {N : Nat} {s : State N} {i : Fin N}
    (h : s.slot i = .attached) : s.slot i ≠ .freed := by
  simp [h]

/-- A freed entry never becomes attached again (rank nondecreasing). -/
theorem freed_stays_freed {N : Nat} {s s' : State N} {op : Op N}
    (hstep : Step s op s') {i : Fin N} (h : s.slot i = .freed) :
    s'.slot i = .freed := by
  have hr := step_rank hstep i
  rw [h] at hr
  cases hs : s'.slot i <;> simp [rank, hs] at hr ⊢

/-- A slot with active readers can be looked up again; the count grows. -/
theorem lookup_increments {N : Nat} {s s' : State N} {i : Fin N}
    (h : Step s (.lookup i) s') :
    s'.readers i = s.readers i + 1 ∧ s'.slot i = s.slot i := by
  cases h with
  | lookup j hj => exact ⟨readers_setReaders_self s i _, rfl⟩

/-- Reclaiming a detached slot requires zero readers; with readers it cannot happen. -/
theorem detached_not_freeable {N : Nat} {s s' : State N} {i : Fin N} (hr : s.readers i > 0)
    (h : Step s (.rcuFree i) s') : False := by
  cases h with
  | rcuFree j hj hz => omega

/-- Detaching preserves readers, so a detached entry with readers is not reclaimable. -/
theorem detach_keeps_readers {N : Nat} {s s' : State N} {i : Fin N}
    (h : Step s (.detach i) s') : s'.readers i = s.readers i := by
  cases h with
  | detach j hj => rfl

/-- Releasing after a lookup restores the reader count. -/
theorem lookup_release {N : Nat} {s s' s'' : State N} {i : Fin N}
    (h1 : Step s (.lookup i) s') (h2 : Step s' (.release i) s'') :
    s''.readers i = s.readers i ∧ s''.slot i = s.slot i := by
  cases h1 with
  | lookup j hj =>
    cases h2 with
    | release j hr =>
      constructor
      · simp only [readers_setReaders_self, hr]
        omega
      · simp [slot_setReaders]

/-- A lookup on entry `j` leaves entry `i` (≠ `j`) untouched. -/
theorem lookup_preserves_other {N : Nat} {s s' : State N} {i j : Fin N}
    (h : Step s (.lookup j) s') (hij : i ≠ j) :
    s'.slot i = s.slot i ∧ s'.readers i = s.readers i := by
  cases h with
  | lookup j hj => exact ⟨rfl, readers_setReaders_ne s _ hij⟩

/-- The full lifecycle: allocate, attach, lookup, detach, reclaim frees the slot. -/
theorem full_lifecycle {N : Nat} {s0 : State N} {i : Fin N}
    (h0 : s0.slot i = .unused) (hr0 : s0.readers i = 0) :
    ∃ s1 s2 s3 s4 s5 s6,
      Step s0 (.alloc i) s1 ∧ s1.slot i = .allocated ∧
      Step s1 (.attach i) s2 ∧ s2.slot i = .attached ∧
      Step s2 (.lookup i) s3 ∧ s3.readers i = 1 ∧
      Step s3 (.release i) s4 ∧ s4.readers i = 0 ∧
      Step s4 (.detach i) s5 ∧ s5.slot i = .detached ∧
      Step s5 (.rcuFree i) s6 ∧ s6.slot i = .freed := by
  let s1 : State N := setSlot s0 i .allocated
  let s2 : State N := setSlot s1 i .attached
  let s3 : State N := setReaders s2 i (s2.readers i + 1)
  let s4 : State N := setReaders s3 i (s3.readers i - 1)
  let s5 : State N := setSlot s4 i .detached
  let s6 : State N := setSlot s5 i .freed
  have hs1 : s1.slot i = .allocated := slot_setSlot_self s0 i _
  have hs2 : s2.slot i = .attached := slot_setSlot_self s1 i _
  have hs3 : s3.slot i = .attached := by
    change (setReaders s2 i _).slot i = .attached
    rw [slot_setReaders]; exact hs2
  have hr20 : s2.readers i = 0 := by
    change (setSlot s1 i .attached).readers i = 0
    change s1.readers i = 0
    change s0.readers i = 0
    exact hr0
  have hs3r : s3.readers i = 1 := by
    change (setReaders s2 i (s2.readers i + 1)).readers i = 1
    rw [readers_setReaders_self, hr20]
  have hs4r : s4.readers i = 0 := by
    change (setReaders s3 i (s3.readers i - 1)).readers i = 0
    rw [readers_setReaders_self, hs3r]
  have hs4sl : s4.slot i = .attached := by
    change (setReaders s3 i _).slot i = .attached
    rw [slot_setReaders]; exact hs3
  have hs5 : s5.slot i = .detached := slot_setSlot_self s4 i _
  have hs5r : s5.readers i = 0 := by
    change s4.readers i = 0; exact hs4r
  have hs6 : s6.slot i = .freed := slot_setSlot_self s5 i _
  refine ⟨s1, s2, s3, s4, s5, s6, Step.alloc i h0, hs1, ?_, hs2, ?_, hs3r, ?_, hs4r,
    ?_, hs5, ?_, hs6⟩
  · exact Step.attach i (by rw [hs1])
  · exact Step.lookup i (by rw [hs2])
  · exact Step.release i (by rw [hs3r]; omega)
  · exact Step.detach i (by rw [hs4sl])
  · exact Step.rcuFree i (by rw [hs5]) hs5r

/-- Two lookups on distinct attached entries commute: either order yields the
same state, so the execution order of independent entries is immaterial. -/
theorem lookup_commute {N : Nat} (s : State N) {i j : Fin N} (hij : i ≠ j)
    (hi : s.slot i = .attached) (hj : s.slot j = .attached) :
    ∃ t, Step s (.lookup i) (setReaders s i (s.readers i + 1)) ∧
      Step (setReaders s i (s.readers i + 1)) (.lookup j) t ∧
      Step s (.lookup j) (setReaders s j (s.readers j + 1)) ∧
      Step (setReaders s j (s.readers j + 1)) (.lookup i) t ∧
      t = setReaders (setReaders s i (s.readers i + 1)) j (s.readers j + 1) := by
  have hji : j ≠ i := fun h => hij h.symm
  let t := setReaders (setReaders s j (s.readers j + 1)) i (s.readers i + 1)
  have ht : t = setReaders (setReaders s i (s.readers i + 1)) j (s.readers j + 1) :=
    (setReaders_commute s (s.readers i + 1) (s.readers j + 1) hij).symm
  have hstep_i : Step s (.lookup i) (setReaders s i (s.readers i + 1)) := Step.lookup i hi
  have hstep_j0 : Step s (.lookup j) (setReaders s j (s.readers j + 1)) := Step.lookup j hj
  have hri_j : (setReaders s i (s.readers i + 1)).readers j = s.readers j :=
    readers_setReaders_ne s (i := i) (r := s.readers i + 1) hji
  have hri_i : (setReaders s j (s.readers j + 1)).readers i = s.readers i :=
    readers_setReaders_ne s (i := j) (r := s.readers j + 1) hij
  have hstep_i2 : Step (setReaders s j (s.readers j + 1)) (.lookup i) t := by
    have h := Step.lookup i (s := setReaders s j (s.readers j + 1))
      (by rw [slot_setReaders]; exact hi)
    rw [hri_i] at h
    exact h
  have hstep_j : Step (setReaders s i (s.readers i + 1)) (.lookup j) t := by
    have h := Step.lookup j (s := setReaders s i (s.readers i + 1))
      (by simp only [slot_setReaders, hj])
    rw [hri_j] at h
    rw [← ht] at h
    exact h
  exact ⟨t, hstep_i, hstep_j, hstep_j0, hstep_i2, ht⟩

/-- An attach and a lookup on distinct entries commute. -/
theorem attach_lookup_commute {N : Nat} (s : State N) {i j : Fin N} (hij : i ≠ j)
    (hi : s.slot i = .allocated) (hj : s.slot j = .attached) :
    ∃ t, Step s (.attach i) (setSlot s i .attached) ∧
      Step (setSlot s i .attached) (.lookup j) t ∧
      Step s (.lookup j) (setReaders s j (s.readers j + 1)) ∧
      Step (setReaders s j (s.readers j + 1)) (.attach i) t := by
  have hstep_att : Step s (.attach i) (setSlot s i .attached) := Step.attach i hi
  have hstep_lk0 : Step s (.lookup j) (setReaders s j (s.readers j + 1)) := Step.lookup j hj
  have hstep_lk : Step (setSlot s i .attached) (.lookup j)
      (setReaders (setSlot s i .attached) j ((setSlot s i .attached).readers j + 1)) :=
    Step.lookup j (by rw [slot_setSlot_ne s .attached (fun h => hij h.symm)]; exact hj)
  have hstep_att2 : Step (setReaders s j (s.readers j + 1)) (.attach i)
      (setSlot (setReaders s j (s.readers j + 1)) i .attached) :=
    Step.attach i (by rw [slot_setReaders]; exact hi)
  have heq : setReaders (setSlot s i .attached) j ((setSlot s i .attached).readers j + 1) =
      setSlot (setReaders s j (s.readers j + 1)) i .attached := by
    cases s with
    | mk slot readers =>
      simp [setSlot, setReaders]
  refine ⟨setReaders (setSlot s i .attached) j ((setSlot s i .attached).readers j + 1),
    hstep_att, hstep_lk, hstep_lk0, ?_⟩
  rw [heq]
  exact hstep_att2

/-- The entry a transition acts on. -/
def opEntry {N : Nat} : Op N → Fin N
  | .alloc i => i
  | .attach i => i
  | .lookup i => i
  | .release i => i
  | .detach i => i
  | .rcuFree i => i

/-- Operations on another entry leave entry `i`'s slot and reader count unchanged. -/
theorem step_other {N : Nat} {s s' : State N} {op : Op N} (h : Step s op s')
    {i : Fin N} (hne : opEntry op ≠ i) :
    s'.slot i = s.slot i ∧ s'.readers i = s.readers i := by
  cases h with
  | alloc j _ => exact ⟨slot_setSlot_ne s .allocated (by intro hh; exact hne (by subst hh; rfl)), rfl⟩
  | attach j _ => exact ⟨slot_setSlot_ne s .attached (by intro hh; exact hne (by subst hh; rfl)), rfl⟩
  | lookup j _ => exact ⟨rfl, readers_setReaders_ne s _ (by intro hh; exact hne (by subst hh; rfl))⟩
  | release j _ => exact ⟨rfl, readers_setReaders_ne s _ (by intro hh; exact hne (by subst hh; rfl))⟩
  | detach j _ => exact ⟨slot_setSlot_ne s .detached (by intro hh; exact hne (by subst hh; rfl)), rfl⟩
  | rcuFree j _ _ => exact ⟨slot_setSlot_ne s .freed (by intro hh; exact hne (by subst hh; rfl)), rfl⟩

/-- Under the invariant, a freed entry admits no release (readers are zero). -/
theorem freed_no_release {N : Nat} {s s' : State N} {i : Fin N}
    (hs : Inv s) (hf : s.slot i = .freed) (h : Step s (.release i) s') : False := by
  cases h with
  | release j h0 => have := hs i hf; omega

/-- Under the invariant, a freed entry admits no lookup. -/
theorem freed_no_lookup {N : Nat} {s s' : State N} {i : Fin N}
    (h : Step s (.lookup i) s') (hf : s.slot i = .freed) : False := by
  cases h with
  | lookup j h0 => rw [hf] at h0; cases h0

/-- Under the invariant, a freed entry admits no attach. -/
theorem freed_no_attach {N : Nat} {s s' : State N} {i : Fin N}
    (h : Step s (.attach i) s') (hf : s.slot i = .freed) : False := by
  cases h with
  | attach j h0 => rw [hf] at h0; cases h0

/-- Under the invariant, a freed entry admits no detach. -/
theorem freed_no_detach {N : Nat} {s s' : State N} {i : Fin N}
    (h : Step s (.detach i) s') (hf : s.slot i = .freed) : False := by
  cases h with
  | detach j h0 => rw [hf] at h0; cases h0


end Lifecycle
end Klean
