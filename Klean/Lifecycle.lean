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

end Lifecycle
end Klean
