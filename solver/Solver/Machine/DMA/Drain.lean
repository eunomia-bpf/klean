import Solver.Machine.DMA
import Std.Data.TreeMap

namespace Solver.Machine.DMA.Drain
open Solver.Core

/-- A completion identifies a transaction within one device, without naming
its pinned physical byte. Issuing a transfer has the converse visibility. -/
abbrev Key := DeviceId × Nat

def key (x : Transfer) : Key := (x.dev, x.id)

def completion : Label → Option Key
  | .vis (.dmaCompletion dev id) => some (dev, id)
  | _ => none

def target : Label → Option PhysAddr
  | .vis (.dmaRead _ _ pa _) | .vis (.dmaWrite _ _ pa _) => some pa
  | _ => none

attribute [local instance] lexOrd

private abbrev Counts := Std.TreeMap Key Nat

private def record (acc : Counts) : Option Key → Counts
  | some k => acc.insert k (acc.getD k 0 + 1)
  | none => acc

private def tally {α : Type} (project : α → Option Key) (xs : List α) : Counts :=
  xs.foldl (fun acc x => record acc (project x)) ∅

private theorem tally_spec {α : Type} (project : α → Option Key) (xs : List α) (k : Key) :
    (tally project xs).getD k 0 = xs.countP (fun x => project x == some k) := by
  suffices ∀ acc : Counts, (xs.foldl (fun m x => record m (project x)) acc).getD k 0 =
      acc.getD k 0 + xs.countP (fun x => project x == some k) by
    simpa [tally] using this ∅
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih, List.countP_cons]
    cases project x with
    | none => simp [record]
    | some a =>
      by_cases e : a = k <;> simp [record, Std.TreeMap.getD_insert, e] <;> omega

/-- Check a quiet interval for this region. Unrelated devices and other
bytes of the same device can stay busy. Count every initial occurrence of
each relevant key, even if a supplied initial queue has duplicate IDs. -/
def check (r : Region) (pending : List Transfer) (tr : Trace) : Bool :=
  let issued := tally (some ∘ key) pending
  let retired := tally completion tr
  tr.all (fun l => !(target l).any r) &&
    pending.all fun x => !r x.pa || issued.getD (key x) 0 ≤ retired.getD (key x) 0

/-- Observable queue changes. An ID can be reused only after its previous
transaction has left the queue. Cancellation and reset do not retire it. -/
inductive Change : List Transfer → Label → List Transfer → Prop where
  | idle {xs l} (quiet : target l = none) (silent : completion l = none) : Change xs l xs
  | issue {xs} (x : Transfer) (fresh : ∀ y ∈ xs, key x ≠ key y) :
      Change xs (.vis (transferEvent x)) (x :: xs)
  | retire {xs} (x : Transfer) (pending : x ∈ xs) :
      Change xs (.vis (.dmaCompletion x.dev x.id)) (xs.erase x)

private theorem fresh_key {io next : IommuState} {dev id v data x}
    (h : io.submit dev id v data = some (x, next)) :
    ∀ y ∈ io.outstanding, key x ≠ key y := by
  cases hm : io.lookup dev v with
  | none => simp [IommuState.submit, hm] at h
  | some m =>
    simp [IommuState.submit, hm, guard, failure, List.any_eq_false] at h
    grind [key]

variable {base : Platform} {d : DeviceSpec}

theorem step_change {s t : State base d} {l}
    (h : Step base d s l t) : Change s.iommu.outstanding l t.iommu.outstanding := by
  cases h with
  | issue _ _ _ _ x next _ submit =>
    obtain ⟨_, _, _, queued, _⟩ := IommuState.submit_spec submit
    change Change _ _ next.outstanding
    rw [queued]
    exact .issue x (fresh_key submit)
  | complete x _ pending _ => exact .retire x pending
  | io _ _ a _ _ _ =>
    cases a with
    | mk space _ _ _ write => cases space <;> cases write <;> exact .idle rfl rfl
  | _ => exact .idle rfl rfl

def multiplicity (xs : List Transfer) (k : Key) : Nat :=
  xs.countP fun x => key x == k

/-- Work backwards from a surviving transaction. In a step that did not
issue to its byte, the same transaction was already pending and no new
transaction could have used its key. -/
theorem Change.survivor {xs ys l} (h : Change xs l ys) (x : Transfer)
    (mem : x ∈ ys) (miss : target l ≠ some x.pa) :
    x ∈ xs ∧ multiplicity xs (key x) = multiplicity ys (key x) +
      (if completion l == some (key x) then 1 else 0) := by
  cases h with
  | idle _ silent => exact ⟨mem, by simp [silent]⟩
  | issue y fresh =>
    have addr : target (.vis (transferEvent y)) = some y.pa := by
      unfold transferEvent
      split <;> rfl
    have no : completion (.vis (transferEvent y)) = none := by
      unfold transferEvent
      split <;> rfl
    rcases List.mem_cons.mp mem with rfl | prev
    · exact False.elim (miss addr)
    exact ⟨prev, by simp [no, multiplicity, fresh x prev]⟩
  | retire y pending =>
    refine ⟨List.mem_of_mem_erase mem, ?_⟩
    have eq := (List.perm_cons_erase pending).countP_eq (fun a => key a == key x)
    simpa [multiplicity, List.countP_cons, completion, key] using eq

def Unique (xs : List Transfer) : Prop := ∀ k, multiplicity xs k ≤ 1

theorem Change.unique {xs ys l} (h : Change xs l ys) (u : Unique xs) : Unique ys := by
  intro k
  cases h with
  | idle => exact u k
  | issue x fresh =>
    by_cases e : key x = k
    · subst k
      have zero : xs.countP (fun a => key a == key x) = 0 := by
        apply List.countP_eq_zero.mpr
        exact fun y hy eq => fresh y hy (eq_of_beq eq).symm
      simp [multiplicity, zero]
    · simpa [multiplicity, List.countP_cons, e] using u k
  | retire x pending =>
    have count := (List.perm_cons_erase pending).countP_eq (fun a => key a == k)
    have one := u k
    unfold multiplicity at *
    rw [count, List.countP_cons] at one
    omega

theorem Change.persist {xs ys l} (h : Change xs l ys) (x : Transfer)
    (mem : x ∈ xs) (miss : completion l ≠ some (key x)) : x ∈ ys := by
  cases h with
  | idle => exact mem
  | issue => exact List.mem_cons_of_mem _ mem
  | retire y _ =>
    have diff : x ≠ y := by intro e; subst y; exact miss rfl
    exact (List.mem_erase_of_ne diff).mpr mem

variable {M : MachineSemantics (platform base d)}

def Projects (M : MachineSemantics (platform base d)) : Prop :=
  ∀ s l t, M.step s l t → Change s.iommu.outstanding l t.iommu.outstanding

theorem unique_reachable (changes : Projects M) {s t} (init : Unique s.iommu.outstanding)
    (run : Reachable M s t) : Unique t.iommu.outstanding :=
  Reachable.invariant_induction (M := M) (Inv := fun u => Unique u.iommu.outstanding)
    init (fun _ _ _ ih h => (changes _ _ _ h).unique ih) _ run

theorem persist (changes : Projects M) {s t tr} (run : Steps M s tr t)
    (x : Transfer) (mem : x ∈ s.iommu.outstanding)
    (miss : ∀ l ∈ tr, completion l ≠ some (key x)) : x ∈ t.iommu.outstanding := by
  induction run with
  | refl => exact mem
  | step h _ ih =>
    exact ih ((changes _ _ _ h).persist x mem (miss _ List.mem_cons_self))
      (fun l hl => miss l (List.mem_cons_of_mem _ hl))

/-- The transfer that survives an interval with no new requests to its
address accounts for a strictly positive remainder of its original key. -/
theorem survivor
    (changes : Projects M)
    {s t tr} (run : Steps M s tr t) (x : Transfer) (mem : x ∈ t.iommu.outstanding)
    (miss : ∀ l ∈ tr, target l ≠ some x.pa) :
    x ∈ s.iommu.outstanding ∧
    tr.countP (fun l => completion l == some (key x)) < multiplicity s.iommu.outstanding (key x) := by
  induction run with
  | refl =>
    exact ⟨mem, List.countP_pos_iff.mpr ⟨x, mem, by simp⟩⟩
  | step h _ ih =>
    obtain ⟨prev, lt⟩ := ih mem (fun l hl => miss l (List.mem_cons_of_mem _ hl))
    obtain ⟨first, count⟩ := (changes _ _ _ h).survivor x prev (miss _ List.mem_cons_self)
    exact ⟨first, by rw [count, List.countP_cons]; omega⟩

theorem check_sound
    (changes : Projects M)
    {s t tr r} (run : Steps M s tr t) (pass : check r s.iommu.outstanding tr = true) :
    NoOutstandingDMA t r := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, tally_spec] at pass
  intro x mem
  by_cases h : r x.pa = false
  · exact h
  exfalso
  have miss : ∀ l ∈ tr, target l ≠ some x.pa := by
    intro l hl hit
    have quiet := pass.1 l hl
    simp [hit, h] at quiet
  obtain ⟨first, lt⟩ := survivor changes run x mem miss
  have le := (pass.2 x first).resolve_left h
  exact Nat.not_le_of_lt lt (by simpa [multiplicity] using le)

/-- Exact for a quiet interval starting with unique device/ID pairs.
A new issue into the region makes the interval unsuitable for this check
even if the new transfer also completes. -/
theorem check_iff (changes : Projects M) {s t tr r} (run : Steps M s tr t)
    (u : Unique s.iommu.outstanding) (quiet : ∀ l ∈ tr, (target l).any r = false) :
    check r s.iommu.outstanding tr = true ↔ NoOutstandingDMA t r := by
  refine ⟨check_sound changes run, fun drained => ?_⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, tally_spec]
  refine ⟨quiet, fun x hx => ?_⟩
  by_cases h : r x.pa = false
  · exact .inl h
  right
  refine Nat.le_trans (m := 1) ?_ ?_
  · simpa [multiplicity] using u (key x)
  apply Nat.one_le_iff_ne_zero.mpr
  intro zero
  have missed := List.countP_eq_zero.mp zero
  exact h (drained x (persist changes run x hx (fun l hl eq => missed l hl (by simp [eq]))))

theorem drained_dma {s t tr r} (run : Steps (machine base d) s tr t)
    (pass : check r s.iommu.outstanding tr = true) : NoOutstandingDMA t r :=
  check_sound (M := machine base d) (fun _ _ _ h => step_change h) run pass

end Solver.Machine.DMA.Drain
