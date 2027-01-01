import Solver.Machine.Memory
import Solver.Machine.Interrupt.Service

namespace Solver.Machine.Memory
open Solver.Core

structure Region where
  base : PhysAddr
  size : Nat

namespace Region

def contains (r : Region) (x : PhysAddr) : Bool :=
  r.base ≤ x && x.toNat < r.base.toNat + r.size

/-- Preserve all potentially draining operations, including those at
unrelated addresses. A locked update elsewhere can empty a CPU FIFO. -/
def relevant : Label → Bool
  | .vis (.memWrite ..) | .vis (.atomicRMW ..) | .vis (.fence ..)
  | .vis (.irqDeliver ..) | .vis (.irqReturn ..) => true
  | _ => false

/-- Use the existing byte transfer once per label. For an in-range
write, select its own address so it always registers as a hit. -/
def advance (r : Region) (m : MemoryModel) (p : List CpuId) (l : Label) : List CpuId :=
  let x := match l with
    | .vis (.memWrite _ _ a _ _ _) | .vis (.atomicRMW _ a _ _ _ _) =>
      if r.contains a then a else r.base
    | _ => r.base
  outstanding m x p l

def check (r : Region) (m : MemoryModel) (tr : Trace) : Bool :=
  0 < r.size && r.base.toNat + r.size ≤ 2^64 &&
    (tr.foldl (advance r m) []).isEmpty && Interrupt.Service.check tr

variable {r : Region} {m : MemoryModel} {tr : Trace} {x : PhysAddr}

theorem advance_sound (inside : r.contains x = true) {p q : List CpuId} (sub : p ⊆ q)
    (l : Label) : outstanding m x p l ⊆ if relevant l then advance r m q l else q := by
  cases l with
  | tau => exact sub
  | vis e =>
    cases e <;> try exact sub
    case fence c o =>
      cases o <;> simp [advance, outstanding, relevant, List.subset_def] at sub ⊢ <;> grind
    all_goals
      simp only [advance, relevant, ↓reduceIte]
      unfold outstanding
      split <;> simp [List.subset_def] at sub ⊢ <;> grind

/-- One pass suffices for arbitrarily many bytes. The trace may omit
loads, silent propagation, raises and device events. -/
theorem check_sound (ok : r.check m (tr.filter relevant) = true) :
    Interrupt.Service.check tr = true ∧
      ∀ a, r.contains a = true → checkDrained m a tr = true := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff] at ok
  constructor
  · have same (a : Interrupt.Service.Active) :
        (tr.filter relevant).foldlM Interrupt.Service.update a =
        tr.foldlM Interrupt.Service.update a := by
      clear ok
      induction tr generalizing a with
      | nil => rfl
      | cons l ls ih =>
        by_cases h : relevant l = true
        · simp [h, List.foldlM_cons, ih]
        have eq : Interrupt.Service.update a l = some a := by
          cases l with
          | tau => rfl
          | vis e => cases e <;> first | rfl | contradiction
        simp [h, List.foldlM_cons, eq, ih]
    unfold Interrupt.Service.check at *
    rw [← same]
    exact ok.2
  · intro a inside
    have aux (p q : List CpuId) (sub : p ⊆ q) :
        tr.foldl (outstanding m a) p ⊆ (tr.filter relevant).foldl (advance r m) q := by
      clear ok
      induction tr generalizing p q with
      | nil => exact sub
      | cons l ls ih =>
        have next := advance_sound (m := m) inside sub l
        cases h : relevant l <;> simp [h] at next ⊢ <;> exact ih _ _ next
    have bound := aux [] [] (by simp)
    rw [ok.1.2] at bound
    exact List.isEmpty_iff.mpr (List.subset_nil.mp bound)

end Region
end Solver.Machine.Memory
