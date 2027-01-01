import Solver.EndToEnd.PostedBudgetPair

/-! Interleaving whole drained attempts on two distinct devices. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

/-- Each choice appends one complete attempt, preserving local retry order. -/
inductive Interleave : List (List Trace) → List (List Trace) → Trace → Prop where
  | nil : Interleave [] [] []
  | left {xs ys tr} (x : List Trace) (rest : Interleave xs ys tr) :
      Interleave (x :: xs) ys (x.flatten ++ tr)
  | right {xs ys tr} (y : List Trace) (rest : Interleave xs ys tr) :
      Interleave xs (y :: ys) (y.flatten ++ tr)

variable (c : Config) {p : Platform}

private theorem finish_nil (d : DeviceId) (bs : List UInt8)
    (s : DMA.State p (c.registerBank true).spec) : finish c d bs [] s = s := by
  unfold finish
  congr 1
  funext k
  by_cases h : k = d <;> simp [DMA.update, h]
  rfl

/-- Draining the first batch and resuming with the unsent suffix is the
same state update as draining the whole budget at once. -/
theorem finish_cons (d : DeviceId) (bs vs : List UInt8) (more : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) :
    finish c d bs (vs :: more) s =
      finish c d (bs.drop (vs.countP c.ready)) more (finish c d bs [vs] s) := by
  have split (m n : Nat) : bs.take (m + n) = bs.take m ++ (bs.drop m).take n := by
    rw [List.take_drop]
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_add_right m n)] using
      (List.take_append_drop m (bs.take (m + n))).symm
  unfold finish
  congr 1
  funext k
  by_cases h : k = d
  · subst k
    simp only [DMA.update, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.countP_append, split]
    exact List.foldl_append
  · simp [DMA.update, h]

/-- Every order-preserving merge of complete attempts admits a DMA execution
to the serial final state from `execute_pair`. No other queue needs to be
empty. The merged labels need not determine a unique device in port space. -/
theorem execute_interleave (valid : c.valid = true) {i j : CpuId} {a b : DeviceId}
    (distinct : a ≠ b) {xs ys : List UInt8} {left right : List (List UInt8)}
    {tr : Trace} (merged : Interleave (attempts c i a xs left) (attempts c j b ys right) tr)
    (s : DMA.State p (c.registerBank true).spec) (first : s.bus a = []) (second : s.bus b = []) :
    Steps (DMA.machine p (c.registerBank true).spec) s tr
      (finish c b ys right (finish c a xs left s)) := by
  generalize hl : attempts c i a xs left = l at merged
  generalize hr : attempts c j b ys right = r at merged
  induction merged generalizing xs ys left right s with
  | nil =>
    cases left <;> cases right <;> simp [attempts] at hl hr
    rw [finish_nil, finish_nil]
    exact .refl _
  | left x _ ih =>
    cases left with
    | nil => contradiction
    | cons vs more =>
      rw [attempts] at hl
      obtain ⟨rfl, tail⟩ := List.cons.inj hl
      have run := finish_steps c valid i a xs [vs] s first
      rw [finish_cons]
      exact run.trans (ih _ first second tail hr)
  | right y _ ih =>
    cases right with
    | nil => contradiction
    | cons vs more =>
      rw [attempts] at hr
      obtain ⟨rfl, tail⟩ := List.cons.inj hr
      have run := finish_steps c valid j b ys [vs] s second
      rw [finish_cons, finish_commute c xs ys left [vs] s distinct]
      exact run.trans (ih _ first second hl tail)

end Solver.EndToEnd.PostedBudget
