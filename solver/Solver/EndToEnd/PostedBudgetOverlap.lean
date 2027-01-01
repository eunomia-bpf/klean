import Solver.Machine.Device.PostedPrefix
import Solver.EndToEnd.PostedBudgetPair

/-! Interleavings of individual posted polls, writes and completions on two devices. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

/-- Preserve each device's order, allowing a switch while a write is still pending. -/
inductive Overlap : Trace → Trace → Trace → Prop
  | nil : Overlap [] [] []
  | left {l r tr : Trace} {e : Label} : Overlap l r tr → Overlap (e :: l) r (e :: tr)
  | right {l r tr : Trace} {e : Label} : Overlap l r tr → Overlap l (e :: r) (e :: tr)

variable (c : Config) {p : Platform} {i j : CpuId} {a b : DeviceId}
  {l r tr : Trace} {x y : Bank}

open PostedOutput.Stream in
/-- The cursor accounts for any outstanding write. The rest of the local
trace must drain it and end at the specified bank. -/
private def Remaining (i : CpuId) (d : DeviceId) (tr : Trace)
    (bank : Bank) (fifo : Bus.Queue) (last : Bank) : Prop :=
  ∃ q seen initial u, AtCut c q seen initial bank fifo ∧
    feed c i d q tr = some u ∧ u.awaitingCompletion = false ∧
    (seen ++ observe c i d tr).foldl (applyByte c) initial = last

open PostedOutput.Stream in
private theorem start (i : CpuId) (d : DeviceId) (bs : List UInt8)
    (batches : List (List UInt8)) (bank : Bank) :
    Remaining c i d (attempts c i d bs batches).flatten.flatten bank []
      ((bs.take (batches.flatten.countP c.ready)).foldl (applyByte c) bank) := by
  rw [flatten]
  obtain ⟨vs, replay, _⟩ := PostedOutput.replay_generated c i d batches.flatten bs
  have check := (check_iff c i d bs _ _).mpr ⟨vs, replay, rfl⟩
  obtain ⟨u, fed, done⟩ := Option.bind_eq_some_iff.mp check
  have clear : u.awaitingCompletion = false := by
    cases h : u.awaitingCompletion
    · rfl
    · simp [PostedOutput.Stream.finish, h] at done
  refine ⟨{ requests := .polling bs }, [], bank, u, ⟨rfl, rfl⟩, fed, clear, ?_⟩
  rw [PostedOutput.observed_schedule]
  rfl

open PostedOutput.Stream in
private theorem advance (valid : c.valid = true) {e : Label}
    (s : DMA.State p (c.registerBank true).spec)
    (h : Remaining c i a (e :: l) (s.devices a) (s.bus a) x) :
    ∃ bank fifo, (DMA.machine p (c.registerBank true).spec).step s e
      { s with devices := DMA.update s.devices a bank, bus := DMA.update s.bus a fifo } ∧
      Remaining c i a l bank fifo x := by
  obtain ⟨q, seen, initial, u, cut, fed, clear, last⟩ := h
  cases one : step c i a q e with
  | none => simp [feed, one] at fed
  | some v =>
    obtain ⟨_, bank, fifo, move, next⟩ := step_execute c i a valid one s cut
    refine ⟨bank, fifo, move, v, _, initial, u, next, by simpa [feed, one] using fed, clear, ?_⟩
    have split : observe c i a (e :: l) = observe c i a [e] ++ observe c i a l :=
      List.filterMap_append (l := [e]) (l' := l)
    rwa [split, ← List.append_assoc] at last

open PostedOutput.Stream in
private theorem drained {bank : Bank} {fifo : Bus.Queue}
    (h : Remaining c i a [] bank fifo x) : fifo = [] ∧ bank = x := by
  obtain ⟨q, seen, initial, u, cut, fed, clear, last⟩ := h
  change some q = some u at fed
  cases fed
  simp [AtCut, clear] at cut
  simp [observe] at last
  exact ⟨cut.1, cut.2.trans last⟩

/-- Replace the participating banks and empty both queues. -/
private def result (a b : DeviceId) (x y : Bank) (s : DMA.State p (c.registerBank true).spec) :
    DMA.State p (c.registerBank true).spec :=
  { s with devices := DMA.update (DMA.update s.devices a x) b y
           bus := DMA.update (DMA.update s.bus a []) b [] }

private theorem restore {α : Type} {f : Nat → α} {v w : α}
    (ha : f a = v) (hb : f b = w) : DMA.update (DMA.update f a v) b w = f := by
  subst v w
  funext k
  unfold DMA.update
  split
  · subst k; rfl
  · split
    · subst k; rfl
    · rfl

private theorem run (valid : c.valid = true) (distinct : a ≠ b)
    (merged : Overlap l r tr) (s : DMA.State p (c.registerBank true).spec)
    (ha : Remaining c i a l (s.devices a) (s.bus a) x)
    (hb : Remaining c j b r (s.devices b) (s.bus b) y) :
    Steps (DMA.machine p (c.registerBank true).spec) s tr (result c a b x y s) := by
  induction merged generalizing s with
  | nil =>
    obtain ⟨qa, xa⟩ := drained c ha
    obtain ⟨qb, yb⟩ := drained c hb
    have eq : result c a b x y s = s := by
      unfold result
      erw [restore xa yb, restore qa qb]
    rw [eq]
    exact .refl _
  | left _ ih =>
    obtain ⟨bank, fifo, move, next⟩ := advance c valid s ha
    let t := { s with devices := DMA.update s.devices a bank, bus := DMA.update s.bus a fifo }
    have eq : result c a b x y t = result c a b x y s := by
      unfold result
      congr 1 <;> funext k <;> by_cases h : k = a <;> simp [t, DMA.update, h]
    rw [← eq]
    exact .step move (ih t (by simpa [t, DMA.update] using next)
      (by simpa [t, DMA.update, Ne.symm distinct] using hb))
  | right _ ih =>
    obtain ⟨bank, fifo, move, next⟩ := advance c valid s hb
    let t := { s with devices := DMA.update s.devices b bank, bus := DMA.update s.bus b fifo }
    have eq : result c a b x y t = result c a b x y s := by
      unfold result
      congr 1 <;> funext k <;> by_cases h : k = b <;> simp [t, DMA.update, h] <;> rfl
    rw [← eq]
    exact .step move (ih t (by simpa [t, DMA.update, distinct] using ha)
      (by simpa [t, DMA.update] using next))

/-- Any merge of individual labels admits execution to the serial state.
The merge supplies attribution: neither a silent flush nor a port number
alone identifies the device. No other queue is required to be empty. -/
theorem execute_overlap (valid : c.valid = true) (distinct : a ≠ b)
    {xs ys : List UInt8} {left right : List (List UInt8)}
    (merged : Overlap (attempts c i a xs left).flatten.flatten
      (attempts c j b ys right).flatten.flatten tr)
    (s : DMA.State p (c.registerBank true).spec) (first : s.bus a = []) (second : s.bus b = []) :
    Steps (DMA.machine p (c.registerBank true).spec) s tr
      (finish c b ys right (finish c a xs left s)) := by
  have ha := start c i a xs left (s.devices a)
  have hb := start c j b ys right (s.devices b)
  rw [← first] at ha
  rw [← second] at hb
  have exec := run c valid distinct merged s ha hb
  unfold result at exec
  rw [restore first second] at exec
  unfold finish
  simpa only [DMA.update, ite_eq_right (Ne.symm distinct)] using! exec

end Solver.EndToEnd.PostedBudget
