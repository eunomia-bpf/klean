import Solver.EndToEnd.PostedBudget

/-! Two finite posted schedules on different devices share the same final DMA state. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

variable (c : Config) {p : Platform}

/-- The drained schedule updates one bank with the prefix covered by ready polls. -/
def finish (d : DeviceId) (bs : List UInt8) (batches : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) : DMA.State p (c.registerBank true).spec :=
  { s with devices :=
      DMA.update s.devices d ((bs.take (batches.flatten.countP c.ready)).foldl
        (applyByte c) (s.devices d)) }

theorem finish_steps (valid : c.valid = true) (i : CpuId) (d : DeviceId)
    (bs : List UInt8) (batches : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) (empty : s.bus d = []) :
    Steps (DMA.machine p (c.registerBank true).spec) s
      (attempts c i d bs batches).flatten.flatten (finish c d bs batches s) := by
  rw [flatten]
  exact execute_schedule_exact c i d true valid batches.flatten bs s empty

variable {a b : DeviceId} (xs ys : List UInt8) (left right : List (List UInt8))
  (s : DMA.State p (c.registerBank true).spec)

theorem finish_commute (distinct : a ≠ b) :
    finish c b ys right (finish c a xs left s) =
      finish c a xs left (finish c b ys right s) := by
  unfold finish
  congr 1
  funext k
  by_cases ha : k = a
  · subst k
    simp [DMA.update, distinct]
  · simp [DMA.update, ha, Ne.symm distinct]

/-- Both orders admit executions ending in the same state. The traces can
differ, and port events need not identify a unique device. Only the two
participating queues must start empty. -/
theorem execute_pair (valid : c.valid = true) (i j : CpuId) (distinct : a ≠ b)
    (first : s.bus a = []) (second : s.bus b = []) :
    let l := (attempts c i a xs left).flatten.flatten
    let r := (attempts c j b ys right).flatten.flatten
    let t := finish c b ys right (finish c a xs left s)
    Steps (DMA.machine p (c.registerBank true).spec) s (l ++ r) t ∧
    Steps (DMA.machine p (c.registerBank true).spec) s (r ++ l) t ∧
    t.memory = s.memory ∧ t.bus = s.bus ∧
    (∀ k, k ≠ a → k ≠ b → t.devices k = s.devices k) ∧
    t.devices a = (xs.take (left.flatten.countP c.ready)).foldl (applyByte c) (s.devices a) ∧
    t.devices b = (ys.take (right.flatten.countP c.ready)).foldl (applyByte c) (s.devices b) := by
  intro l r t
  refine ⟨(finish_steps c valid i a xs left s first).trans
    (finish_steps c valid j b ys right _ second), ?_, rfl, rfl, ?_, ?_, ?_⟩
  · unfold t
    rw [finish_commute c xs ys left right s distinct]
    exact (finish_steps c valid j b ys right s second).trans
      (finish_steps c valid i a xs left _ first)
  · intro k ha hb
    simp [t, finish, DMA.update, ha, hb]
  · simp [t, finish, DMA.update, distinct]
    rfl
  · simp [t, finish, DMA.update, Ne.symm distinct]
    rfl

end Solver.EndToEnd.PostedBudget
