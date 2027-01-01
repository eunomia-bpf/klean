import Solver.EndToEnd.PostedBudgetResume

namespace PostedBudgetResumeTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd
open Solver.EndToEnd.PostedBudget

private def cfg : Config := ⟨.mmio 40 41, 8⟩
private def early : List (List UInt8) := [[8], [], [0]]
private def late : List (List UInt8) := [[0, 8, 8]]
private def excess : List (List UInt8) := [[0], [8]]
private def payload : List UInt8 := [11, 12, 13]
private def batches := early ++ late ++ excess

-- A busy batch leaves two bytes outstanding. Replaying the first byte
-- instead of advancing to the suffix is rejected.
example : PostedRetry.retry cfg 1 2 payload (attempts cfg 1 2 payload early) = some [12, 13] ∧
    PostedRetry.retry cfg 1 2 [12, 13] (attempts cfg 1 2 payload late) = none ∧
    attempts cfg 1 2 payload batches =
      attempts cfg 1 2 payload early ++ attempts cfg 1 2 [12, 13] late ++ [[[]], [[]]] := by
  decide +kernel

private def ram : PhysicalMemory := fun a => a.toUInt8
private def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩
private def dst := window 70
private def q : UserCopy.Request := ⟨{ window 11 with permit := fun v _ => v < 14 }, dst⟩
private def short := UserCopy.run q ram 4

-- Choose two cuts of the same execution. The second is already at the
-- final state despite the two remaining batches and a four-byte request.
example {p : Platform} (s : Memory.State p .sc) (initial : s.memory = ram)
    (z : DMA.State p (cfg.registerBank true).spec) (same : z.memory = short.ram)
    (empty : z.bus 2 = []) :
    short.fault = some 14 ∧
    PostedRetry.check cfg 1 2 dst short (attempts cfg 1 2 payload early) = some [12, 13] ∧
    ∃ u t, Segment cfg 1 2 payload batches z t ∧
      Segment cfg 1 2 payload early z u ∧ u.memory = short.ram ∧ u.bus 2 = [] ∧
      u.devices 2 = applyByte cfg (z.devices 2) 11 ∧
      Segment cfg 1 2 [12, 13] (late ++ excess) u t ∧
      t.devices 2 = [12, 13].foldl (applyByte cfg) (u.devices 2) ∧
      Segment cfg 1 2 payload (early ++ late) z t ∧
      Segment cfg 1 2 [] excess t t := by
  have safe : UserCopy.Safe q 4 := by
    have apart : ∀ j < 4, ∀ i < j,
        q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
    refine ⟨by decide, by decide, fun i j d lt hj hit => ?_⟩
    rw [← hit]
    exact apart j hj i lt
  have alias : CopyOut.Alias dst.table dst.permit dst.cache dst.base q.dst short.done := by
    refine ⟨by decide +kernel, fun j _ b hit => ⟨?_, rfl⟩⟩
    simpa [q, dst, window, UserCopy.Window.resolve, UserCopy.Window.va, guard] using hit
  obtain ⟨_, _, bs, t, src, _, whole, cuts⟩ :=
    execute_resume cfg 1 2 (by decide +kernel) s safe dst (by rw [initial]; exact alias)
      batches z (by rw [initial]; exact same) empty
  rw [initial] at src cuts
  have read : CopyOut.source q ram short.done = some payload := by decide +kernel
  obtain rfl : bs = payload := Option.some.inj (src.symm.trans read)
  obtain ⟨checked, _, u, first, rest, _⟩ := cuts early (late ++ excess) rfl
  obtain ⟨_, _, v, full, tail, saturated⟩ := cuts (early ++ late) excess rfl
  have done := (saturated (by decide +kernel)).2
  subst v
  exact ⟨by decide +kernel, checked, u, t, whole, first, first.memory.trans same, first.empty,
    first.bank, rest, rest.bank, full, tail⟩

end PostedBudgetResumeTest
