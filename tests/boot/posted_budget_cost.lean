import Solver.EndToEnd.PostedBudgetCost

namespace PostedBudgetCostTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd
open Solver.EndToEnd.PostedBudget

private def ports : Config := ⟨.pio 15 16, 4⟩
private def mmio : Config := ⟨.mmio 56 57, 8⟩
private def batches : List (List UInt8) := [[0, 9], [], [1, 8, 0], [8]]
private def payload : List UInt8 := [21, 22]
private def runs := attempts mmio 1 2 payload batches

-- The final ready sample needed is in the middle of a batch. Neither the
-- trailing busy sample nor the next ready sample reaches the device.
example : polls mmio batches.flatten 2 = 4 ∧
    PostedOutput.replay mmio 1 2 payload runs.flatten.flatten = some [0, 9, 1, 8] ∧
    runs.flatten.flatten.length = 8 := by decide +kernel

example (k : Nat) : 4 ≤ k ↔ 2 ≤ (batches.flatten.take k).countP mmio.ready :=
  polls_minimal mmio batches.flatten 2 (by decide +kernel) k

-- One byte remains, so the two trailing busy polls both count.
example :
    let xs : List (List UInt8) := [[4], [0, 1]]
    let tr := (attempts ports 1 2 payload xs).flatten.flatten
    polls ports xs.flatten 2 = 3 ∧ observe ports 1 2 tr = [21] ∧ tr.length = 5 := by
  decide +kernel

example : polls ports [] 2 = 0 ∧ polls mmio batches.flatten 0 = 0 ∧
    (attempts ports 1 2 payload [[]]).flatten.flatten = [] ∧
    (attempts mmio 1 2 [] batches).flatten.flatten = [] := by decide +kernel

private def ram : PhysicalMemory := fun a => a.toUInt8
private def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩
private def dst := window 90
private def q : UserCopy.Request := ⟨{ window 21 with permit := fun v _ => v < 23 }, dst⟩
private def short := UserCopy.run q ram 3

-- The third source byte faults. Four memory steps copy the first two
-- bytes and eight DMA steps drain them on the same posted schedule.
example {p : Platform} (s : Memory.State p .sc) (initial : s.memory = ram)
    (z : DMA.State p (mmio.registerBank true).spec) (same : z.memory = short.ram)
    (empty : z.bus 2 = []) :
    short.fault = some 23 ∧
    ∃ path t, Steps (Memory.semantics p .sc) s path { s with memory := short.ram } ∧
      path.length = 4 ∧ PostedRetry.Drained mmio 1 2 z runs t ∧
      Steps (DMA.machine p (mmio.registerBank true).spec) z runs.flatten.flatten t ∧
      runs.flatten.flatten.length = 8 ∧ t.memory = short.ram ∧ t.bus 2 = [] := by
  have safe : UserCopy.Safe q 3 := by
    have apart : ∀ j < 3, ∀ i < j,
        q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
    refine ⟨by decide, by decide, fun i j d lt hj hit => ?_⟩
    rw [← hit]
    exact apart j hj i lt
  have alias : CopyOut.Alias dst.table dst.permit dst.cache dst.base q.dst short.done := by
    refine ⟨by decide +kernel, fun j _ b hit => ⟨?_, rfl⟩⟩
    simpa [q, dst, window, UserCopy.Window.resolve, UserCopy.Window.va, guard] using hit
  obtain ⟨path, bs, t, copy, size, src, _, drained, dma, clear, mem, _, _, steps⟩ :=
    execute_cost mmio 1 2 (by decide +kernel) s safe dst (by rw [initial]; exact alias)
      batches z (by rw [initial]; exact same) empty
  rw [initial] at copy size src mem steps
  have read : CopyOut.source q ram short.done = some payload := by decide +kernel
  obtain rfl : bs = payload := Option.some.inj (src.symm.trans read)
  exact ⟨by decide +kernel, path, t, copy, size, drained, dma, steps, mem, clear⟩

end PostedBudgetCostTest
