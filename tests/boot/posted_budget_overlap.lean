import Solver.EndToEnd.PostedBudgetOverlap

namespace PostedBudgetOverlapTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd.PostedBudget

private def cfg : Config := ⟨.mmio 40 41, 8⟩
private def left : List (List UInt8) := [[], [8]]
private def right : List (List UInt8) := [[9], [0, 8]]
private def first := (attempts cfg 1 2 [11, 12] left).flatten.flatten
private def second := (attempts cfg 1 3 [21, 22] right).flatten.flatten

-- Both requests are outstanding after four labels. Device 3 completes
-- first and polls again while device 2 still has a pending write.
private def merged : Trace :=
  [.vis (.mmioRead 1 2 41 1 8), .vis (.mmioWrite 1 2 40 1 11),
   .vis (.mmioRead 1 3 41 1 9), .vis (.mmioWrite 1 3 40 1 21),
   .tau, .vis (.mmioRead 1 3 41 1 0), .tau,
   .vis (.mmioRead 1 3 41 1 8), .vis (.mmioWrite 1 3 40 1 22), .tau]

private theorem order : Overlap first second merged :=
  .left (.left (.right (.right (.right (.right (.left (.right (.right (.right .nil)))))))))

example : observe cfg 1 2 merged = [11] ∧ observe cfg 1 3 merged = [21, 22] ∧
    merged ≠ first ++ second ∧ merged ≠ second ++ first := by
  decide +kernel

-- The short budget on device 2 leaves its second byte unsent. Both
-- queues drain, with the third device's queue and bank left untouched.
example {p : Platform} (s : DMA.State p (cfg.registerBank true).spec)
    (a : s.bus 2 = []) (b : s.bus 3 = [])
    (pending : s.bus 4 = [(cfg.dataRegister true, 33)]) :
    ∃ t, Steps (DMA.machine p (cfg.registerBank true).spec) s merged t ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) s (first ++ second) t ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) s (second ++ first) t ∧
      t.memory = s.memory ∧ t.bus 2 = [] ∧ t.bus 3 = [] ∧
      t.bus 4 = [(cfg.dataRegister true, 33)] ∧ t.devices 4 = s.devices 4 ∧
      t.devices 2 = applyByte cfg (s.devices 2) 11 ∧
      t.devices 3 = applyByte cfg (applyByte cfg (s.devices 3) 21) 22 := by
  have valid : cfg.valid = true := by decide +kernel
  have distinct : (2 : DeviceId) ≠ 3 := by decide
  obtain ⟨lr, rl, ram, bus, other, x, y⟩ :=
    execute_pair cfg [11, 12] [21, 22] left right s valid 1 1 distinct a b
  exact ⟨_, execute_overlap cfg valid distinct order s a b, lr, rl, ram, by rw [bus, a],
    by rw [bus, b], by rw [bus, pending], other 4 (by decide) (by decide), x, y⟩

end PostedBudgetOverlapTest
