import Solver.EndToEnd.PostedBudgetInterleave

namespace PostedBudgetInterleaveTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd.PostedBudget

private def cfg : Config := ⟨.mmio 40 41, 8⟩
private def left : List (List UInt8) := [[0, 8], [9], []]
private def right : List (List UInt8) := [[8], [0, 8, 8]]
private def l := attempts cfg 1 2 [11, 12, 13] left
private def r := attempts cfg 1 3 [21, 22] right

-- The final left attempt is empty. The extra ready poll on the right is unused.
private def mixed : Trace :=
  [.vis (.mmioRead 1 2 41 1 0), .vis (.mmioRead 1 2 41 1 8), .vis (.mmioWrite 1 2 40 1 11), .tau,
   .vis (.mmioRead 1 3 41 1 8), .vis (.mmioWrite 1 3 40 1 21), .tau,
   .vis (.mmioRead 1 2 41 1 9), .vis (.mmioWrite 1 2 40 1 12), .tau,
   .vis (.mmioRead 1 3 41 1 0), .vis (.mmioRead 1 3 41 1 8), .vis (.mmioWrite 1 3 40 1 22), .tau]

private theorem alternating : Interleave l r mixed :=
  .left _ (.right _ (.left _ (.right _ (.left _ .nil))))

example : mixed ≠ l.flatten.flatten ++ r.flatten.flatten ∧
    mixed ≠ r.flatten.flatten ++ l.flatten.flatten ∧
    observe cfg 1 2 mixed = [11, 12] ∧ observe cfg 1 3 mixed = [21, 22] := by
  decide +kernel

-- All three executions share a final state, including the unrelated pending write.
example {p : Platform} (s : DMA.State p (cfg.registerBank true).spec)
    (a : s.bus 2 = []) (b : s.bus 3 = [])
    (pending : s.bus 4 = [(cfg.dataRegister true, 33)]) :
    ∃ t, Steps (DMA.machine p (cfg.registerBank true).spec) s mixed t ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) s (l.flatten.flatten ++ r.flatten.flatten) t ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) s (r.flatten.flatten ++ l.flatten.flatten) t ∧
      t.bus 4 = [(cfg.dataRegister true, 33)] ∧ t.devices 4 = s.devices 4 ∧
      t.devices 2 = applyByte cfg (applyByte cfg (s.devices 2) 11) 12 ∧
      t.devices 3 = applyByte cfg (applyByte cfg (s.devices 3) 21) 22 := by
  have valid : cfg.valid = true := by decide +kernel
  have run := execute_interleave cfg valid (by decide : 2 ≠ 3) alternating s a b
  obtain ⟨lr, rl, _, bus, other, first, second⟩ :=
    execute_pair cfg [11, 12, 13] [21, 22] left right s valid 1 1 (by decide) a b
  exact ⟨_, run, lr, rl, by rw [bus, pending], other 4 (by decide) (by decide), first, second⟩

end PostedBudgetInterleaveTest
