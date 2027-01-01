import Solver.EndToEnd.PostedBudgetPair

namespace PostedBudgetPairTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd.PostedBudget

private def cfg : Config := ⟨.mmio 40 41, 8⟩
private def left : List (List UInt8) := [[1], [], [9, 0]]
private def right : List (List UInt8) := [[8], [0, 8, 8]]
private def l := (attempts cfg 1 2 [11, 12] left).flatten.flatten
private def r := (attempts cfg 1 3 [21, 22] right).flatten.flatten

-- One CPU, two MMIO devices. Only the first budget runs short.
example : l ++ r ≠ r ++ l ∧
    observe cfg 1 2 (l ++ r) = [11] ∧ observe cfg 1 2 (r ++ l) = [11] ∧
    observe cfg 1 3 (l ++ r) = [21, 22] ∧ observe cfg 1 3 (r ++ l) = [21, 22] := by
  decide +kernel

-- Neither order flushes a pending write on a third device.
example {p : Platform} (s : DMA.State p (cfg.registerBank true).spec)
    (a : s.bus 2 = []) (b : s.bus 3 = [])
    (pending : s.bus 4 = [(cfg.dataRegister true, 33)]) :
    ∃ t, Steps (DMA.machine p (cfg.registerBank true).spec) s (l ++ r) t ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) s (r ++ l) t ∧
      t.memory = s.memory ∧ t.bus 2 = [] ∧ t.bus 3 = [] ∧
      t.bus 4 = [(cfg.dataRegister true, 33)] ∧ t.devices 4 = s.devices 4 ∧
      t.devices 2 = applyByte cfg (s.devices 2) 11 ∧
      t.devices 3 = applyByte cfg (applyByte cfg (s.devices 3) 21) 22 := by
  obtain ⟨lr, rl, ram, bus, other, first, second⟩ :=
    execute_pair cfg [11, 12] [21, 22] left right s (by decide +kernel) 1 1
      (by decide) a b
  exact ⟨_, lr, rl, ram, by rw [bus, a], by rw [bus, b], by rw [bus, pending],
    other 4 (by decide) (by decide), first, second⟩

private def ports : Config := ⟨.pio 40 41, 8⟩

-- PIO events identify the port alone. The final-state result does not
-- imply that reversing the schedules preserves the observed byte order.
example :
    let x := (attempts ports 1 2 [11, 12] left).flatten.flatten
    let y := (attempts ports 1 3 [21, 22] right).flatten.flatten
    observe ports 1 2 (x ++ y) = [11, 21, 22] ∧
    observe ports 1 2 (y ++ x) = [21, 22, 11] := by
  decide +kernel

end PostedBudgetPairTest
