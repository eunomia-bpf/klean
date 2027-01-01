import Solver.Machine.Device.PostedOutput

namespace PostedOutputTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

def mapped : Config := ⟨.mmio 0x100000012 0x200000012, 4⟩
def ports : Config := ⟨.pio 0x12 0x21, 4⟩

-- The high address bits distinguish the status and data registers.
example : (mapped.registerBank true).validBank = true ∧
    schedule mapped 2 7 true (trace mapped 2 7 [2, 5, 0, 4] [255, 0, 9]) =
      [.vis (.mmioRead 2 7 0x200000012 1 2), .vis (.mmioRead 2 7 0x200000012 1 5),
       .vis (.mmioWrite 2 7 0x100000012 1 255), .tau, .vis (.mmioRead 2 7 0x200000012 1 0),
       .vis (.mmioRead 2 7 0x200000012 1 4), .vis (.mmioWrite 2 7 0x100000012 1 0),
       .tau] := by decide +kernel

-- No extra read after payload exhaustion. Busy samples alone cause no flush.
example : schedule ports 2 7 true (trace ports 2 7 [4, 4] [9]) =
      [.vis (.portIn 2 0x21 1 4), .vis (.portOut 2 0x12 1 9), .tau] ∧
    schedule ports 2 7 true (trace ports 2 7 [0] [9]) = [.vis (.portIn 2 0x21 1 0)] ∧
    schedule ports 2 7 true (trace ports 2 7 [4] []) = [] := by decide +kernel

-- Check the intermediate state of an actual issue, a blocked read, and one flush.
example (s : Bank) :
    let cfg := mapped.registerBank true
    let q := [(mapped.dataRegister true, (255 : UInt64))]
    Bus.issue cfg.spec s [] (send mapped 255) = some (s, q) ∧
    Bus.issue cfg.spec s q (poll mapped 4) = none ∧
    Bus.flush cfg.spec s q = some (applyByte mapped s 255, []) := by
  exact ⟨issue_data mapped true (by decide +kernel) s 255, rfl, rfl⟩

-- The final register holds the second accepted byte, with one byte still unsent.
example {p : Platform} (s : DMA.State p (mapped.registerBank true).spec) (empty : s.bus 7 = []) :
    ∃ tr t, Steps (DMA.machine p (mapped.registerBank true).spec) s tr t ∧
      observe mapped 2 7 tr = [255, 13] ∧ t.bus 7 = [] ∧ t.memory = s.memory ∧
      (t.devices 7 : Bank).value mapped.space mapped.data = 13 := by
  obtain ⟨tr, t, run, _, bytes, clear, mem, bank⟩ :=
    PostedOutput.execute mapped 2 7 (by decide +kernel) [5, 0, 4] [255, 13, 9] s empty
  change observe mapped 2 7 tr = [255, 13] at bytes
  refine ⟨tr, t, run, bytes, clear, mem, ?_⟩
  rw [bank, bytes]
  rfl

end PostedOutputTest
