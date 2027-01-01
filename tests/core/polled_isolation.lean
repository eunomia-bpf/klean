import Solver.Machine.Device.PolledIsolation

open Solver.Core Solver.Machine Solver.Machine.PolledOutput

namespace PolledIsolationTest

def ports : Config := ⟨.pio 9 10, 4⟩
def mapped : Config := ⟨.mmio 0x100000012 0x200000012, 4⟩

-- The same sample and payload sequence on both register spaces.
def samples : List UInt8 := [0, 4, 0, 1, 5]
def payload : List UInt8 := [7, 255]

-- Nonempty positive port-space example: every device observes the two bytes.
example : observe ports 2 3 (trace ports 2 3 samples payload) = [7, 255] ∧
    observe ports 2 8 (trace ports 2 3 samples payload) = [7, 255] ∧
    observe ports 2 3 (trace ports 2 3 samples payload) = payload := by decide +kernel

-- Another CPU observes no byte, port or memory mapped.
example : observe ports 5 3 (trace ports 2 3 samples payload) = [] ∧
    observe mapped 5 7 (trace mapped 2 7 samples payload) = [] := by decide +kernel

-- Memory-mapped labels name the device; another device observes nothing,
-- while the generating device still receives both bytes.
example : observe mapped 2 7 (trace mapped 2 7 samples payload) = [7, 255] := by decide +kernel

example : observe mapped 2 6 (trace mapped 2 7 samples payload) = [] := by decide +kernel

example : observe mapped 2 6 (trace mapped 2 7 samples payload) = [] :=
  observe_other_mmio mapped 2 7 6 rfl (by decide +kernel) samples payload

-- Payload exhaustion stops the trace: one byte out of two.
example : observe mapped 2 7 (trace mapped 2 7 samples [0]) = [0] := by decide +kernel
example : observe mapped 2 7 (trace mapped 2 7 [0] payload) = [] := by decide +kernel

-- In port space a foreign device identifier changes nothing.
example : observe ports 2 99 (trace ports 2 3 samples payload) = [7, 255] ∧
    observe ports 2 3 (trace ports 2 3 samples payload) = [7, 255] := by decide +kernel

-- The general statements specialize to these configurations.
example : observe mapped 2 6 (trace mapped 2 7 samples payload) = [] := by
  have v : mapped.valid = true := by decide +kernel
  have mm : mapped.space = .mmio := rfl
  exact observe_other_mmio mapped 2 7 6 mm (by decide +kernel) samples payload

example : observe ports 5 3 (trace ports 2 3 samples payload) = [] := by
  exact observe_other_cpu ports 2 5 3 (by decide +kernel) samples payload

example : observe ports 2 9 (trace ports 2 3 samples payload) =
    observe ports 2 3 (trace ports 2 3 samples payload) := by
  have pio : ports.space = .pio := rfl
  exact observe_pio_d ports 2 pio 9 3 _

example : ports.data ≠ ports.status := data_ne_status ports (by decide +kernel)

-- A read-only observation of busy polls yields no bytes on any device.
example : observe mapped 2 7 (trace mapped 2 7 [0, 0, 0] payload) = [] ∧
    observe ports 2 4 (trace ports 2 4 [0, 0] payload) = [] := by decide +kernel

end PolledIsolationTest
