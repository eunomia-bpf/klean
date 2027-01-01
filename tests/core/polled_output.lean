import Solver.Machine.Device.SerialPort

open Solver.Core Solver.Machine Solver.Machine.PolledOutput

namespace PolledOutputTest

-- The addresses agree in the low 32 bits.
def dataAddr : UInt64 := 0x100000012
def statusAddr : UInt64 := 0x200000012
def mapped : Config := ⟨.mmio dataAddr statusAddr, 4⟩
def ports : SerialPort.Config := ⟨0x12, 0x21, 4⟩

example : mapped.valid = true ∧ mapped.bank.validBank = true ∧
    (Config.mk (.mmio dataAddr dataAddr) 4).valid = false ∧
    { mapped with mask := 0 }.valid = false := by decide +kernel

-- Busy polls stay visible and the last sample arrives before the second byte can go out.
example : trace mapped 2 7 [2, 5, 0] [255, 0] =
    [.vis (.mmioRead 2 7 statusAddr 1 2), .vis (.mmioRead 2 7 statusAddr 1 5),
     .vis (.mmioWrite 2 7 dataAddr 1 255), .vis (.mmioRead 2 7 statusAddr 1 0)] ∧
    observe mapped 2 7 (trace mapped 2 7 [2, 5, 0] [255, 0]) = [255] := by decide +kernel

example : trace mapped 2 7 [4, 4, 0] [0] =
    [.vis (.mmioRead 2 7 statusAddr 1 4), .vis (.mmioWrite 2 7 dataAddr 1 0)] ∧
    trace mapped 2 7 [] [1] = [] ∧ trace mapped 2 7 [4] [] = [] := by decide +kernel

-- Wrong device, CPU, width, address or address space cannot contribute a byte.
example : observe mapped 2 7
    [.vis (.mmioWrite 2 6 dataAddr 1 1), .vis (.mmioWrite 1 7 dataAddr 1 2),
     .vis (.mmioWrite 2 7 dataAddr 2 3), .vis (.mmioWrite 2 7 statusAddr 1 4),
     .vis (.portOut 2 0x12 1 5), .vis (.mmioWrite 2 7 dataAddr 1 6)] = [6] := by decide +kernel

example : trace ports.polled 2 7 [0, 4] [8, 9] =
    [SerialPort.poll ports 2 0, SerialPort.poll ports 2 4, SerialPort.send ports 2 8] ∧
    SerialPort.observe ports 2 [.vis (.mmioWrite 2 7 0x12 1 8)] = [] := by decide +kernel

example {p : Platform} (s : DMA.State p mapped.bank.spec) (empty : s.bus 7 = []) :
    ∃ tr t, Steps (DMA.machine p mapped.bank.spec) s tr t ∧ t.bus 7 = [] ∧
      t.memory = s.memory ∧ observe mapped 2 7 tr = [255, 0] := by
  obtain ⟨t, run, clear, mem⟩ :=
    execute mapped 2 7 (by decide +kernel) [0, 4, 1, 255] [255, 0] s empty
  exact ⟨_, t, run, clear, mem, complete _ _ _ _ _ (by decide +kernel)⟩

end PolledOutputTest
