import Solver.Machine.Device.PolledReplay

open Solver.Core Solver.Machine Solver.Machine.PolledOutput

namespace PolledReplayTest

def ports : Config := ⟨.pio 9 10, 4⟩
def busy : Label := .vis (.portIn 2 10 1 1)
def ready : Label := .vis (.portIn 2 10 1 5)
def sent : Label := .vis (.portOut 2 9 1 255)

-- Port events carry no device id. A busy poll after a send can end a segment.
def capture : Trace := [busy, ready, sent, busy]
example : replay ports 2 3 [255, 7] capture = some [1, 5, 1] ∧
    replay ports 2 8 [255, 7] capture = some [1, 5, 1] ∧
    replay ports 2 3 [255] capture = none := by decide +kernel

example {p : Platform} (s : DMA.State p ports.bank.spec) (empty : s.bus 3 = []) :
    observe ports 2 3 capture = [255] ∧
      ∃ t, Steps (DMA.machine p ports.bank.spec) s capture t ∧
        t.bus 3 = [] ∧ t.memory = s.memory :=
  replay_execute ports 2 3 (by decide +kernel) (bs := [255, 7]) (vs := [1, 5, 1])
    (tr := capture) (by decide +kernel) s empty

-- Exhaustion can hide trailing samples, but never a missing required write.
example : replay ports 2 3 [255] (trace ports 2 3 [1, 5, 0] [255]) = some [1, 5] ∧
    replay ports 2 3 [] [] = some [] ∧ replay ports 2 3 [255] [] = some [] ∧
    replay ports 2 3 [255] [ready] = none := by decide +kernel

example : replay ports 2 3 [255] [busy, sent] = none ∧
    replay ports 2 3 [255] [sent] = none ∧
    replay ports 2 3 [255] [ready, .tau, sent] = none ∧
    replay ports 2 3 [7, 255] [ready, sent] = none ∧
    replay ports 2 3 [255] [ready, .vis (.portOut 2 9 1 511)] = none := by decide +kernel

def mapped : Config := ⟨.mmio 0x100000009 0x20000000a, 4⟩
def readStatus : Label := .vis (.mmioRead 2 3 0x20000000a 1 5)
def writeData : Label := .vis (.mmioWrite 2 3 0x100000009 1 255)

-- Preserve all address and sample bits, CPU, device, width and transport.
example : replay mapped 2 3 [255] [readStatus, writeData] = some [5] ∧
    replay mapped 2 3 [255] [ready, sent] = none ∧
    replay mapped 2 3 [255] [.vis (.mmioRead 2 3 10 1 5), writeData] = none ∧
    replay mapped 2 3 [255] [.vis (.mmioRead 2 3 0x20000000a 1 261), writeData] = none ∧
    replay mapped 2 3 [255] [.vis (.mmioRead 2 4 0x20000000a 1 5), writeData] = none ∧
    replay mapped 2 3 [255] [readStatus, .vis (.mmioWrite 1 3 0x100000009 1 255)] = none ∧
    replay mapped 2 3 [255] [readStatus, .vis (.mmioWrite 2 3 0x100000009 2 255)] = none := by
  decide +kernel

end PolledReplayTest
