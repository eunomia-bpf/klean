import Solver.Machine.Device.PolledStream

open Solver.Core Solver.Machine Solver.Machine.PolledOutput
open Solver.Machine.PolledOutput.Stream

namespace PolledStreamTest

def ports : Config := ⟨.pio 15 16, 4⟩
def busy : Label := .vis (.portIn 1 16 1 2)
def ready : Label := .vis (.portIn 1 16 1 5)
def sent : Label := .vis (.portOut 1 15 1 255)

-- A chunk boundary may interrupt a single iteration. Only the write consumes a byte.
example : feed ports 1 2 (.polling [255, 0]) [busy, ready] = some (.pending 255 [0]) ∧
    checkChunks ports 1 2 [255, 0] [[busy, ready], [], [sent, busy]] = some [0] ∧
    checkChunks ports 1 2 [255, 0] [[busy], [ready], [sent, ready], [.vis (.portOut 1 15 1 0)]] =
      some [] := by decide +kernel

example : checkChunks ports 1 2 [] [] = some [] ∧
    checkChunks ports 1 2 [255] [[], [busy], [busy]] = some [255] ∧
    checkChunks ports 1 2 [255] [[ready], []] = none ∧
    checkChunks ports 1 2 [255] [[ready], [sent], [busy]] = none := by decide +kernel

-- The pending write may neither be skipped nor replaced by another byte or CPU.
example : checkChunks ports 1 2 [255] [[ready], [busy, sent]] = none ∧
    checkChunks ports 1 2 [255] [[ready], [.tau, sent]] = none ∧
    checkChunks ports 1 2 [255] [[busy], [sent]] = none ∧
    checkChunks ports 1 2 [255] [[ready], [.vis (.portOut 1 15 1 511)]] = none ∧
    checkChunks ports 1 2 [255] [[ready], [.vis (.portOut 2 15 1 255)]] = none := by
  decide +kernel

-- A busy poll does not validate the next sample: a ready-looking value with
-- high bits set, a wrong status port, or a wrong CPU in a later chunk is
-- rejected, while the same payload and write split across chunks succeed.
example : checkChunks ports 1 2 [255] [[busy], [ready], [sent]] = some [] ∧
    checkChunks ports 1 2 [255] [[busy], [.vis (.portIn 1 16 1 261)], [sent]] = none ∧
    checkChunks ports 1 2 [255] [[busy], [.vis (.portIn 1 17 1 5)], [sent]] = none ∧
    checkChunks ports 1 2 [255] [[busy], [.vis (.portIn 2 16 1 5)], [sent]] = none := by
  decide +kernel

def mapped : Config := ⟨.mmio 0x10000000f 0x200000010, 4⟩
def rd : Label := .vis (.mmioRead 1 2 0x200000010 1 5)
def wr : Label := .vis (.mmioWrite 1 2 0x10000000f 1 255)

example : checkChunks mapped 1 2 [255] [[rd], [wr]] = some [] ∧
    checkChunks mapped 1 2 [255] [[.vis (.mmioRead 1 2 16 1 5)], [wr]] = none ∧
    checkChunks mapped 1 2 [255] [[.vis (.mmioRead 1 2 0x200000010 1 261)], [wr]] = none ∧
    checkChunks mapped 1 2 [255] [[rd], [.vis (.mmioWrite 1 3 0x10000000f 1 255)]] = none ∧
    checkChunks mapped 1 2 [255] [[rd], [.vis (.mmioWrite 1 2 0x10000000f 2 255)]] = none ∧
    checkChunks mapped 1 2 [255] [[rd], [sent]] = none := by decide +kernel

example {p : Platform} (s : DMA.State p mapped.bank.spec) (empty : s.bus 2 = [])
    (chunks : List Trace) (hit : checkChunks mapped 1 2 [255, 0] chunks = some [0]) :
    observe mapped 1 2 chunks.flatten ++ [0] = [255, 0] ∧
      ∃ t, Steps (DMA.machine p mapped.bank.spec) s chunks.flatten t ∧
        t.bus 2 = [] ∧ t.memory = s.memory := by
  rw [checkChunks_eq] at hit
  exact check_execute mapped 1 2 (by decide +kernel) hit s empty

end PolledStreamTest
