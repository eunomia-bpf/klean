import Solver.Machine.Device.PostedStream

namespace PostedStreamTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

def ports : Config := ⟨.pio 15 16, 4⟩
def busy : Label := .vis (.portIn 1 16 1 2)
def ready : Label := .vis (.portIn 1 16 1 5)
def sent (b : UInt64) : Label := .vis (.portOut 1 15 1 b)

-- Chunk boundaries can fall on either side of the write. Empty chunks
-- discharge neither a pending write nor a pending completion.
example : feed ports 1 2 ⟨.polling [255], false⟩ [busy, ready] =
      some ⟨.pending 255 [], false⟩ ∧
    feed ports 1 2 ⟨.pending 255 [], false⟩ [sent 255] = some ⟨.polling [], true⟩ ∧
    checkChunks ports 1 2 [255] [[busy, ready], [], [sent 255], []] = none ∧
    checkChunks ports 1 2 [255] [[busy, ready], [], [sent 255], [], [.tau]] = some [] := by
  decide +kernel

example : checkChunks ports 1 2 [] [] = some [] ∧
    checkChunks ports 1 2 [255] [[busy], [busy]] = some [255] ∧
    checkChunks ports 1 2 [255, 0] [[ready], [sent 255], [.tau, busy]] = some [0] ∧
    checkChunks ports 1 2 [255, 0] [[ready, sent 255], [.tau, ready], [sent 0, .tau]] =
      some [] := by decide +kernel

-- A completion cannot move across a busy poll, precede its write, or repeat.
-- A posted PIO stream splits into ready, write and completion chunks. Only
-- the status port or the data port changes in the captures below, keeping
-- CPU, value, width and completion placement fixed.
def badReady : Label := .vis (.portIn 1 17 1 5)
def badSent (b : UInt64) : Label := .vis (.portOut 1 17 1 b)

example : checkChunks ports 1 2 [255] [[busy, ready], [sent 255], [.tau]] = some [] ∧
    checkChunks ports 1 2 [255, 0]
      [[busy, ready], [sent 255], [.tau, ready], [sent 0], [.tau]] = some [] := by
  decide +kernel

example : feed ports 1 2 ⟨.polling [255], false⟩ [busy, ready] =
      some ⟨.pending 255 [], false⟩ ∧
    feed ports 1 2 ⟨.pending 255 [], false⟩ [sent 255] = some ⟨.polling [], true⟩ ∧
    feed ports 1 2 ⟨.polling [255], false⟩ [busy, badReady] = none ∧
    feed ports 1 2 ⟨.pending 255 [], false⟩ [badSent 255] = none := by
  decide +kernel

-- Moving the chunk boundary away from the ready/write split rejects both
-- wrong ports as well.
example : checkChunks ports 1 2 [255] [[busy, ready], [sent 255], [.tau]] = some [] ∧
    checkChunks ports 1 2 [255] [[busy, ready], [.tau, sent 255]] = none ∧
    checkChunks ports 1 2 [255] [[busy, ready, sent 255, .tau]] = some [] ∧
    checkChunks ports 1 2 [255] [[busy, badReady, sent 255, .tau]] = none ∧
    checkChunks ports 1 2 [255] [[busy, ready, badSent 255, .tau]] = none ∧
    checkChunks ports 1 2 [255] [[busy], [badReady, sent 255], [.tau]] = none ∧
    checkChunks ports 1 2 [255] [[busy, ready], [badSent 255, .tau]] = none ∧
    checkChunks ports 1 2 [255, 0]
      [[busy, ready], [sent 255], [.tau, ready], [sent 0], [.tau]] = some [] ∧
    checkChunks ports 1 2 [255, 0]
      [[busy, ready], [badSent 255], [.tau, ready], [sent 0], [.tau]] = none ∧
    checkChunks ports 1 2 [255, 0]
      [[busy, ready], [sent 255], [.tau, badReady], [sent 0], [.tau]] = none := by
  decide +kernel

example : checkChunks ports 1 2 [255, 0] [[ready, sent 255], [busy, .tau]] = none ∧
    checkChunks ports 1 2 [255, 0] [[ready], [.tau, sent 255]] = none ∧
    checkChunks ports 1 2 [255, 0] [[ready, sent 255, .tau], [.tau]] = none ∧
    checkChunks ports 1 2 [255] [[ready, sent 255], [.tau], [busy]] = none ∧
    checkChunks ports 1 2 [255] [[ready], [sent 511], [.tau]] = none ∧
    checkChunks ports 1 2 [255] [[busy], [.tau]] = none ∧
    checkChunks ports 1 2 [255] [[ready]] = none := by decide +kernel

def mapped : Config := ⟨.mmio 0x10000000f 0x200000010, 4⟩
def rd : Label := .vis (.mmioRead 1 2 0x200000010 1 5)
def wr (b : UInt64) : Label := .vis (.mmioWrite 1 2 0x10000000f 1 b)
def chunks : List Trace := [[rd], [wr 255], [.tau, rd, wr 0], [], [.tau]]

example : checkChunks mapped 1 2 [255, 0, 7] chunks = some [7] ∧
    checkChunks mapped 1 3 [255, 0, 7] chunks = none ∧
    checkChunks mapped 1 2 [255] [[rd], [.vis (.mmioWrite 1 2 15 1 255)], [.tau]] = none ∧
    checkChunks mapped 1 2 [255, 0] [[rd, wr 255], [rd, wr 0], [.tau, .tau]] = none := by
  decide +kernel

-- The final completion updates the actual register despite the unsent suffix.
example {p : Platform} (s : DMA.State p (mapped.registerBank true).spec) (empty : s.bus 2 = []) :
    observe mapped 1 2 chunks.flatten = [255, 0] ∧
      ∃ t, Steps (DMA.machine p (mapped.registerBank true).spec) s chunks.flatten t ∧
        t.bus 2 = [] ∧ t.memory = s.memory ∧
        (t.devices 2 : Bank).value mapped.space mapped.data = 0 := by
  have hit : checkChunks mapped 1 2 [255, 0, 7] chunks = some [7] := by decide +kernel
  rw [checkChunks_eq] at hit
  obtain ⟨seen, t, run, clear, mem, bank⟩ :=
    check_execute mapped 1 2 (by decide +kernel) hit s empty
  have bytes : observe mapped 1 2 chunks.flatten = [255, 0] :=
    List.append_cancel_right (bs := [7]) seen
  refine ⟨bytes, t, run, clear, mem, ?_⟩
  rw [bank, bytes]
  rfl

end PostedStreamTest
