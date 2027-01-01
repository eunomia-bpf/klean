import Solver.Machine.Device.PostedReplay

namespace PostedReplayTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

def ports : Config := ⟨.pio 9 10, 4⟩
def busy : Label := .vis (.portIn 2 10 1 1)
def ready : Label := .vis (.portIn 2 10 1 5)
def sent : Label := .vis (.portOut 2 9 1 255)

-- Busy polls need no completion. Trailing samples disappear at exhaustion.
example : PostedOutput.replay ports 2 3 [255] [] = some [] ∧
    PostedOutput.replay ports 2 3 [255] [busy] = some [1] ∧
    PostedOutput.replay ports 2 3 [255] [busy, ready, sent, .tau] = some [1, 5] ∧
    PostedOutput.replay ports 2 3 [255]
      (schedule ports 2 3 true (trace ports 2 3 [1, 5, 0] [255])) = some [1, 5] := by
  decide +kernel

-- Each mutation has the same valid visible requests. Counting completions
-- alone would miss a completion moved across the following busy read.
example : PostedOutput.replay ports 2 3 [255, 7] [ready, sent, .tau, busy] = some [5, 1] ∧
    PostedOutput.replay ports 2 3 [255, 7] [ready, sent, busy] = none ∧
    PostedOutput.replay ports 2 3 [255, 7] [ready, sent, busy, .tau] = none ∧
    PostedOutput.replay ports 2 3 [255, 7] [ready, sent, .tau, .tau, busy] = none ∧
    PostedOutput.replay ports 2 3 [255] [ready, sent] = none ∧
    PostedOutput.replay ports 2 3 [] [.tau] = none := by decide +kernel

-- Correctly placed completions cannot repair invalid visible requests.
example : PostedOutput.replay ports 2 3 [255] [busy, sent, .tau] = none ∧
    PostedOutput.replay ports 2 3 [255] [ready, sent, .tau, busy] = none ∧
    PostedOutput.replay ports 2 3 [255] [ready, .vis (.portOut 2 9 1 511), .tau] = none := by
  decide +kernel

def mapped : Config := ⟨.mmio 0x100000009 0x200000009, 4⟩

def wideReady : Label := .vis (.portIn 2 10 1 261)
def wideWidthReady : Label := .vis (.portIn 2 10 2 5)
def otherCpuReady : Label := .vis (.portIn 3 10 1 5)
def readStatusWide : Label := .vis (.mmioRead 2 3 0x200000009 1 261)
def readStatusWideWidth : Label := .vis (.mmioRead 2 3 0x200000009 2 5)
def readStatusOtherCpu : Label := .vis (.mmioRead 3 3 0x200000009 1 5)

def readStatus : Label := .vis (.mmioRead 2 3 0x200000009 1 5)
def writeData (b : UInt64) : Label := .vis (.mmioWrite 2 3 0x100000009 1 b)
def capture : Trace := [readStatus, writeData 255, .tau, readStatus, writeData 0, .tau]

-- Preserve device identity and full addresses even when low bits alias.
example : PostedOutput.replay mapped 2 3 [255, 0, 9] capture = some [5, 5] ∧
    PostedOutput.replay mapped 2 4 [255, 0, 9] capture = none ∧
    PostedOutput.replay mapped 2 3 [255] [readStatus, .vis (.mmioWrite 2 3 9 1 255), .tau] =
      none ∧
    PostedOutput.replay mapped 2 3 [255, 0]
      [readStatus, writeData 255, readStatus, writeData 0, .tau, .tau] = none := by
  decide +kernel

-- The status read must keep its full recorded value, access width and CPU.
-- The write and its silent completion stay valid in every mutation.
example : PostedOutput.replay ports 2 3 [255] [busy, ready, sent, .tau] = some [1, 5] ∧
    PostedOutput.replay ports 2 3 [255] [busy, wideReady, sent, .tau] = none ∧
    PostedOutput.replay ports 2 3 [255] [busy, wideWidthReady, sent, .tau] = none ∧
    PostedOutput.replay ports 2 3 [255] [busy, otherCpuReady, sent, .tau] = none := by
  decide +kernel

example : PostedOutput.replay mapped 2 3 [255] [readStatus, writeData 255, .tau] = some [5] ∧
    PostedOutput.replay mapped 2 3 [255] [readStatusWide, writeData 255, .tau] = none ∧
    PostedOutput.replay mapped 2 3 [255] [readStatusWideWidth, writeData 255, .tau] = none ∧
    PostedOutput.replay mapped 2 3 [255] [readStatusOtherCpu, writeData 255, .tau] = none := by
  decide +kernel

-- Execute precisely the supplied labels, leaving the last payload byte unsent.
example {p : Platform} (s : DMA.State p (mapped.registerBank true).spec) (empty : s.bus 3 = []) :
    observe mapped 2 3 capture = [255, 0] ∧
      ∃ t, Steps (DMA.machine p (mapped.registerBank true).spec) s capture t ∧
        t.bus 3 = [] ∧ t.memory = s.memory ∧
        (t.devices 3 : Bank).value mapped.space mapped.data = 0 := by
  obtain ⟨bytes, t, run, clear, mem, bank⟩ :=
    PostedOutput.replay_execute mapped 2 3 (by decide +kernel)
      (bs := [255, 0, 9]) (vs := [5, 5]) (tr := capture) (by decide +kernel) s empty
  refine ⟨bytes, t, run, clear, mem, ?_⟩
  rw [bank, bytes]
  rfl

end PostedReplayTest
