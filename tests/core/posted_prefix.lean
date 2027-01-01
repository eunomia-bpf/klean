import Solver.Machine.Device.PostedPrefix

namespace PostedPrefixTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

def ports : Config := ⟨.pio 15 16, 4⟩
def polls : Trace := [.vis (.portIn 1 16 1 2), .vis (.portIn 1 16 1 5)]

-- A ready sample reserves the byte without issuing it or mutating the bank.
example {p : Platform} (s : DMA.State p (ports.registerBank true).spec) (empty : s.bus 2 = []) :
    ∃ t, Steps (DMA.machine p (ports.registerBank true).spec) s polls t ∧
      t.memory = s.memory ∧ t.bus 2 = [] ∧ t.devices 2 = s.devices 2 := by
  have hit : feed ports 1 2 ⟨.polling [255, 0], false⟩ polls =
      some ⟨.pending 255 [0], false⟩ := by decide +kernel
  obtain ⟨_, t, run, mem, cut⟩ := feed_execute ports 1 2 (by decide +kernel) hit s empty
  exact ⟨t, run, mem, cut⟩

def mapped : Config := ⟨.mmio 0x10000000f 0x200000010, 4⟩
def rd : Label := .vis (.mmioRead 1 2 0x200000010 1 5)
def wr (b : UInt64) : Label := .vis (.mmioWrite 1 2 0x10000000f 1 b)
def requests : Trace := [rd, wr 255, .tau, rd, wr 0]
def queued : Cursor := ⟨.polling [7], true⟩

example : finish queued = none ∧ queued.unsent = [7] ∧
    feed mapped 1 2 queued [rd] = none ∧
    feed mapped 1 2 queued [.tau, .tau] = none := by decide +kernel

-- The second request is visible but the first value is still in the bank.
-- Resume on that same state and commit the second byte with one bus step.
example {p : Platform} (s : DMA.State p (mapped.registerBank true).spec) (empty : s.bus 2 = []) :
    ∃ u t, Steps (DMA.machine p (mapped.registerBank true).spec) s requests u ∧
      u.bus 2 = [(mapped.dataRegister true, 0)] ∧
      (u.devices 2 : Bank).value mapped.space mapped.data = 255 ∧
      Steps (DMA.machine p (mapped.registerBank true).spec) u [.tau] t ∧
      t.bus 2 = [] ∧ (t.devices 2 : Bank).value mapped.space mapped.data = 0 ∧
      t.memory = s.memory := by
  have hit : feed mapped 1 2 ⟨.polling [255, 0, 7], false⟩ requests = some queued := by
    decide +kernel
  have flush : feed mapped 1 2 queued [.tau] = some ⟨.polling [7], false⟩ := by decide +kernel
  obtain ⟨_, u, first, mem, cut⟩ := feed_execute mapped 1 2 (by decide +kernel) hit s empty
  obtain ⟨_, t, last, keep, done⟩ := resume mapped 1 2 (by decide +kernel) flush u cut
  obtain ⟨committed, b, split, _, fifo, bank⟩ := cut
  change [255] ++ [0] = committed ++ [b] at split
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
  obtain ⟨clear, final⟩ := done
  refine ⟨u, t, first, fifo, ?_, last, clear, ?_, keep.trans mem⟩
  · rw [bank]; rfl
  · rw [final]; rfl

end PostedPrefixTest
