import Solver.EndToEnd.PolledCopy

namespace PolledCopyTest
open Solver.Core Solver.Machine Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Two readable source bytes. The sender sees the destination at a different
-- virtual base, including the untouched third byte.
def q : UserCopy.Request :=
  ⟨{ window 7 with permit := fun v _ => v < 9 }, window 60⟩

def sender : UserCopy.Window := { window 160 with table := fun v => some (v.addr - 100) }
def short := UserCopy.run q ram 3
def ports : PolledOutput.Config := ⟨.pio 5 6, 2⟩
def busy : Label := .vis (.portIn 1 6 1 1)
def ready : Label := .vis (.portIn 1 6 1 2)
def send (v : UInt64) : Label := .vis (.portOut 1 5 1 v)
def capture : Trace := [busy, ready, send 7, ready, send 8]

example : short.done = 2 ∧ short.fault = some 9 ∧ short.ram 62 = 62 ∧
    PolledCopy.replay ports 1 0 sender short capture = some [1, 2, 2] ∧
    PolledCopy.replay ports 1 0 sender short (capture ++ [ready, send 62]) = none ∧
    PolledCopy.replay ports 1 0 sender short [ready, send 8] = none := by decide +kernel

-- Neither a busy poll nor the final ready poll requires a third mapping.
example : PolledCopy.replay ports 1 0 { sender with permit := fun _ b => b < 62 }
    short capture = some [1, 2, 2] ∧
    PolledCopy.replay ports 1 0 { sender with permit := fun _ b => b < 61 }
      short capture = none := by decide +kernel

def denied := UserCopy.run ⟨q.src, { q.dst with permit := fun _ _ => false }⟩ ram 2
example : denied.done = 0 ∧ denied.fault = some 60 ∧
    PolledCopy.replay ports 1 0 sender denied [] = some [] ∧
    PolledCopy.replay ports 1 0 sender denied [busy] = none := by decide +kernel

-- The copy completes, but the capture ends after one byte and a busy poll.
def mapped : PolledOutput.Config := ⟨.mmio 10 11, 4⟩
def segment : Trace :=
  [.vis (.mmioRead 1 3 11 1 4), .vis (.mmioWrite 1 3 10 1 7), .vis (.mmioRead 1 3 11 1 0)]
example : (UserCopy.run q ram 2).fault = none ∧
    PolledCopy.replay mapped 1 3 sender (UserCopy.run q ram 2) segment = some [4, 0] ∧
    PolledCopy.replay mapped 1 2 sender (UserCopy.run q ram 2) segment = none := by decide +kernel

theorem safe : UserCopy.Safe q 3 := by
  have distinct : ∀ j < 3, ∀ i < j,
      q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
  refine ⟨by decide, by decide, fun i j d lt hj h => ?_⟩
  rw [← h]
  exact distinct j hj i lt

-- Instantiate both executions at the source fault, with a shared RAM image.
example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (z : DMA.State p ports.bank.spec) (same : z.memory = short.ram) (empty : z.bus 0 = []) :
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := short.ram } ∧
      path.length = 4) ∧
    ∃ t, Steps (DMA.machine p ports.bank.spec) z capture t ∧ t.bus 0 = [] ∧ t.memory = short.ram := by
  have alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst short.done := by
    refine ⟨by decide +kernel, fun j hj b hit => ⟨?_, rfl⟩⟩
    have agree : ∀ k < short.done,
        (MMU.translate sender.table sender.cache ⟨(sender.base+k).toUInt64⟩).1 =
          q.dst.resolve k := by decide +kernel
    exact (agree j hj).trans hit
  have runs := PolledCopy.execute ports 1 0 sender (by decide +kernel) s safe
    (by rw [start]; exact alias) (tr := capture) (vs := [1, 2, 2])
    (by rw [start]; decide +kernel) z (by rw [start]; exact same) empty
  rw [start] at runs
  exact ⟨runs.2.1, runs.2.2.2⟩

end PolledCopyTest
