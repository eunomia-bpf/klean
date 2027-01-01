import Solver.EndToEnd.PostedCopy

namespace PostedCopyTest
open Solver.Core Solver.Machine Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- The destination denies byte three. The sender can still read its stale value.
def q : UserCopy.Request :=
  ⟨window 17, { window 40 with permit := fun v _ => v < 42 }⟩
def short := UserCopy.run q ram 3
def sender : UserCopy.Window := { window 140 with table := fun v => some (v.addr - 100) }
def ports : PolledOutput.Config := ⟨.pio 5 6, 2⟩
def busy : Label := .vis (.portIn 1 6 1 0)
def ready : Label := .vis (.portIn 1 6 1 2)
def send (b : UInt64) : Label := .vis (.portOut 1 5 1 b)
def chunks : List Trace := [[busy, ready], [send 17], [], [.tau, busy]]
def both := chunks ++ [[ready, send 18], [.tau]]

example : short.done = 2 ∧ short.fault = some 42 ∧ short.ram 42 = 42 ∧
    PostedCopy.check ports 1 0 sender short chunks = some [18] ∧
    PostedCopy.check ports 1 0 sender short both = some [] ∧
    PostedCopy.check ports 1 0 sender short (both ++ [[ready, send 42, .tau]]) = none ∧
    PostedCopy.check ports 1 0 sender short (chunks ++ [[ready, send 18]]) = none ∧
    PostedCopy.check ports 1 0 sender short [[ready, send 17], [busy, .tau]] = none := by
  decide +kernel

-- Only the copied bytes must be readable, even for an empty capture.
example : PostedCopy.check ports 1 0 { sender with permit := fun _ a => a < 42 }
      short [] = some [17, 18] ∧
    PostedCopy.check ports 1 0 { sender with permit := fun _ a => a < 41 }
      short [] = none := by decide +kernel

def mapped : PolledOutput.Config := ⟨.mmio 10 11, 4⟩
def first : List Trace :=
  [[.vis (.mmioRead 1 3 11 1 4)], [.vis (.mmioWrite 1 3 10 1 17)], [.tau]]

example : PostedCopy.check mapped 1 3 sender (UserCopy.run q ram 2) first = some [18] ∧
    PostedCopy.check mapped 1 2 sender (UserCopy.run q ram 2) first = none ∧
    PostedCopy.check mapped 1 3 sender (UserCopy.run q ram 0) [] = some [] ∧
    PostedCopy.check mapped 1 3 sender (UserCopy.run q ram 0) first = none := by decide +kernel

theorem safe : UserCopy.Safe q 3 := by
  have distinct : ∀ j < 3, ∀ i < j,
      q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
  refine ⟨by decide, by decide, fun i j d lt hj h => ?_⟩
  rw [← h]
  exact distinct j hj i lt

example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (z : DMA.State p (ports.registerBank true).spec) (same : z.memory = short.ram)
    (empty : z.bus 0 = []) :
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := short.ram } ∧
      path.length = 4) ∧
    ∃ t, Steps (DMA.machine p (ports.registerBank true).spec) z chunks.flatten t ∧
      t.bus 0 = [] ∧ t.memory = short.ram ∧
      t.devices 0 = PolledOutput.applyByte ports (z.devices 0) 17 := by
  have alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst short.done := by
    refine ⟨by decide +kernel, fun j hj b hit => ⟨?_, rfl⟩⟩
    have agree : ∀ k < short.done,
        (MMU.translate sender.table sender.cache ⟨(sender.base+k).toUInt64⟩).1 =
          q.dst.resolve k := by decide +kernel
    exact (agree j hj).trans hit
  have runs := PostedCopy.execute ports 1 0 sender (by decide +kernel) s safe
    (by rw [start]; exact alias) (chunks := chunks) (rest := [18])
    (by rw [start]; decide +kernel) z (by rw [start]; exact same) empty
  rw [start] at runs
  exact ⟨runs.2.1, runs.2.2.2.2⟩

-- A sender TLB hit differs from the walk for both copied bytes, and the
-- destination denies the following byte. The cached bytes are accepted
-- with split completion; the walk bytes and the next byte sent early are not.
def qStale : UserCopy.Request :=
  ⟨window 200, { window 300 with permit := fun v _ => v < 302 }⟩
def shortStale := UserCopy.run qStale ram 3
def senderStale : UserCopy.Window :=
  { window 300 with cache := fun k =>
      if k = ⟨300⟩ then some 900 else if k = ⟨301⟩ then some 901 else none }
def staleFirst : List Trace := [[busy, ready], [send 132]]
def staleBoth : List Trace :=
  staleFirst ++ [[.tau, busy], [ready, send 133, .tau]]

example : shortStale.done = 2 ∧ shortStale.fault = some 302 ∧
    PostedCopy.check ports 1 0 senderStale shortStale staleFirst = none ∧
    PostedCopy.check ports 1 0 senderStale shortStale (staleFirst ++ [[.tau]]) = some [133] ∧
    PostedCopy.check ports 1 0 senderStale shortStale staleBoth = some [] ∧
    PostedCopy.check ports 1 0 senderStale shortStale [[busy, ready], [send 44]] = none ∧
    PostedCopy.check ports 1 0 senderStale shortStale [[busy, ready], [send 45]] = none := by
  decide +kernel

end PostedCopyTest
