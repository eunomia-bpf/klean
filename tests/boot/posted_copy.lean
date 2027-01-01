import Solver.EndToEnd.CopyReplay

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

-- A source TLB hit at virtual 200 points at physical 91 while the page walk
-- would reach 190. The following source byte is denied although the
-- destination maps both bytes. The copy keeps the cached byte and faults
-- after one byte at virtual 201.
def staleSrc : UserCopy.Window :=
  ⟨200, fun v => some (v.addr - 10),
    fun v => if v.addr == 200 then some 91 else none,
    fun v _ => v == 200⟩
def staleDst : UserCopy.Window := window 220
def staleQ : UserCopy.Request := ⟨staleSrc, staleDst⟩
def stale := UserCopy.run staleQ ram 4
def staleSender : UserCopy.Window := { window 320 with table := fun v => some (v.addr - 100) }
def walkQ : UserCopy.Request := ⟨{ staleSrc with cache := fun _ => none }, staleDst⟩
def walked := UserCopy.run walkQ ram 4

example : (MMU.translate staleSrc.table staleSrc.cache ⟨200⟩).1 = some 91 ∧
    MMU.walk staleSrc.table ⟨200⟩ = some 190 ∧
    staleSrc.resolve 0 = some 91 ∧ staleSrc.resolve 1 = none ∧
    staleDst.resolve 0 = some 220 ∧ staleDst.resolve 1 = some 221 ∧
    stale.done = 1 ∧ stale.fault = some 201 ∧
    stale.ram 220 = 91 ∧ stale.ram 221 = 221 := by decide +kernel

-- The single copied byte is accepted when its completion is split from the
-- write, even though the walk byte 190 and the stale next destination
-- byte 221 are still in RAM. The cold-cache copy keeps the walk byte.
example : PostedCopy.check ports 1 0 staleSender stale
      [[busy, ready], [send 91], [.tau]] = some [] ∧
    PostedCopy.check ports 1 0 staleSender stale
      [[busy, ready, send 91, .tau]] = some [] ∧
    PostedCopy.check ports 1 0 staleSender stale
      [[busy, ready], [send 190], [.tau]] = none ∧
    PostedCopy.check ports 1 0 staleSender stale
      ([[busy, ready], [send 91], [.tau]] ++ [[ready, send 221, .tau]]) = none ∧
    PostedCopy.check ports 1 0 staleSender stale
      [[busy, ready, send 91]] = none ∧
    walked.done = 1 ∧ walked.fault = some 201 ∧ walked.ram 220 = 190 ∧
    PostedCopy.check ports 1 0 staleSender walked
      [[busy, ready, send 190, .tau]] = some [] ∧
    PostedCopy.check ports 1 0 staleSender walked
      [[busy, ready, send 91, .tau]] = none := by decide +kernel

-- The sender cache resolves the second completed byte at physical 41 while a
-- walk of its table would pick physical 99. A permission denial on only the
-- cached byte makes the sender prefix unreadable, even for a capture that
-- emits just the first byte. Restoring that permission accepts the capture.
-- A denial on an uncopied byte keeps the capture accepted.
def cachedSender : UserCopy.Window :=
  { window 140 with
    table := fun v => if v.addr == 140 then some 40 else some 99,
    cache := fun v => if v.addr == 141 then some 41 else none,
    permit := fun _ a => a != 41 }
def walkedSender : UserCopy.Window := { cachedSender with cache := fun _ => none }
def restoredSender : UserCopy.Window := { cachedSender with permit := fun _ _ => true }
def outsideSender : UserCopy.Window := { cachedSender with permit := fun _ a => a < 50 }
def resend (tr : Trace) : Trace :=
  tr.map fun l => match l with
    | .vis (.portOut i p w b) => .vis (.portOut i p w (if b == 17 then 17 else 99))
    | l => l

example : short.ram 40 = 17 ∧ short.ram 41 = 18 ∧
    (MMU.translate cachedSender.table cachedSender.cache ⟨141⟩).1 = some 41 ∧
    MMU.walk cachedSender.table ⟨141⟩ = some 99 ∧
    (MMU.translate cachedSender.table (fun _ => none) ⟨141⟩).1 = some 99 ∧
    cachedSender.resolve 0 = some 40 ∧ cachedSender.resolve 1 = none ∧
    cachedSender.resolve 2 = some 99 ∧
    walkedSender.resolve 0 = some 40 ∧ walkedSender.resolve 1 = some 99 ∧
    restoredSender.resolve 0 = some 40 ∧ restoredSender.resolve 1 = some 41 ∧
    outsideSender.resolve 0 = some 40 ∧ outsideSender.resolve 1 = some 41 ∧
    outsideSender.resolve 2 = none ∧
    PostedCopy.check ports 1 0 walkedSender short (both.map resend) = some [] ∧
    PostedCopy.check ports 1 0 cachedSender short chunks = none ∧
    PostedCopy.check ports 1 0 cachedSender short both = none ∧
    PostedCopy.check ports 1 0 cachedSender short [] = none ∧
    PostedCopy.check ports 1 0 restoredSender short chunks = some [18] ∧
    PostedCopy.check ports 1 0 restoredSender short both = some [] ∧
    PostedCopy.check ports 1 0 outsideSender short chunks = some [18] ∧
    PostedCopy.check ports 1 0 outsideSender short both = some [] := by decide +kernel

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

end PostedCopyTest
