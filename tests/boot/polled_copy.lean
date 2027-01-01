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

-- The destination mapping stops after byte 0: byte 0 lands at 60, byte 1 at
-- 61 is denied, so the copy completes one byte and faults at virtual 61.
def stopDst : UserCopy.Window := { window 60 with permit := fun v _ => v == 60 }
def stopped : UserCopy.Request := ⟨q.src, stopDst⟩
def stopRun : UserCopy.Result := UserCopy.run stopped ram 2

example : stopRun.done = 1 ∧ stopRun.fault = some 61 ∧ stopRun.ram 60 = 7 ∧
    stopRun.ram 61 = 61 := by decide +kernel

-- A cold sender walks its page table from virtual 160 to the copied byte 60.
-- The stale entry for that same virtual address is 61, the untouched denied
-- destination byte, so the sender sees a different first byte.
def coldSender : UserCopy.Window :=
  { window 160 with table := fun v => some (v.addr - 100) }
def staleFirst : UserCopy.Window :=
  { coldSender with cache := fun v => if v.addr = 160 then some 61 else none }
-- A stale entry only for the second sender byte is never consulted: the
-- sender buffer stops at the copy's completed count.
def staleSecond : UserCopy.Window :=
  { coldSender with cache := fun v => if v.addr = 161 then some 60 else none }

-- The capture matching the copied byte succeeds on the cold cache.
example : PolledCopy.replay ports 1 0 coldSender stopRun [ready, send 7] = some [2] ∧
    -- The stale hit resolves byte 0 to 61, so the matching capture fails.
    PolledCopy.replay ports 1 0 staleFirst stopRun [ready, send 7] = none ∧
    -- The stale sender accepts its own view of the byte, the cold one does not.
    PolledCopy.replay ports 1 0 staleFirst stopRun [ready, send 61] = some [2] ∧
    PolledCopy.replay ports 1 0 coldSender stopRun [ready, send 61] = none ∧
    -- Busy polls change neither the copied bytes nor the stale decision.
    PolledCopy.replay ports 1 0 coldSender stopRun [busy, ready, send 7] = some [1, 2] ∧
    PolledCopy.replay ports 1 0 staleFirst stopRun [busy, ready, send 7] = none ∧
    -- Stale entries beyond the completed count are irrelevant.
    PolledCopy.replay ports 1 0 staleSecond stopRun [ready, send 7] = some [2] := by decide +kernel

-- Captures that try to send the stale second byte after the fault are rejected:
-- the sender exposes only the single completed byte of the copy.
example : PolledCopy.replay ports 1 0 coldSender stopRun [ready, send 7, ready, send 61] = none ∧
    PolledCopy.replay ports 1 0 staleFirst stopRun [ready, send 61, ready, send 61] = none ∧
    PolledCopy.replay ports 1 0 coldSender stopRun [ready, send 7, ready, send 8] = none ∧
    PolledCopy.replay ports 1 0 staleSecond stopRun [ready, send 7, ready, send 8] = none ∧
    PolledCopy.replay ports 1 0 staleSecond stopRun [ready, send 8] = none := by decide +kernel

-- The restricted request still satisfies the copy non-overlap invariant:
-- byte 0 lands at 60, byte 1 is denied, and the source bytes stay at 7 and 8.
example : UserCopy.Safe stopped 2 := by
  refine ⟨by decide, by decide, fun i j d lt hj h => ?_⟩
  have ci : i = 0 := by omega
  have cj : j = 1 := by omega
  subst ci; subst cj
  simp [stopped, q, stopDst, window, UserCopy.Window.resolve, UserCopy.Window.va] at h
  obtain rfl := Option.some.inj h
  decide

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
