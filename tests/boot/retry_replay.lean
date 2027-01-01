import Solver.EndToEnd.PostedRetryReturn

namespace RetryReplayTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8
def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

def q : UserCopy.Request :=
  ⟨{ window 40 with permit := fun v _ => v < 43 }, window 80⟩
def short := UserCopy.run q ram 4

def cfg : Config := ⟨.pio 7 8, 4⟩
def ready : Label := .vis (.portIn 1 8 1 4)
def busy : Label := .vis (.portIn 1 8 1 0)
def write (b : UInt64) : Label := .vis (.portOut 1 7 1 b)
def sendOne (b : UInt64) : List Trace := [[ready], [write b], [.tau]]
def attempts := [sendOne 40, [[busy]], sendOne 41]

-- Moving the first completion across the attempt boundary changes neither
-- the flattened capture nor its visible requests, but invalidates the retry.
def late : List (List Trace) := [[[ready], [write 40]], [[.tau], [busy]], sendOne 41]

example : short.done = 3 ∧ short.fault = some 43 ∧ short.ram 83 = 83 ∧
    RetryReplay.requests attempts.flatten = [ready, write 40, busy, ready, write 41] ∧
    late.flatten = attempts.flatten ∧
    PostedRetry.check cfg 1 2 q.dst short attempts = some [42] ∧
    PostedRetry.check cfg 1 2 q.dst short late = none := by decide +kernel

-- The first update survives the busy attempt on both banks. The next
-- attempt consumes only the second byte, leaving the third unsent.
example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (x : DMA.State p cfg.bank.spec) (y : DMA.State p (cfg.registerBank true).spec)
    (copied : x.memory = short.ram) (same : y.memory = x.memory)
    (banks : x.devices 2 = y.devices 2) (syncEmpty : x.bus 2 = []) (postedEmpty : y.bus 2 = []) :
    ∃ a b u v w z,
      Steps (DMA.machine p cfg.bank.spec) x [ready, write 40] a ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) y (sendOne 40).flatten b ∧
      a.devices 2 = b.devices 2 ∧ b.devices 2 = applyByte cfg (y.devices 2) 40 ∧
      Steps (DMA.machine p cfg.bank.spec) a [busy] u ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) b [busy] v ∧
      u.devices 2 = v.devices 2 ∧ v.devices 2 = b.devices 2 ∧
      Steps (DMA.machine p cfg.bank.spec) u [ready, write 41] w ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) v (sendOne 41).flatten z ∧
      w.devices 2 = z.devices 2 ∧ z.devices 2 = applyByte cfg (v.devices 2) 41 ∧
      w.bus 2 = [] ∧ z.bus 2 = [] ∧ w.memory = short.ram ∧ z.memory = short.ram := by
  have safe : UserCopy.Safe q 4 := by
    have apart : ∀ j < 4, ∀ i < j,
        q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
    refine ⟨by decide, by decide, fun i j d lt hj hit => ?_⟩
    rw [← hit]
    exact apart j hj i lt
  have alias : CopyOut.Alias q.dst.table q.dst.permit q.dst.cache q.dst.base q.dst short.done :=
    ⟨by decide +kernel, fun _ _ _ hit => ⟨hit, rfl⟩⟩
  obtain ⟨_, _, _, _, _, w, z, paired, _, _, clear, drained, mem, keep, _, _⟩ :=
    RetryReplay.execute cfg 1 2 (by decide +kernel) s safe q.dst (by rw [start]; exact alias)
      (attempts := attempts) (rest := [42]) (by rw [start]; decide +kernel)
      x y (by rw [start]; exact copied) same banks syncEmpty postedEmpty
  rw [start] at mem keep
  simp only [attempts, RetryReplay.Paired] at paired
  obtain ⟨a, b, first, posted, _, _, _, _, _, eq, one,
    u, v, poll, read, _, _, _, _, _, agree, unchanged,
    _, _, last, sent, _, _, _, _, _, equal, two, rfl, rfl⟩ := paired
  exact ⟨a, b, u, v, w, z, first, posted, eq, one, poll, read, agree, unchanged,
    last, sent, equal, two, clear, drained, mem, keep⟩

end RetryReplayTest
