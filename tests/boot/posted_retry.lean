import Solver.EndToEnd.PolledRoundtrip

namespace PostedRetryTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8
def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Destination denial leaves a stale fourth byte visible through the sender.
def q : UserCopy.Request :=
  ⟨window 21, { window 70 with permit := fun v _ => v < 73 }⟩
def short := UserCopy.run q ram 4
def sender := window 70

def cfg : Config := ⟨.mmio 13 14, 2⟩
def ready : Label := .vis (.mmioRead 1 3 14 1 2)
def busy : Label := .vis (.mmioRead 1 3 14 1 0)
def sendByte (b : UInt64) : Label := .vis (.mmioWrite 1 3 13 1 b)
def attempt (b : UInt64) : List Trace := [[ready], [sendByte b], [.tau]]
def attempts := [attempt 21, [[busy]], attempt 22]

example : short.done = 3 ∧ short.fault = some 73 ∧ short.ram 73 = 73 ∧
    PostedRetry.check cfg 1 3 sender short [] = some [21, 22, 23] ∧
    PostedRetry.check cfg 1 3 sender short attempts = some [23] ∧
    PostedRetry.check cfg 1 3 sender short (attempts ++ [attempt 23]) = some [] ∧
    PostedRetry.check cfg 1 3 sender short (attempts ++ [attempt 23, attempt 73]) = none ∧
    PostedRetry.check cfg 1 3 sender short [attempt 21, attempt 21] = none := by decide +kernel

-- The same three chunks can finish one attempt, but neither internal
-- boundary is a valid point to start a fresh attempt.
example : PostedCopy.check cfg 1 3 sender short (attempt 21) = some [22, 23] ∧
    PostedRetry.check cfg 1 3 sender short [[[ready]], [[sendByte 21], [.tau]]] = none ∧
    PostedRetry.check cfg 1 3 sender short [[[ready], [sendByte 21]], [[.tau]]] = none := by
  decide +kernel

-- A busy attempt leaves the committed bank unchanged. The final write
-- continues from that bank, with one copied byte still outstanding.
example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (z : DMA.State p (cfg.registerBank true).spec) (same : z.memory = short.ram)
    (empty : z.bus 3 = []) :
    ∃ u v t, Steps (DMA.machine p (cfg.registerBank true).spec) z (attempt 21).flatten u ∧
      u.bus 3 = [] ∧ u.devices 3 = applyByte cfg (z.devices 3) 21 ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) u [busy] v ∧
      v.bus 3 = [] ∧ v.devices 3 = u.devices 3 ∧
      Steps (DMA.machine p (cfg.registerBank true).spec) v (attempt 22).flatten t ∧
      t.bus 3 = [] ∧ t.memory = short.ram ∧ t.devices 3 = applyByte cfg (v.devices 3) 22 := by
  have safe : UserCopy.Safe q 4 := by
    have apart : ∀ j < 4, ∀ i < j,
        q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
    refine ⟨by decide, by decide, fun i j d lt hj hit => ?_⟩
    rw [← hit]
    exact apart j hj i lt
  have alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst short.done := by
    have agree : ∀ j < short.done,
        (MMU.translate sender.table sender.cache ⟨(sender.base+j).toUInt64⟩).1 =
          q.dst.resolve j := by decide +kernel
    exact ⟨by decide +kernel, fun j hj _ hit => ⟨(agree j hj).trans hit, rfl⟩⟩
  obtain ⟨_, _, _, _, t, drained, _, clear, mem, _⟩ :=
    PostedRetry.execute cfg 1 3 (by decide +kernel) s safe sender
      (by rw [start]; exact alias) (attempts := attempts) (rest := [23])
      (by rw [start]; decide +kernel) z (by rw [start]; exact same) empty
  rw [start] at mem
  simp only [attempts, PostedRetry.Drained] at drained
  obtain ⟨u, first, a, _, one, v, poll, b, _, keep, w, last, _, _, two, rfl⟩ := drained
  exact ⟨u, v, t, first, a, one, poll, b, keep, last, clear, mem, two⟩

end PostedRetryTest
