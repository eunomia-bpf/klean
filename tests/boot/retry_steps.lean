import Solver.EndToEnd.PostedRetryReturn

namespace RetryStepsTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd
open Solver.EndToEnd.RetryReplay

private def cfg : Config := ⟨.mmio 12 13, 4⟩
private def pollByte (v : UInt64) : Label := .vis (.mmioRead 1 2 13 1 v)
private def write (b : UInt64) : Label := .vis (.mmioWrite 1 2 12 1 b)
private def busy : List (List Trace) := [[], [[pollByte 2]]]
private def writes : List (List Trace) :=
  [[[pollByte 4, write 60, .tau, pollByte 5, write 61, .tau]], [[]]]
private def attempts := busy ++ writes
private def cut : Trace := [pollByte 2, pollByte 4, write 60, .tau, pollByte 5, write 61]

private def ram : PhysicalMemory := fun a => a.toUInt8
private def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩
private def q : UserCopy.Request :=
  ⟨window 60, { window 90 with permit := fun v _ => v < 93 }⟩
private def short := UserCopy.run q ram 4

private theorem accepted : PostedRetry.check cfg 1 2 q.dst short attempts = some [62] := by
  decide +kernel

-- Only the first write has completed at this cut inside the second chunk.
-- Dropping the final completion leaves the visible requests unchanged.
example : short.done = 3 ∧ short.fault = some 93 ∧
    pending cfg 1 2 cut = some 61 ∧ pending cfg 1 2 (cut ++ [.tau]) = none ∧
    requests [cut] = requests attempts.flatten ∧
    PostedRetry.check cfg 1 2 q.dst short [[cut]] = none := by decide +kernel

example : cut.length + 1 = (requests [cut]).length + 2 ∧
    pending cfg 1 2 busy.flatten.flatten = none ∧
    busy.flatten.flatten.length = (requests busy.flatten).length := by
  have prefixCount := prefix_steps cfg 1 2 accepted (xs := cut) (ys := [.tau]) rfl
  obtain ⟨clear, count⟩ := boundary_steps cfg 1 2 busy writes accepted
  exact ⟨prefixCount, clear, count⟩

-- The second byte is still in the FIFO. The first cannot be queued again.
example {p : Platform} (z : DMA.State p (cfg.registerBank true).spec) (empty : z.bus 2 = []) :
    ∃ u, Steps (DMA.machine p (cfg.registerBank true).spec) z cut u ∧
      u.bus 2 = [(cfg.dataRegister true, 61)] ∧
      cut.length + (u.bus 2).length = 5 + 2 := by
  open PostedOutput.Stream in
    have hit : feed cfg 1 2 { requests := .polling [60, 61, 62] } cut =
        some ⟨.polling [62], true⟩ := by decide +kernel
    obtain ⟨_, u, path, _, state⟩ := feed_execute cfg 1 2 (by decide +kernel) hit z empty
    obtain ⟨fifo, count⟩ := queue_at_cut cfg 1 2 hit state
    exact ⟨u, path, fifo, count⟩

-- The fourth byte faults and the third is unsent. Two extra transitions
-- therefore separate the posted execution from the synchronous one.
example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (x : DMA.State p cfg.bank.spec) (y : DMA.State p (cfg.registerBank true).spec)
    (copied : x.memory = short.ram) (same : y.memory = x.memory)
    (banks : x.devices 2 = y.devices 2) (syncEmpty : x.bus 2 = []) (postedEmpty : y.bus 2 = []) :
    attempts.flatten.flatten.length + 1 = (requests attempts.flatten).length + 3 ∧
    ∃ u v, Paired cfg 1 2 x y attempts u v ∧ u.devices 2 = v.devices 2 ∧ v.bus 2 = [] := by
  have safe : UserCopy.Safe q 4 := by
    have apart : ∀ j < 4, ∀ i < j,
        q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
    refine ⟨by decide, by decide, fun i j d lt hj hit => ?_⟩
    rw [← hit]
    exact apart j hj i lt
  have alias : CopyOut.Alias q.dst.table q.dst.permit q.dst.cache q.dst.base q.dst short.done := by
    have agree : ∀ j < short.done,
        (MMU.translate q.dst.table q.dst.cache ⟨(q.dst.base+j).toUInt64⟩).1 =
          q.dst.resolve j ∧ q.dst.permit (q.dst.va j) (q.dst.va j) = true := by decide +kernel
    exact ⟨by decide +kernel, fun j hj _ hit => ⟨(agree j hj).1.trans hit, (agree j hj).2⟩⟩
  obtain ⟨_, _, _, count, u, v, paired, _, _, _, clear, _, _, eq, _⟩ :=
    execute_steps cfg 1 2 (by decide +kernel) s safe q.dst (by rw [start]; exact alias)
      (attempts := attempts) (rest := [62]) (by rw [start]; exact accepted)
      x y (by rw [start]; exact copied) same banks syncEmpty postedEmpty
  rw [start] at count
  exact ⟨count, u, v, paired, eq, clear⟩

end RetryStepsTest
