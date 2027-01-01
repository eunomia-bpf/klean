import Solver.EndToEnd.PostedCopy
import Solver.Machine.Device.PostedPrefix

/-! Replay a posted capture in two pieces, sharing the intermediate device
state. The split can fall inside a chunk, even just before a completion. -/
namespace Solver.EndToEnd.PostedSplit
open Solver.Core Solver.Machine Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Acceptance determines a cursor at every cut. Only the final cursor
has to be polling with no completion outstanding. -/
theorem split_feed {bs rest : List UInt8} {xs ys : Trace}
    (accepted : check c i d bs (xs ++ ys) = some rest) :
    ∃ mid, feed c i d { requests := .polling bs } xs = some mid ∧
      feed c i d mid ys = some { requests := .polling rest } := by
  rw [check, feed_append] at accepted
  obtain ⟨⟨req, due⟩, run, done⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨mid, left, right⟩ := Option.bind_eq_some_iff.mp run
  refine ⟨mid, left, ?_⟩
  cases due <;> cases req <;> simp [finish, PolledOutput.Stream.finish] at done
  subst rest
  exact right

/-- The sender offers the copied prefix, even when the next byte faults.
Its writes before the cut, writes after the cut and unissued tail partition
the original bytes. A queued byte counts as issued but only reaches the
bank on completion. The two runs share both RAM and the device state. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {chunks : List Trace} {rest : List UInt8}
    (accepted : PostedCopy.check c i d sender (UserCopy.run q s.memory n) chunks = some rest)
    {xs ys : Trace} (cut : chunks.flatten = xs ++ ys)
    (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let first := observe c i d xs
    let last := observe c i d ys
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    ∃ bs mid u t, CopyOut.source q s.memory r.done = some bs ∧ bs.length = r.done ∧
      feed c i d { requests := .polling bs } xs = some mid ∧
      bs = first ++ mid.unsent ∧ mid.unsent = last ++ rest ∧
      Steps (DMA.machine p (c.registerBank true).spec) z xs u ∧ u.memory = r.ram ∧
      AtCut c mid first (z.devices d) (u.devices d) (u.bus d) ∧
      feed c i d mid ys = some { requests := .polling rest } ∧
      Steps (DMA.machine p (c.registerBank true).spec) u ys t ∧ t.memory = r.ram ∧
      t.bus d = [] ∧ t.devices d = (first ++ last).foldl (applyByte c) (z.devices d) := by
  have ok := UserCopy.exact_copy q s.memory n safe
  obtain ⟨bs, src, len, replayed, dropped⟩ :=
    (PostedCopy.check_iff c i d sender ok alias chunks rest).mp accepted
  have checked := (check_iff c i d bs rest chunks.flatten).mpr ⟨_, replayed, dropped⟩
  rw [cut] at checked
  obtain ⟨mid, left, right⟩ := split_feed c i d checked
  obtain ⟨before, u, prefixRun, mem, state⟩ := feed_execute c i d valid left z empty
  obtain ⟨after, t, suffixRun, keep, drained⟩ := resume c i d valid right u state
  exact ⟨ok, UserCopy.physical s i q n safe, bs, mid, u, t, src, len, left, before, after,
    prefixRun, mem.trans same, state, right, suffixRun, keep.trans (mem.trans same), drained⟩

end Solver.EndToEnd.PostedSplit
