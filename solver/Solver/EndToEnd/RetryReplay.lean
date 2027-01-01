import Solver.EndToEnd.PostedRetry

/-! Compare synchronous and posted execution at each completed retry. -/
namespace Solver.EndToEnd.RetryReplay
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- An attempt's visible requests, without the posted write completions. -/
def requests (chunks : List Trace) : Trace :=
  chunks.flatten.filter (· != .tau)

/-- The two paths share attempt boundaries. Even a busy attempt has an
explicit successor on each path, and neither can reset its bank on retry. -/
def Paired {p : Platform} (x : DMA.State p c.bank.spec)
    (y : DMA.State p (c.registerBank true).spec) :
    List (List Trace) → DMA.State p c.bank.spec → DMA.State p (c.registerBank true).spec → Prop
  | [], u, v => u = x ∧ v = y
  | chunks :: more, u, v => ∃ a b,
      Steps (DMA.machine p c.bank.spec) x (requests chunks) a ∧
      Steps (DMA.machine p (c.registerBank true).spec) y chunks.flatten b ∧
      observe c i d (requests chunks) = observe c i d chunks.flatten ∧
      a.bus d = [] ∧ b.bus d = [] ∧ a.memory = x.memory ∧ b.memory = y.memory ∧
      a.devices d = b.devices d ∧
      b.devices d = (observe c i d chunks.flatten).foldl (applyByte c) (y.devices d) ∧
      Paired a b more u v

/-- Match an accepted sequence on the synchronous bank using the same
completed posted execution. Erasure happens only after checking each
attempt, so a missing completion cannot be hidden by the next retry. -/
theorem match_drained {p : Platform} (valid : c.valid = true)
    {bs rest : List UInt8} {attempts : List (List Trace)}
    (accepted : PostedRetry.retry c i d bs attempts = some rest)
    (x : DMA.State p c.bank.spec) {y v : DMA.State p (c.registerBank true).spec}
    (drained : PostedRetry.Drained c i d y attempts v)
    (empty : x.bus d = []) (banks : x.devices d = y.devices d) :
    ∃ u, Paired c i d x y attempts u v ∧
      Steps (DMA.machine p c.bank.spec) x (requests attempts.flatten) u ∧
      u.bus d = [] ∧ u.memory = x.memory ∧ u.devices d = v.devices d := by
  induction attempts generalizing bs x y with
  | nil =>
    change v = y at drained
    subst v
    exact ⟨x, ⟨rfl, rfl⟩, .refl _, empty, rfl, banks⟩
  | cons chunks more ih =>
    rw [PostedRetry.retry, List.foldlM_cons] at accepted
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, posted, clear, keep, update, tail⟩ := drained
    obtain ⟨replay, _⟩ := (PostedOutput.Stream.checkChunks_iff c i d bs mid chunks).mp first
    simp only [PostedOutput.replay] at replay
    split at replay
    case isFalse => contradiction
    have seen : observe c i d (requests chunks) = observe c i d chunks.flatten :=
      PostedOutput.observe_filter c i d _
    obtain ⟨_, a, step, done, mem, bank⟩ :=
      replay_schedule c i d false valid replay (tr := requests chunks) rfl x empty
    have equal : a.devices d = b.devices d := by rw [bank, seen, banks, update]
    obtain ⟨u, paired, path, final, ram, eq⟩ := ih later a tail done equal
    have append : requests (chunks :: more).flatten =
        requests chunks ++ requests more.flatten := by
      simp only [requests, List.flatten_cons, List.flatten_append, List.filter_append]
    rw [append]
    exact ⟨u, ⟨a, b, step, posted, seen, done, clear, mem, keep, equal, update, paired⟩,
      step.trans path, final, ram.trans mem, eq⟩

/-- One translated copy supplies both runs, including after a short copy.
The finite capture determines the committed prefix and the unsent suffix.
No progress or transmission beyond the register bank is assumed. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n) (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {attempts : List (List Trace)} {rest : List UInt8}
    (accepted : PostedRetry.check c i d sender (UserCopy.run q s.memory n) attempts = some rest)
    (x : DMA.State p c.bank.spec) (y : DMA.State p (c.registerBank true).spec)
    (copied : x.memory = (UserCopy.run q s.memory n).ram) (same : y.memory = x.memory)
    (banks : x.devices d = y.devices d) (syncEmpty : x.bus d = []) (postedEmpty : y.bus d = []) :
    let r := UserCopy.run q s.memory n
    let seen := observe c i d attempts.flatten.flatten
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    observe c i d (requests attempts.flatten) = seen ∧
    ∃ u v, Paired c i d x y attempts u v ∧
      Steps (DMA.machine p c.bank.spec) x (requests attempts.flatten) u ∧
      Steps (DMA.machine p (c.registerBank true).spec) y attempts.flatten.flatten v ∧
      u.bus d = [] ∧ v.bus d = [] ∧ u.memory = r.ram ∧ v.memory = r.ram ∧
      u.devices d = v.devices d ∧ v.devices d = seen.foldl (applyByte c) (y.devices d) := by
  obtain ⟨ok, path, src, size, v, drained, posted, clear, keep, update⟩ :=
    PostedRetry.execute c i d valid s safe sender alias accepted y (same.trans copied) postedEmpty
  obtain ⟨_, _, _, payload⟩ := CopyOut.payload sender (PostedRetry.retry c i d) ok alias
  rw [PostedRetry.check, payload] at accepted
  obtain ⟨u, paired, sync, done, mem, eq⟩ :=
    match_drained c i d valid accepted x drained syncEmpty banks
  exact ⟨ok, path, src, size, PostedOutput.observe_filter c i d _, u, v, paired,
    sync, posted, done, clear, mem.trans copied, keep, eq, update⟩

end Solver.EndToEnd.RetryReplay
