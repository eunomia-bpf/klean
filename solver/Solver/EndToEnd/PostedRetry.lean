import Solver.EndToEnd.PostedSplit

/-! Each attempt finishes at a polling boundary. A retry only receives
the remaining payload, with no pending write or completion to inherit. -/
namespace Solver.EndToEnd.PostedRetry
open Solver.Core Solver.Machine PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Chunks may cut anywhere within an attempt. Each attempt must finish. -/
def retry (bs : List UInt8) (attempts : List (List Trace)) : Option (List UInt8) :=
  attempts.foldlM (PostedOutput.Stream.checkChunks c i d) bs

/-- Read the completed copy once. Later attempts consume its unsent suffix. -/
def check (sender : UserCopy.Window) (r : UserCopy.Result) (attempts : List (List Trace)) :
    Option (List UInt8) := do
  let bs ← TranslatedPort.buffer sender.table sender.permit r.ram sender.cache sender.base r.done
  retry c i d bs attempts

open PostedOutput.Stream in
private theorem joined {bs rest : List UInt8} {attempts : List (List Trace)}
    (accepted : retry c i d bs attempts = some rest) :
    checkChunks c i d bs attempts.flatten = some rest := by
  rw [checkChunks_eq]
  induction attempts generalizing bs with
  | nil => exact accepted
  | cons chunks more ih =>
    rw [retry, List.foldlM_cons] at accepted
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp accepted
    rw [checkChunks_eq] at first
    obtain ⟨cursor, fed, endCursor⟩ := PostedSplit.split_feed c i d
      (bs := bs) (rest := mid) (xs := chunks.flatten) (ys := []) (by rw [List.append_nil]; exact first)
    change some cursor = some _ at endCursor
    obtain rfl := Option.some.inj endCursor
    rw [List.flatten_cons, List.flatten_append, PostedOutput.Stream.check, feed_append, fed]
    exact ih later

/-- Removing attempt boundaries preserves the accepted suffix. The converse
fails if a ready poll or a posted request straddles a boundary. -/
theorem flatten {sender : UserCopy.Window} {r : UserCopy.Result} {attempts : List (List Trace)}
    {rest : List UInt8} (accepted : check c i d sender r attempts = some rest) :
    PostedCopy.check c i d sender r attempts.flatten = some rest := by
  unfold check at accepted
  unfold PostedCopy.check
  obtain ⟨bs, read, ran⟩ := Option.bind_eq_some_iff.mp accepted
  exact Option.bind_eq_some_iff.mpr ⟨bs, read, joined c i d ran⟩

/-- Every attempt starts where the preceding one finished. Record the
actual DMA steps and the committed bytes at each drained boundary. -/
def Drained {p : Platform} (z : DMA.State p (c.registerBank true).spec) :
    List (List Trace) → DMA.State p (c.registerBank true).spec → Prop
  | [], t => t = z
  | chunks :: more, t => ∃ u,
      Steps (DMA.machine p (c.registerBank true).spec) z chunks.flatten u ∧
      u.bus d = [] ∧ u.memory = z.memory ∧
      u.devices d = (observe c i d chunks.flatten).foldl (applyByte c) (z.devices d) ∧
      Drained u more t

private theorem runs {p : Platform} (valid : c.valid = true)
    {bs rest : List UInt8} {attempts : List (List Trace)}
    (accepted : retry c i d bs attempts = some rest)
    (z : DMA.State p (c.registerBank true).spec) (empty : z.bus d = []) :
    let tr := attempts.flatten.flatten
    observe c i d tr ++ rest = bs ∧
    ∃ t, Drained c i d z attempts t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z tr t ∧
      t.bus d = [] ∧ t.memory = z.memory ∧
      t.devices d = (observe c i d tr).foldl (applyByte c) (z.devices d) := by
  induction attempts generalizing bs z with
  | nil =>
    change some bs = some rest at accepted
    obtain rfl := Option.some.inj accepted
    exact ⟨rfl, z, rfl, .refl _, empty, rfl, rfl⟩
  | cons chunks more ih =>
    rw [retry, List.foldlM_cons] at accepted
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp accepted
    rw [PostedOutput.Stream.checkChunks_eq] at first
    obtain ⟨split, u, steps, clear, mem, bank⟩ :=
      PostedOutput.Stream.check_execute c i d valid first z empty
    obtain ⟨tail, t, drained, path, done, keep, final⟩ := ih later u clear
    simp only [List.flatten_cons, List.flatten_append, observe, List.filterMap_append,
      List.append_assoc]
    exact ⟨by rw [← split, ← tail]; rfl, t, ⟨u, steps, clear, mem, bank, drained⟩,
      steps.trans path, done, keep.trans mem, by rw [final, bank]; exact List.foldl_append.symm⟩

/-- A single physical copy supplies every attempt, even after a fault.
Only completed writes count toward the prefix. The finite capture need
not exhaust the payload or establish progress beyond the device bank. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {attempts : List (List Trace)} {rest : List UInt8}
    (accepted : check c i d sender (UserCopy.run q s.memory n) attempts = some rest)
    (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let tr := attempts.flatten.flatten
    let seen := observe c i d tr
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    ∃ t, Drained c i d z attempts t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z tr t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) := by
  have ok := UserCopy.exact_copy q s.memory n safe
  obtain ⟨bs, src, len, _⟩ :=
    (PostedCopy.check_iff c i d sender ok alias attempts.flatten rest).mp (flatten c i d accepted)
  rw [check, CopyOut.buffered_prefix ok alias, src] at accepted
  obtain ⟨split, t, drained, path, clear, mem, bank⟩ :=
    runs c i d valid (bs := bs) (attempts := attempts) (rest := rest) accepted z empty
  subst bs
  rw [List.length_append] at len
  exact ⟨ok, UserCopy.physical s i q n safe, src, len, t, drained, path, clear, mem.trans same, bank⟩

end Solver.EndToEnd.PostedRetry
