import Solver.EndToEnd.CopyReplay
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
  obtain ⟨bs, src, len, eq⟩ := CopyOut.payload sender (checkChunks c i d) ok alias
  rw [PostedCopy.check, eq, checkChunks_eq, cut] at accepted
  obtain ⟨mid, left, right⟩ := split_feed c i d accepted
  obtain ⟨before, u, prefixRun, mem, state⟩ := feed_execute c i d valid left z empty
  obtain ⟨after, t, suffixRun, keep, drained⟩ := resume c i d valid right u state
  exact ⟨ok, UserCopy.physical s i q n safe, bs, mid, u, t, src, len, left, before, after,
    prefixRun, mem.trans same, state, right, suffixRun, keep.trans (mem.trans same), drained⟩

end Solver.EndToEnd.PostedSplit

/-! Each attempt finishes at a polling boundary. A retry only receives
the remaining payload, with no pending write or completion to inherit. -/
namespace Solver.EndToEnd.PostedRetry
open Solver.Core Solver.Machine PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Chunks may cut anywhere within an attempt. Each attempt must finish. -/
def retry (bs : List UInt8) (attempts : List (List Trace)) : Option (List UInt8) :=
  attempts.foldlM (PostedOutput.Stream.checkChunks c i d) bs

/-- Read the completed copy once. Later attempts consume its unsent suffix. -/
abbrev check := CopyOut.withPayload (retry c i d)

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
  unfold check CopyOut.withPayload at accepted
  unfold PostedCopy.check CopyOut.withPayload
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
  obtain ⟨bs, src, len, eq⟩ := CopyOut.payload sender (retry c i d) ok alias
  rw [check, eq] at accepted
  obtain ⟨split, t, drained, path, clear, mem, bank⟩ :=
    runs c i d valid accepted z empty
  subst bs
  rw [List.length_append] at len
  exact ⟨ok, UserCopy.physical s i q n safe, src, len, t, drained, path, clear, mem.trans same, bank⟩

end Solver.EndToEnd.PostedRetry

/-! Recover independently drained attempts from a checked posted capture. -/
namespace Solver.EndToEnd.RetryBoundary
open Solver.Core Solver.Machine Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

variable (c : Config)

/-- On a checked capture only a busy poll or a completed write permits
a restart. An empty attempt preserves the current polling state. -/
def canStop (tr : Trace) : Bool :=
  match tr.getLast? with
  | none | some .tau => true
  | some l => (sample l).any fun v => !c.ready v

def boundaries (attempts : List (List Trace)) : Bool :=
  attempts.all fun chunks => canStop c chunks.flatten

variable (i : CpuId) (d : DeviceId)

/-- A completion always releases a polling cursor. The extra invariant
excludes a cursor that owes both a write and a completion. -/
private theorem phase {bs : List UInt8} {tr : Trace} {q : Cursor}
    (hit : feed c i d { requests := .polling bs } tr = some q) :
    canStop c tr = (finish q).isSome ∧
      (q.awaitingCompletion = true → q.requests = .polling q.unsent) := by
  rw [← List.reverse_reverse tr] at hit ⊢
  generalize tr.reverse = xs at hit ⊢
  induction xs generalizing q with
  | nil =>
    cases hit
    exact ⟨rfl, by simp⟩
  | cons l xs ih =>
    rw [List.reverse_cons, feed_append] at hit
    obtain ⟨⟨req, due⟩, prior, last⟩ := Option.bind_eq_some_iff.mp hit
    simp only [canStop, List.reverse_cons, List.getLast?_concat]
    simp [feed] at last
    cases due with
    | true =>
      have polling := (ih prior).2 rfl
      cases req with
      | pending => contradiction
      | polling =>
        cases l <;> simp [step] at last
        subst q
        exact ⟨rfl, by simp⟩
    | false =>
      cases l with
      | tau => simp [step] at last
      | vis e =>
        cases req with
        | pending b bs =>
          simp [step, PolledOutput.Stream.step] at last
          obtain ⟨rfl, rfl⟩ := last
          have noSample : sample (.vis ((send c b).event i d)) = none := by
            rcases c with ⟨_ | _, _⟩ <;> rfl
          simp [noSample, output_send, finish, Cursor.unsent]
        | polling bs =>
          cases bs with
          | nil => simp [step, PolledOutput.Stream.step] at last
          | cons b bs =>
            cases status : sample (.vis e) with
            | none => simp [step, PolledOutput.Stream.step, status] at last
            | some v =>
              simp [step, PolledOutput.Stream.step, status] at last
              obtain ⟨rfl, rfl⟩ := last
              cases h : c.ready v <;>
                simp [sample_poll, output_poll, h, finish, PolledOutput.Stream.finish]

/-- For any chunking, checking all attempts is equivalent to checking the
flat trace once and inspecting the final label of each nonempty attempt. -/
theorem retry_eq (bs : List UInt8) (attempts : List (List Trace)) :
    PostedRetry.retry c i d bs attempts =
      if boundaries c attempts then check c i d bs attempts.flatten.flatten else none := by
  induction attempts generalizing bs with
  | nil => rfl
  | cons chunks more ih =>
    rw [PostedRetry.retry, List.foldlM_cons]
    change (checkChunks c i d bs chunks).bind (fun mid => PostedRetry.retry c i d mid more) = _
    simp only [ih, checkChunks_eq, check, List.flatten_cons, List.flatten_append,
      feed_append, boundaries, List.all_cons]
    cases hit : feed c i d { requests := .polling bs } chunks.flatten with
    | none => simp
    | some q =>
      rw [(phase c i d hit).1]
      rcases q with ⟨req, due⟩
      cases due <;> cases req <;> simp [finish, PolledOutput.Stream.finish]

/-- A failed translation still rejects every partition, even one containing
only empty attempts. For readable payloads the suffix is unchanged. -/
theorem check_iff (sender : UserCopy.Window) (r : UserCopy.Result)
    (attempts : List (List Trace)) (rest : List UInt8) :
    PostedRetry.check c i d sender r attempts = some rest ↔
      PostedCopy.check c i d sender r attempts.flatten = some rest ∧
      boundaries c attempts = true := by
  unfold PostedRetry.check PostedCopy.check CopyOut.withPayload
  cases TranslatedPort.buffer sender.table sender.permit r.ram sender.cache sender.base r.done with
  | none => simp
  | some bs =>
    cases h : boundaries c attempts <;> simp [retry_eq, h, checkChunks_eq]

/-- Partition a previously checked capture, even across the original chunk
edges. Each attempt drains on the same execution of the original labels. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n) (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {chunks : List Trace} {rest : List UInt8}
    (flat : PostedCopy.check c i d sender (UserCopy.run q s.memory n) chunks = some rest)
    {attempts : List (List Trace)} (partition : attempts.flatten.flatten = chunks.flatten)
    (cuts : boundaries c attempts = true)
    (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let seen := observe c i d chunks.flatten
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    ∃ t, PostedRetry.Drained c i d z attempts t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z chunks.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) := by
  have accepted := (check_iff c i d sender (UserCopy.run q s.memory n) attempts rest).mpr
    ⟨by simpa only [PostedCopy.check, CopyOut.withPayload, checkChunks_eq, partition] using flat,
      cuts⟩
  obtain ⟨_, _, src, _, run⟩ :=
    PostedRetry.execute c i d valid s safe sender alias accepted z same empty
  rw [partition] at src run
  exact ⟨src, run⟩

end Solver.EndToEnd.RetryBoundary
