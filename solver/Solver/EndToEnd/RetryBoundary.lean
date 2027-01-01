import Solver.EndToEnd.PostedRetry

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
