import Solver.Machine.Device.PolledStream
import Solver.Machine.Device.PostedReplay

/-! Incremental validation of posted byte output with immediate completions. -/
namespace Solver.Machine.PostedOutput.Stream
open Solver.Core PolledOutput

/-- The synchronous cursor validates requests. After a write, the next label
must complete that write, even when no payload remains. -/
structure Cursor where
  requests : PolledOutput.Stream.Cursor
  awaitingCompletion : Bool := false
  deriving DecidableEq

def finish (q : Cursor) : Option (List UInt8) :=
  if q.awaitingCompletion then none else PolledOutput.Stream.finish q.requests

variable (c : Config) (i : CpuId) (d : DeviceId)

def step (q : Cursor) (l : Label) : Option Cursor :=
  if q.awaitingCompletion then
    if l = .tau then some { requests := q.requests } else none
  else if l = .tau then none
  else
    (PolledOutput.Stream.step c i d q.requests l).map fun r =>
      ⟨r, (output c i d l).isSome⟩

def feed (q : Cursor) (chunk : Trace) : Option Cursor :=
  chunk.foldlM (step c i d) q

theorem feed_append (q : Cursor) (xs ys : Trace) :
    feed c i d q (xs ++ ys) = (feed c i d q xs).bind (fun q' => feed c i d q' ys) := by
  simp [feed, List.foldlM_append]

def check (bs : List UInt8) (tr : Trace) : Option (List UInt8) :=
  (feed c i d { requests := .polling bs } tr).bind finish

def checkChunks (bs : List UInt8) (chunks : List Trace) : Option (List UInt8) :=
  (chunks.foldlM (feed c i d) { requests := .polling bs }).bind finish

theorem checkChunks_eq (bs : List UInt8) (chunks : List Trace) :
    checkChunks c i d bs chunks = check c i d bs chunks.flatten := by
  suffices ∀ q, chunks.foldlM (feed c i d) q = feed c i d q chunks.flatten by
    simp [checkChunks, check, this]
  induction chunks with
  | nil => intro q; rfl
  | cons xs xss ih => simp [List.foldlM_cons, feed_append, ih]

/-- Every completion in a regenerated schedule follows a visible request. -/
private theorem no_initial_completion (xs ys : Trace) :
    schedule c i d true (xs.filter (· != .tau)) ≠ .tau :: ys := by
  induction xs with
  | nil => simp [schedule]
  | cons l xs ih =>
    cases l with
    | tau => simpa using ih
    | vis e => simp [schedule]; split <;> simp

/-- From any cursor, finishing validates exactly the placement of completions
and the synchronous checker on the remaining visible requests. -/
private theorem finish_iff (tr : Trace) (r : PolledOutput.Stream.Cursor) (due : Bool)
    (rest : List UInt8) :
    (feed c i d ⟨r, due⟩ tr).bind finish = some rest ↔
      (if due then [.tau] else []) ++ schedule c i d true (tr.filter (· != .tau)) = tr ∧
      (PolledOutput.Stream.feed c i d r (tr.filter (· != .tau))).bind
        PolledOutput.Stream.finish = some rest := by
  induction tr generalizing r due with
  | nil => cases due <;> simp [feed, finish, schedule, PolledOutput.Stream.feed]
  | cons l tr ih =>
    cases l with
    | tau =>
      cases due with
      | false => simp [feed, step, no_initial_completion]
      | true => simpa [feed, step] using ih r false
    | vis e =>
      cases due with
      | true => simp [feed, step]
      | false =>
        cases h : PolledOutput.Stream.step c i d r (.vis e) with
        | none => simp [feed, step, h, PolledOutput.Stream.feed]
        | some r' =>
          cases hw : (output c i d (.vis e)).isSome <;>
            simpa [feed, step, h, hw, schedule, PolledOutput.Stream.feed] using
              ih r' (output c i d (.vis e)).isSome

theorem check_iff (bs rest : List UInt8) (tr : Trace) :
    check c i d bs tr = some rest ↔
      ∃ vs, PostedOutput.replay c i d bs tr = some vs ∧ bs.drop (vs.countP c.ready) = rest := by
  unfold check
  rw [finish_iff]
  simp only [Bool.false_eq_true, ite_false, List.nil_append, PostedOutput.replay]
  rw [← PolledOutput.Stream.check]
  split
  · simp_all [PolledOutput.Stream.check_iff]
  · simp_all

/-- Full replay recovers exactly the samples projected independently from
each chunk. The streaming checker only needs to retain the unsent suffix
and the phase, even if a chunk ends in the middle of an iteration. -/
theorem checkChunks_iff (bs rest : List UInt8) (chunks : List Trace) :
    checkChunks c i d bs chunks = some rest ↔
      let vs := chunks.flatMap (List.filterMap sample)
      PostedOutput.replay c i d bs chunks.flatten = some vs ∧
        bs.drop (vs.countP c.ready) = rest := by
  rw [checkChunks_eq, check_iff]
  constructor
  · rintro ⟨vs, accepted, dropped⟩
    have samples : chunks.flatMap (List.filterMap sample) = vs := by
      have erase : (fun l : Label => if l != .tau then sample l else none) = sample := by
        funext l
        cases l <;> rfl
      simp only [PostedOutput.replay, PolledOutput.replay, List.filterMap_filter,
        erase, List.filterMap_flatten] at accepted
      split at accepted <;> try contradiction
      split at accepted <;> cases accepted
      rfl
    exact samples.symm ▸ And.intro accepted dropped
  · exact fun h => ⟨_, h⟩

/-- The exact captured labels execute on the posted bank. Even the last
observed byte has reached the bank, and the unsent payload is returned. -/
theorem check_execute {p : Platform} (ok : c.valid = true)
    {bs rest : List UInt8} {tr : Trace} (accepted : check c i d bs tr = some rest)
    (s : DMA.State p (c.registerBank true).spec) (empty : s.bus d = []) :
    observe c i d tr ++ rest = bs ∧
      ∃ t, Steps (DMA.machine p (c.registerBank true).spec) s tr t ∧
        t.bus d = [] ∧ t.memory = s.memory ∧
        t.devices d = (observe c i d tr).foldl (applyByte c) (s.devices d) := by
  obtain ⟨vs, replayed, rfl⟩ := (check_iff c i d bs rest tr).mp accepted
  obtain ⟨seen, run⟩ := PostedOutput.replay_execute c i d ok replayed s empty
  exact ⟨by rw [seen, List.take_append_drop], run⟩

end Solver.Machine.PostedOutput.Stream
