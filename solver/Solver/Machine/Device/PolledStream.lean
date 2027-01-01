import Solver.Machine.Device.PolledReplay

/-! Incremental validation of synchronous polling captures. -/
namespace Solver.Machine.PolledOutput.Stream
open Solver.Core

/-- Keep only the unconsumed payload and the phase of the current iteration.
A ready poll commits to the next byte but does not yet consume it. -/
inductive Cursor where
  | polling (remaining : List UInt8)
  | pending (byte : UInt8) (rest : List UInt8)
  deriving DecidableEq

def finish : Cursor → Option (List UInt8)
  | .polling bs => some bs
  | .pending .. => none

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Check the complete label, including bits discarded by sample. -/
def step : Cursor → Label → Option Cursor
  | .polling [], _ => none
  | .polling (b :: bs), l => do
      let v ← sample l
      if l = .vis ((poll c v).event i d) then
        some (if c.ready v then .pending b bs else .polling (b :: bs))
      else none
  | .pending b bs, l =>
      if l = .vis ((send c b).event i d) then some (.polling bs) else none

def feed (q : Cursor) (chunk : Trace) : Option Cursor :=
  chunk.foldlM (step c i d) q

/-- A chunk may stop between a ready poll and the corresponding write. -/
theorem feed_append (q : Cursor) (xs ys : Trace) :
    feed c i d q (xs ++ ys) = (feed c i d q xs).bind (fun q' => feed c i d q' ys) := by
  simp [feed, List.foldlM_append]

/-- Reject a dangling ready poll at end of input. The result is the exact
unsent suffix, which may be nonempty for a valid partial capture. -/
def check (bs : List UInt8) (tr : Trace) : Option (List UInt8) :=
  (feed c i d (.polling bs) tr).bind finish

/-- Check a sequence of chunks without joining them or saving the samples. -/
def checkChunks (bs : List UInt8) (chunks : List Trace) : Option (List UInt8) :=
  (chunks.foldlM (feed c i d) (.polling bs)).bind finish

theorem checkChunks_eq (bs : List UInt8) (chunks : List Trace) :
    checkChunks c i d bs chunks = check c i d bs chunks.flatten := by
  suffices ∀ q, chunks.foldlM (feed c i d) q = feed c i d q chunks.flatten by
    simp [checkChunks, check, this]
  induction chunks with
  | nil => intro q; rfl
  | cons xs xss ih => simp [List.foldlM_cons, feed_append, ih]

theorem check_trace (vs bs : List UInt8) :
    check c i d bs (trace c i d vs bs) = some (bs.drop (vs.countP c.ready)) := by
  induction vs generalizing bs with
  | nil => simp [check, feed, finish, trace]
  | cons v vs ih =>
    cases bs with
    | nil => simp [check, feed, finish, trace]
    | cons b bs =>
      cases h : c.ready v <;>
        simp [check, trace, h, feed, step, sample_poll] <;>
        exact ih _

/-- Reconstruct a schedule even when induction begins inside an iteration. -/
private theorem generated {q : Cursor} {tr : Trace} {rest : List UInt8}
    (accepted : feed c i d q tr = some (.polling rest)) :
    ∃ vs, match q with
      | .polling bs => trace c i d vs bs = tr
      | .pending b bs => .vis ((send c b).event i d) :: trace c i d vs bs = tr := by
  induction tr generalizing q with
  | nil =>
    change some q = some (.polling rest) at accepted
    cases accepted
    exact ⟨[], rfl⟩
  | cons l tr ih =>
    cases q with
    | pending b bs =>
      by_cases h : l = .vis ((send c b).event i d)
      · simp [feed, step, h] at accepted
        obtain ⟨vs, eq⟩ := ih (q := .polling bs) accepted
        subst l
        exact ⟨vs, congrArg (List.cons _) eq⟩
      · simp [feed, step, h] at accepted
    | polling bs =>
      cases bs with
      | nil => simp [feed, step] at accepted
      | cons b bs =>
        cases hs : sample l with
        | none => simp [feed, step, hs] at accepted
        | some v =>
          by_cases h : l = .vis ((poll c v).event i d)
          · simp [feed, step, h, sample_poll] at accepted
            obtain ⟨vs, eq⟩ := ih
              (q := if c.ready v then .pending b bs else .polling (b :: bs)) accepted
            refine ⟨v :: vs, ?_⟩
            cases hv : c.ready v <;> simp [trace, hv, h] at eq ⊢ <;> exact eq
          · simp [feed, step, hs, h] at accepted

theorem check_iff (bs rest : List UInt8) (tr : Trace) :
    check c i d bs tr = some rest ↔
      ∃ vs, replay c i d bs tr = some vs ∧ bs.drop (vs.countP c.ready) = rest := by
  constructor
  · intro accepted
    have hit : feed c i d (.polling bs) tr = some (.polling rest) := by
      unfold check at accepted
      cases hf : feed c i d (.polling bs) tr with
      | none => simp [hf] at accepted
      | some q =>
        cases q <;> simp [hf, finish] at accepted
        rw [accepted]
    obtain ⟨vs, eq⟩ := generated c i d hit
    obtain ⟨used, replayed⟩ := (replay_iff c i d bs tr).mpr ⟨vs, eq⟩
    refine ⟨used, replayed, ?_⟩
    rw [← replay_sound c i d replayed, check_trace] at accepted
    exact Option.some.inj accepted
  · rintro ⟨vs, replayed, rfl⟩
    rw [← replay_sound c i d replayed, check_trace]

/-- Execution of the original labels on the synchronous bank. The observed
bytes followed by the returned suffix recover the entire supplied payload. -/
theorem check_execute {p : Platform} (ok : c.valid = true)
    {bs rest : List UInt8} {tr : Trace} (accepted : check c i d bs tr = some rest)
    (s : DMA.State p c.bank.spec) (empty : s.bus d = []) :
    observe c i d tr ++ rest = bs ∧
      ∃ t, Steps (DMA.machine p c.bank.spec) s tr t ∧
        t.bus d = [] ∧ t.memory = s.memory := by
  obtain ⟨vs, replayed, rfl⟩ := (check_iff c i d bs rest tr).mp accepted
  obtain ⟨seen, run⟩ := replay_execute c i d ok replayed s empty
  exact ⟨by rw [seen, List.take_append_drop], run⟩

end Solver.Machine.PolledOutput.Stream
