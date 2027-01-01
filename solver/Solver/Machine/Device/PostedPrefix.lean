import Solver.Machine.Device.PostedStream

/-! Device execution at a cut in a posted capture, before checking finish. -/
namespace Solver.Machine.PostedOutput.Stream
open Solver.Core PolledOutput

/-- A ready poll reserves the next byte. Only the write consumes it. -/
def Cursor.unsent (q : Cursor) : List UInt8 :=
  match q.requests with
  | .polling bs => bs
  | .pending b bs => b :: bs

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- The last observed byte may still be queued. All earlier bytes have
already reached the bank because each new poll requires a drained bus. -/
def AtCut (q : Cursor) (seen : List UInt8) (initial bank : Bank) (fifo : Bus.Queue) : Prop :=
  if q.awaitingCompletion then
    ∃ committed b, seen = committed ++ [b] ∧ q.requests = .polling q.unsent ∧
      fifo = [(c.dataRegister true, b.toUInt64)] ∧ bank = committed.foldl (applyByte c) initial
  else
    fifo = [] ∧ bank = seen.foldl (applyByte c) initial

variable {p : Platform}

/-- A checked label changes only the selected bank and queue. Expose both
updates so that other devices can retain their own in-flight writes. -/
theorem step_execute (ok : c.valid = true)
    {q r : Cursor} {l : Label} (hit : step c i d q l = some r)
    {seen : List UInt8} {initial : Bank} (s : DMA.State p (c.registerBank true).spec)
    (cut : AtCut c q seen initial (s.devices d) (s.bus d)) :
    q.unsent = observe c i d [l] ++ r.unsent ∧
    ∃ bank fifo, (DMA.machine p (c.registerBank true).spec).step s l
      { s with devices := DMA.update s.devices d bank, bus := DMA.update s.bus d fifo } ∧
      AtCut c r (seen ++ observe c i d [l]) initial bank fifo := by
  rcases q with ⟨req, due⟩
  cases due with
  | true =>
    obtain ⟨committed, b, rfl, _, queue, bank⟩ := cut
    by_cases h : l = .tau
    · subst l
      simp [step] at hit
      subst r
      have silent : output c i d .tau = none := by rcases c with ⟨_ | _, _⟩ <;> rfl
      refine ⟨by simp [observe, silent, Cursor.unsent], ?_⟩
      have flush : Bus.flush (c.registerBank true).spec (s.devices d) (s.bus d) =
          some (applyByte c (s.devices d) b, []) := by rw [queue]; rfl
      refine ⟨_, _, DMA.Step.flush s d _ _ flush, ?_⟩
      simp [AtCut, observe, silent, bank]
    · simp [step, h] at hit
  | false =>
    obtain ⟨queue, bank⟩ := cut
    by_cases h : l = .tau
    · simp [step, h] at hit
    cases req with
    | polling bs =>
      cases bs with
      | nil => simp [step, h, PolledOutput.Stream.step] at hit
      | cons b bs =>
        cases hv : sample l with
        | none => simp [step, h, PolledOutput.Stream.step, hv] at hit
        | some v =>
          by_cases pollEq : l = .vis ((poll c v).event i d)
          · subst l
            simp [step, PolledOutput.Stream.step, sample_poll, output_poll] at hit
            subst r
            refine ⟨by cases c.ready v <;> simp [Cursor.unsent, observe, output_poll], ?_⟩
            have rd : Bus.issue (c.registerBank true).spec (s.devices d) (s.bus d) (poll c v) =
                some (s.devices d, []) := by rw [queue]; exact issue_poll c true _ v
            refine ⟨_, _, DMA.Step.io s i d _ _ _ rd, ?_⟩
            simp [AtCut, observe, output_poll, bank]
          · simp [step, h, PolledOutput.Stream.step, hv, pollEq] at hit
    | pending b bs =>
      by_cases sendEq : l = .vis ((send c b).event i d)
      · subst l
        simp [step, PolledOutput.Stream.step, output_send] at hit
        subst r
        refine ⟨by simp [Cursor.unsent, observe, output_send], ?_⟩
        have wr : Bus.issue (c.registerBank true).spec (s.devices d) (s.bus d) (send c b) =
            some (s.devices d, [(c.dataRegister true, b.toUInt64)]) := by
          rw [queue]; exact issue_data c true ok _ b
        refine ⟨_, _, DMA.Step.io s i d _ _ _ wr, ?_⟩
        rw [show observe c i d [.vis ((send c b).event i d)] = [b] by simp [observe, output_send]]
        exact ⟨seen, b, rfl, rfl, rfl, bank⟩
      · simp [step, h, PolledOutput.Stream.step, sendEq] at hit

/-- Resume on the very state reached at a previous cut. A chunk can begin
with a pending write or its completion and end in either phase. -/
theorem resume (ok : c.valid = true)
    {q r : Cursor} {tr : Trace} (hit : feed c i d q tr = some r)
    {seen : List UInt8} {initial : Bank} (s : DMA.State p (c.registerBank true).spec)
    (cut : AtCut c q seen initial (s.devices d) (s.bus d)) :
    q.unsent = observe c i d tr ++ r.unsent ∧
    ∃ t, Steps (DMA.machine p (c.registerBank true).spec) s tr t ∧ t.memory = s.memory ∧
      AtCut c r (seen ++ observe c i d tr) initial (t.devices d) (t.bus d) := by
  induction tr generalizing q seen s with
  | nil =>
    change some q = some r at hit
    cases hit
    exact ⟨rfl, s, .refl _, rfl, by simpa [observe] using cut⟩
  | cons l tr ih =>
    cases one : step c i d q l with
    | none => simp [feed, one] at hit
    | some u =>
      have tail : feed c i d u tr = some r := by simpa [feed, one] using hit
      obtain ⟨first, bank, fifo, move, next⟩ := step_execute c i d ok one s cut
      let t := { s with devices := DMA.update s.devices d bank, bus := DMA.update s.bus d fifo }
      obtain ⟨rest, z, run, mem, last⟩ := ih tail t (by simpa [t, DMA.update] using next)
      have split : observe c i d (l :: tr) = observe c i d [l] ++ observe c i d tr :=
        List.filterMap_append (l := [l]) (l' := tr)
      rw [split, ← List.append_assoc seen]
      exact ⟨by rw [first, rest, List.append_assoc], z, .step move run, mem, last⟩

/-- Every accepted prefix has a concrete execution, even if finish would
reject the cursor. Observed requests and unsent bytes partition the input. -/
theorem feed_execute (ok : c.valid = true) {bs : List UInt8} {tr : Trace} {q : Cursor}
    (hit : feed c i d { requests := .polling bs } tr = some q)
    (s : DMA.State p (c.registerBank true).spec) (empty : s.bus d = []) :
    bs = observe c i d tr ++ q.unsent ∧
    ∃ t, Steps (DMA.machine p (c.registerBank true).spec) s tr t ∧ t.memory = s.memory ∧
      AtCut c q (observe c i d tr) (s.devices d) (t.devices d) (t.bus d) :=
  resume c i d ok hit (seen := []) (initial := s.devices d) s ⟨empty, rfl⟩

end Solver.Machine.PostedOutput.Stream
