import Solver.EndToEnd.CopyReplay
import Solver.EndToEnd.WritePath
import Solver.Machine.Device.PostedPrefix

/-! Posted output attempts: split checks, independently drained retries,
return prefix bookkeeping and cut transition counts. -/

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

namespace Solver.EndToEnd.PostedRetryReturn
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Bytes observed across all completed attempts, in capture order. -/
def sent (attempts : List (List Trace)) : List UInt8 :=
  observe c i d attempts.flatten.flatten

theorem sent_append (xs ys : List (List Trace)) :
    sent c i d (xs ++ ys) = sent c i d xs ++ sent c i d ys := by
  simp only [sent, List.flatten_append, observe, List.filterMap_append]

private theorem payload {bs rest : List UInt8} {attempts : List (List Trace)}
    (accepted : PostedRetry.retry c i d bs attempts = some rest) :
    sent c i d attempts ++ rest = bs := by
  induction attempts generalizing bs with
  | nil => exact (Option.some.inj accepted).symm
  | cons chunks more ih =>
    rw [PostedRetry.retry, List.foldlM_cons] at accepted
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨replayed, dropped⟩ :=
      (PostedOutput.Stream.checkChunks_iff c i d bs mid chunks).mp first
    rw [← List.singleton_append, sent_append, List.append_assoc, ih later, ← dropped]
    simp only [sent, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← PostedOutput.replay_sound c i d replayed, PostedOutput.observed_schedule,
      List.take_append_drop]

/-- A boundary can be chosen after any number of complete attempts,
including busy attempts. Replay resumes on precisely the remaining bytes. -/
theorem split {sender : UserCopy.Window} {r : UserCopy.Result} {rest : List UInt8}
    (xs ys : List (List Trace))
    (accepted : PostedRetry.check c i d sender r (xs ++ ys) = some rest) :
    PostedRetry.check c i d sender r xs = some (sent c i d ys ++ rest) ∧
    PostedRetry.retry c i d (sent c i d ys ++ rest) ys = some rest := by
  unfold PostedRetry.check at *
  obtain ⟨bs, read, ran⟩ := Option.bind_eq_some_iff.mp accepted
  rw [PostedRetry.retry, List.foldlM_append] at ran
  obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp ran
  rw [payload c i d (bs := mid) (attempts := ys) later]
  exact ⟨Option.bind_eq_some_iff.mpr ⟨bs, read, first⟩, later⟩

/-- One faultable copy and a finite sequence of drained attempts.
The handler must restore the frame and place the cumulative completed
count in RAX. The observation stops at the device register bank. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {site : UserCopy.Site} {space : Privilege.Space} {entries : Tlb} {priv : Region}
    {b : Arch.X86.State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12)
    (sender : UserCopy.Window) (attempts : List (List Trace)) (rest : List UInt8) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    let seen := sent c i d attempts
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PostedRetry.check c i d sender r attempts = some rest →
    ∀ z : DMA.State p (c.registerBank true).spec, z.memory = r.ram → z.bus d = [] →
    UserCopy.Exact q s.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    prefixBytes space entries s.memory b r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    (∀ xs ys, attempts = xs ++ ys →
      prefixBytes space entries s.memory b (sent c i d xs).length = some (sent c i d xs) ∧
      PostedRetry.check c i d sender r xs = some (sent c i d ys ++ rest) ∧
      PostedRetry.retry c i d (sent c i d ys ++ rest) ys = some rest) ∧
    ∃ t, PostedRetry.Drained c i d z attempts t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z attempts.flatten.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) ∧
      ReturnsPrefix p i space entries priv b t.memory r.done seen rest := by
  intro q r seen alias accepted z same empty
  obtain ⟨ok, _, recover, _, bs, _, _, read, _, returned⟩ :=
    copy_return s i copy sep bounds text table
  obtain ⟨_, path, src, size, t, drained, steps, clear, mem, bank⟩ :=
    PostedRetry.execute c i d valid s (safe sep bounds) sender alias accepted z same empty
  rw [prefix_source_eq, read] at src
  obtain rfl := Option.some.inj src
  refine ⟨ok, recover, path, read, size, ?_, t, drained, steps, clear, mem, bank,
    returns_prefix mem size ok.bound returned⟩
  intro xs ys eq
  refine ⟨?_, split c i d xs ys (eq ▸ accepted)⟩
  change prefixBytes space entries s.memory b r.done = some (sent c i d attempts ++ rest) at read
  change (sent c i d attempts).length + rest.length = r.done at size
  rw [eq, sent_append, List.length_append] at size
  rw [eq, sent_append, List.append_assoc] at read
  rw [prefix_take read (by omega : (sent c i d xs).length ≤ r.done), List.take_left]
end Solver.EndToEnd.PostedRetryReturn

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

namespace Solver.EndToEnd.RetryReplay
open Solver.Core Solver.Machine PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- A cut immediately after a data write still owes its completion. -/
def pending (tr : Trace) : Option UInt8 :=
  tr.getLast?.bind (output c i d)

open PostedOutput.Stream

/-- Every visible request advances both traces. A completion advances only
the posted trace and clears exactly one outstanding write. -/
theorem feed_steps {bs : List UInt8} {tr : Trace} {q : Cursor}
    (hit : feed c i d { requests := .polling bs } tr = some q) :
    (pending c i d tr).isSome = q.awaitingCompletion ∧
    tr.length + q.awaitingCompletion.toNat =
      (tr.filter (· != .tau)).length + (observe c i d tr).length := by
  rw [← List.reverse_reverse tr] at hit ⊢
  generalize tr.reverse = ls at hit ⊢
  induction ls generalizing q with
  | nil =>
    cases hit
    exact ⟨rfl, rfl⟩
  | cons l ls ih =>
    rw [List.reverse_cons, feed_append] at hit
    obtain ⟨⟨req, due⟩, prior, last⟩ := Option.bind_eq_some_iff.mp hit
    have count := (ih prior).2
    simp [feed] at last
    simp only [List.reverse_cons, pending, List.getLast?_concat, Option.bind_some,
      List.length_append, List.filter_append, observe, List.filterMap_append]
    cases due <;> cases l <;> simp [step] at last
    · rename_i e
      obtain ⟨r, _, rfl⟩ := last
      cases hw : output c i d (.vis e) <;> simp [observe, hw] at count ⊢ <;> omega
    · have silent : output c i d .tau = none := by rcases c with ⟨_ | _, _⟩ <;> rfl
      subst q
      simp [observe] at count
      simp [silent]
      omega

/-- At a device execution cut the final event determines the exact queue,
including the value of the byte awaiting completion. -/
theorem queue_at_cut {bs : List UInt8} {tr : Trace} {q : Cursor}
    (hit : feed c i d { requests := .polling bs } tr = some q)
    {initial bank : Bank} {fifo : Bus.Queue}
    (state : AtCut c q (observe c i d tr) initial bank fifo) :
    fifo = (pending c i d tr).toList.map (fun b => (c.dataRegister true, b.toUInt64)) ∧
    tr.length + fifo.length =
      (tr.filter (· != .tau)).length + (observe c i d tr).length := by
  obtain ⟨last, count⟩ := feed_steps c i d hit
  unfold AtCut at state
  cases h : pending c i d tr with
  | none =>
    simp [← last, h] at state count
    exact ⟨state.1, by rw [state.1]; exact count⟩
  | some b =>
    simp [← last, h] at state count
    obtain ⟨committed, byte, seen, _, queue, _⟩ := state
    obtain ⟨l, tail, write⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp tail
    have eq := congrArg List.getLast? seen
    simp [observe, write] at eq
    subst byte
    exact ⟨queue, by rw [queue]; exact count⟩

variable {sender : UserCopy.Window} {r : UserCopy.Result} {rest : List UInt8}

/-- A capture may be cut inside a chunk, even just before a completion. -/
theorem prefix_steps {attempts : List (List Trace)}
    (accepted : PostedRetry.check c i d sender r attempts = some rest)
    {xs ys : Trace} (cut : attempts.flatten.flatten = xs ++ ys) :
    xs.length + (pending c i d xs).isSome.toNat =
      (xs.filter (· != .tau)).length + (observe c i d xs).length := by
  have checked := PostedRetry.flatten c i d accepted
  unfold PostedCopy.check CopyOut.withPayload at checked
  obtain ⟨bs, _, ran⟩ := Option.bind_eq_some_iff.mp checked
  rw [checkChunks_eq, cut] at ran
  obtain ⟨_, left, _⟩ := PostedSplit.split_feed c i d ran
  obtain ⟨due, count⟩ := feed_steps c i d left
  rw [due, count]

/-- Completed attempts always end with an empty queue, even if the
following attempt is empty or contains only busy polls. -/
theorem boundary_steps (xs ys : List (List Trace))
    (accepted : PostedRetry.check c i d sender r (xs ++ ys) = some rest) :
    pending c i d xs.flatten.flatten = none ∧
    xs.flatten.flatten.length =
      (requests xs.flatten).length + (observe c i d xs.flatten.flatten).length := by
  have checked := PostedRetry.flatten c i d (PostedRetryReturn.split c i d xs ys accepted).1
  unfold PostedCopy.check CopyOut.withPayload at checked
  obtain ⟨bs, _, ran⟩ := Option.bind_eq_some_iff.mp checked
  rw [checkChunks_eq, check] at ran
  obtain ⟨⟨req, due⟩, hit, done⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨last, count⟩ := feed_steps c i d hit
  cases due with
  | true => simp [finish] at done
  | false => exact ⟨by simpa using last, count⟩

/-- The paired executions differ by exactly the number of copied bytes
that were actually sent. Neither a fault nor an unsent suffix contributes
a completion. These are transition counts on the two DMA machines. -/
theorem execute_steps {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n) (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {attempts : List (List Trace)} {rest : List UInt8}
    (accepted : PostedRetry.check c i d sender (UserCopy.run q s.memory n) attempts = some rest)
    (x : DMA.State p c.bank.spec) (y : DMA.State p (c.registerBank true).spec)
    (copied : x.memory = (UserCopy.run q s.memory n).ram) (same : y.memory = x.memory)
    (banks : x.devices d = y.devices d) (syncEmpty : x.bus d = []) (postedEmpty : y.bus d = []) :
    let r := UserCopy.run q s.memory n
    let sync := requests attempts.flatten
    let posted := attempts.flatten.flatten
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (observe c i d posted ++ rest) ∧
    posted.length + rest.length = sync.length + r.done ∧
    ∃ u v, Paired c i d x y attempts u v ∧
      Steps (DMA.machine p c.bank.spec) x sync u ∧
      Steps (DMA.machine p (c.registerBank true).spec) y posted v ∧
      u.bus d = [] ∧ v.bus d = [] ∧ u.memory = r.ram ∧ v.memory = r.ram ∧
      u.devices d = v.devices d ∧
      v.devices d = (observe c i d posted).foldl (applyByte c) (y.devices d) := by
  obtain ⟨ok, path, src, size, _, runs⟩ :=
    execute c i d valid s safe sender alias accepted x y copied same banks syncEmpty postedEmpty
  have count := (boundary_steps c i d (sender := sender) (r := UserCopy.run q s.memory n)
    (rest := rest) attempts [] (by rw [List.append_nil]; exact accepted)).2
  exact ⟨ok, path, src, by rw [count, Nat.add_assoc, size], runs⟩
end Solver.EndToEnd.RetryReplay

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
