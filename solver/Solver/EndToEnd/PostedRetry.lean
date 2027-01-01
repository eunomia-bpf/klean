import Solver.EndToEnd.CopyReplay
import Solver.EndToEnd.WritePath
import Solver.EndToEnd.PolledReturn
import Solver.Machine.Device.PostedPrefix

/-! Posted captures: split a trace, check each drained retry, carry the remaining
payload and completed observations across attempts, and round-trip the result. -/
namespace Solver.EndToEnd.PostedSplit
open Solver.Core Solver.Machine Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

/-! Replay a posted capture in two pieces, sharing the intermediate device
state. The split can fall inside a chunk, even just before a completion. -/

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

/-! Each attempt finishes at a polling boundary. A retry only receives
the remaining payload, with no pending write or completion to inherit. -/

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
/-! Posted attempts share a single copy. Each completed attempt leaves
the next attempt exactly the bytes still owed to the caller. -/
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

namespace Solver.EndToEnd.RetryBoundary
open Solver.Core Solver.Machine Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

/-! Recover independently drained attempts from a checked posted capture. -/

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- On a checked capture only a busy poll or a completed write permits
a restart. An empty attempt preserves the current polling state. -/
def canStop (tr : Trace) : Bool :=
  match tr.getLast? with
  | none | some .tau => true
  | some l => (sample l).any fun v => !c.ready v

def boundaries (attempts : List (List Trace)) : Bool :=
  attempts.all fun chunks => canStop c chunks.flatten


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

namespace Solver.EndToEnd.PostedRoundtrip
/-! A translated user stub, the block at LSTAR, a faultable copy, posted
output and a translated return. The handler must connect these sites,
offer the copied prefix, save the frame and report the completed writes.
The device observation ends at the register bank. -/
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu code)

/-- The translated stub determines the buffer and requested length. The
copy may fault and the device may accept fewer bytes still. The returned
count identifies exactly the observed prefix in the resumed user view. -/
theorem execute {p : Platform} {i : CpuId} {space : Privilege.Space} {priv : Region}
    {s : LinkedBlock.State p} {a : Arch.X86.State} {stub : Binary.Chunks}
    {ms : List Binary.Stub.Move} {entry : Nat}
    (start : (s.cpus i).arch = a) (user : a.mode = .user) (live : a.isa.stopped = false)
    (sce : (a.read .efer)[0] = true)
    (decoded : Binary.summarize a.isa.rip.toNat stub = some (.entry ms))
    (bound : SyscallEntry.BoundText space (tlb s i) s.memory (Binary.layout a.isa.rip.toNat stub))
    (target : _root_.X86.canonical (a.read .lstar) = true)
    (block : LinkedBlock.accept (a.read .lstar).toNat (code s i) = true)
    (maps : Maps space.kernel (tlb s i) (a.read .lstar).toNat entry (code s i).flatten.length)
    (bytes : (Image.fetch s.memory entry (code s i).flatten.length).map UInt8.toBitVec =
      (code s i).flatten)
    (m : Memory.State p .sc) (ram : m.memory = s.memory)
    {site : UserCopy.Site} (copy : UserCopy.Verified site m.memory)
    (sep : Separate space (tlb s i) priv) (dst sender : UserCopy.Window)
    (c : Config) (d : DeviceId) (valid : c.valid = true) (chunks : List Trace) (rest : List UInt8)
    (z : DMA.State p (c.registerBank true).spec) (empty : z.bus d = [])
    (cfg : Arch.X86.Config) (w : LinkedBlock.State p) (pa next : Nat) :
    let b := Binary.Stub.shuffle ms a
    let q := request space (tlb s i) b dst
    let r := UserCopy.run q m.memory (count b)
    let seen := observe c i d chunks.flatten
    CopyBounds priv b dst →
    UserCopy.Protected q (count b) site.text 2 → UserCopy.Protected q (count b) site.record 12 →
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PostedCopy.check c i d sender r chunks = some rest → z.memory = r.ram →
    w.memory = r.ram → Saved b (w.cpus i).arch →
    (cpu w i).regs.get .rax = BitVec.ofNat 64 seen.length →
    (cpu w i).stopped = false → (w.cpus i).arch.mode = .kernel →
    ((w.cpus i).arch.read .efer)[0] = true → _root_.X86.canonical (b.isa.rip + 2) = true →
    Maps space.kernel (tlb w i) (cpu w i).rip.toNat pa Isa.Syscall.Direction.leave.bytes.length →
    (Image.fetch w.memory pa Isa.Syscall.Direction.leave.bytes.length).map UInt8.toBitVec =
      Isa.Syscall.Direction.leave.bytes →
    Maps space.user (space.restrict (tlb w i)) (b.isa.rip + 2).toNat next 1 →
    Separate space (tlb w i) priv → SamePrefixMapping space (tlb s i) (tlb w i) b r.done →
    ∃ t h, Steps (SyscallEntry.stubMachine p space (tlb s i) (Binary.layout a.isa.rip.toNat stub))
        s (Binary.Stub.trace ms i a) t ∧
      (t.cpus i).arch = Arch.X86.syscall b ∧ (cpu t i).rip = a.read .lstar ∧
      request space (tlb t i) (t.cpus i).arch dst = q ∧ count (t.cpus i).arch = count b ∧
      Steps (TranslatedBlock.machine p space.kernel i) t
        (List.replicate (code s i).length .tau) h ∧ code h i = [] ∧ h.memory = m.memory ∧
      UserCopy.Exact q m.memory (count b) r ∧
      (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
      (∃ path, Steps (Memory.semantics p .sc) m path { m with memory := r.ram } ∧
        path.length = 2 * r.done) ∧
      prefixBytes space (tlb s i) s.memory b r.done = some (seen ++ rest) ∧
      seen.length + rest.length = r.done ∧
      ∃ f u, Steps (DMA.machine p (c.registerBank true).spec) z chunks.flatten f ∧
        f.bus d = [] ∧ f.memory = w.memory ∧
        f.devices d = seen.foldl (applyByte c) (z.devices d) ∧
        (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u ∧
        u.memory = f.memory ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
        ((cpu u i).regs.get .rax).toNat = seen.length ∧
        prefixBytes space (tlb u i) u.memory (u.cpus i).arch
          ((cpu u i).regs.get .rax).toNat = some seen := by
  intro b q r seen bounds text table alias accepted same exitRam saved result running kernel
    enabled canonical mapped fetched back separate mapping
  have checked : Entry space s i a stub ms entry :=
    ⟨start, user, live, sce, decoded, bound, target, block, maps, bytes⟩
  obtain ⟨t, h, steps, arch, rip, req, sizeAtTrap, run, done, shared⟩ :=
    enter_copy checked m ram dst
  obtain ⟨ok, recover, path, read, size, f, dma, drained, finalRam, bank, leave⟩ :=
    PostedReturn.execute m i copy sep bounds text table c d valid sender chunks rest
      alias accepted z same empty
  obtain ⟨u, ret, mode, pc, amount, _, visible⟩ :=
    leave cfg w (exitRam.trans finalRam.symm) saved result running kernel enabled canonical
      pa next mapped fetched back separate mapping
  refine ⟨t, h, steps, arch, rip, req, sizeAtTrap, run, done, shared, ok, recover, path, ?_, size,
    f, u, dma, drained, finalRam.trans exitRam.symm, bank, ret, ?_, mode, pc, amount, visible⟩
  · rw [← ram]
    exact read
  · rw [finalRam, ← exitRam]
    obtain ⟨_, _, _, _, _, rfl⟩ := ret
    rfl

end Solver.EndToEnd.PostedRoundtrip
