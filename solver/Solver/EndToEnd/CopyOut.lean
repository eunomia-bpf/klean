import Solver.EndToEnd.UserCopy
import Solver.EndToEnd.TranslatedBlock
import Solver.Machine.Device.PostedStream

/-! A buffer copied from a source window and then sent byte by byte to a port.
The copy and the port exchanges run in separate machines which are linked by
equal physical memory. Control transfer between the two sites, the system call
entry and return, and concurrent interference are outside this result. -/
namespace Solver.EndToEnd.CopyOut
open Solver.Core Solver.Machine Solver.Machine.Image Solver.Binary.Artifact
open Solver.Machine.Arch.X86.PortIO
open Solver.Certificate.LinkedPort (System)
open TranslatedPort (byteOut cache output Live Sink Calls buffer sample)

/-- The bytes of the source window, through its effective translations. -/
def source (q : UserCopy.Request) (m : PhysicalMemory) (n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun j => (q.src.resolve j).map m

/-- The sender reads at `a` the physical bytes which the copy wrote. Its
tables, cache and access policy may differ from those of the copy. -/
def Alias (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool) (c : Machine.Tlb) (a : Nat)
    (w : UserCopy.Window) (n : Nat) : Prop :=
  a + n ≤ 2^64 ∧ ∀ j < n, ∀ b, w.resolve j = some b →
    (MMU.translate pt c ⟨(a+j).toUInt64⟩).1 = some b ∧ allow (a+j).toUInt64 b = true

private theorem mapM_congr {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem mapM_total {α β : Type} {f : α → Option β} {l : List α}
    (h : ∀ x ∈ l, (f x).isSome) : ∃ ys, l.mapM f = some ys ∧ ys.length = l.length := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys, len⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys], by simp [len]⟩

/-- A successful iteration witnesses a readable source byte, including
when the copy stops early. No sender translation is needed here. -/
theorem completed_prefix {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}
    (ok : UserCopy.Exact q m n r) :
    ∃ bs, source q m r.done = some bs ∧ bs.length = r.done := by
  obtain ⟨bs, read, size⟩ := mapM_total (l := List.range r.done)
    (f := fun j => (q.src.resolve j).map m) fun j hj => by
      obtain ⟨_, _, hit, _⟩ := ok.copied j (List.mem_range.mp hj)
      simp [hit]
  exact ⟨bs, read, size.trans (List.length_range ..)⟩

/-- Even on a fault, a sender aliasing just the completed part reads the
original source prefix. No mapping for the denied byte is required. -/
theorem buffered_prefix {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}
    (ok : UserCopy.Exact q m n r)
    {pt : PageTable} {allow : VirtAddr → PhysAddr → Bool} {c : Machine.Tlb} {a : Nat}
    (alias : Alias pt allow c a q.dst r.done) :
    buffer pt allow r.ram c a r.done = source q m r.done := by
  refine mapM_congr fun j hj => ?_
  have lt := List.mem_range.mp hj
  obtain ⟨u, v, hu, hv, byte⟩ := ok.copied j lt
  obtain ⟨hit, permit⟩ := alias.2 j lt v hv
  have small : a + j < 2^64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt a) alias.1
  simp only [sample, hit, permit, hu, Option.map_some]
  simp [small, byte, guard]

/-- A complete copy makes the sender's buffer equal to the original source. -/
theorem buffered {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}
    (ok : UserCopy.Exact q m n r)
    (mapped : ∀ j < n, (q.src.resolve j).isSome ∧ (q.dst.resolve j).isSome)
    {pt : PageTable} {allow : VirtAddr → PhysAddr → Bool} {c : Machine.Tlb} {a : Nat}
    (alias : Alias pt allow c a q.dst n) :
    buffer pt allow r.ram c a n = source q m n := by
  have done := (ok.complete mapped).2
  rw [← done] at alias ⊢
  exact buffered_prefix ok alias

/-- For a loaded image `m`: a copy which avoids the checked instructions and
the exception record completes, and the port then observes exactly the source
bytes of the memory before the copy, in order. -/
def Certified (site : UserCopy.Site) (pc pa : Nat) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : Memory.State p .sc) (i : CpuId) (q : UserCopy.Request) (n : Nat),
    s.memory = m → n < 2^64 → UserCopy.Safe q n →
    (∀ j < n, (q.src.resolve j).isSome ∧ (q.dst.resolve j).isSome) →
    UserCopy.Protected q n site.text 2 → UserCopy.Protected q n site.record 12 →
    UserCopy.Protected q n pa 1 →
    let r := UserCopy.run q m n
    ∃ bs, source q m n = some bs ∧ bs.length = n ∧
      (∃ tr, Steps (Memory.semantics p .sc) s tr { s with memory := r.ram } ∧
        tr.length = 2 * n) ∧
      ∀ (P : Platform) (z : System P) (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool)
        (cfg : DeviceConfig) (d : Nat) (port : UInt16) (a : Nat),
        z.memory = r.ram → Live pt z i pc pa → Sink cfg port →
        Alias pt allow (cache z i) a q.dst n →
        ∀ out : Trace, out.length = n →
          (Calls pt allow cfg i d pc port a z out ↔ out = bs.map (output i port))

theorem certified {site : UserCopy.Site} {pc pa : Nat} {m : PhysicalMemory}
    (copy : UserCopy.Verified site m) (small : pc < 2^64) (out : fetch m pa 1 = [0xee]) :
    Certified site pc pa m := by
  intro p s i q n mem fit safe mapped text table sender r
  obtain ⟨ok, ⟨tr, path, len⟩, _⟩ := copy p s i q n mem fit safe text table
  obtain ⟨bs, read, size⟩ := completed_prefix ok
  rw [(ok.complete mapped).2] at read size
  refine ⟨bs, read, size, ⟨tr, path, by rw [len, (ok.complete mapped).2]⟩, ?_⟩
  intro P z pt allow cfg d port a same live sink alias trace count
  have dec : Certificate.LinkedPort.decode (fetch z.memory pa 1) = some byteOut := by
    rw [same, UserCopy.preserved ok sender, out]
    rfl
  rw [TranslatedPort.stream live small dec sink, count, same, buffered ok mapped alias,
    read, Option.map_some, Option.some.injEq, eq_comm]

/-- Compose the two receipts of one ELF file. Both are read from its single
physical load image. The data of the source buffer is arbitrary. -/
theorem replay {f : File} {site : UserCopy.Site} {pc pa : Nat}
    (copy : UserCopy.Receipt f site)
    (out : TranslatedPort.Receipt f pc pa [0xee] byteOut) (small : pc < 2^64) :
    ∃ img, parse f.bytes true = some img ∧ ∀ prior, Certified site pc pa (load img prior) := by
  obtain ⟨_, _, img, _, parsed, copied⟩ := copy
  obtain ⟨_, _, img', _, parsed', sent⟩ := out
  obtain rfl : img = img' := Option.some.inj (parsed.symm.trans parsed')
  exact ⟨img, parsed, fun prior =>
    certified (copied prior).2.2.2 small (sent prior).2.1.1⟩

variable (sender : UserCopy.Window) {q : UserCopy.Request} {m : PhysicalMemory}
  {n : Nat} {r : UserCopy.Result}

/-- Read through the sender's effective translations once. Even if polling
stops early, the whole completed copy must be readable, and no more is read. -/
def withPayload {α : Type} (check : List UInt8 → α → Option (List UInt8))
    (sender : UserCopy.Window) (r : UserCopy.Result) (capture : α) : Option (List UInt8) := do
  let bs ← buffer sender.table sender.permit r.ram sender.cache sender.base r.done
  check bs capture

theorem payload {α : Type} (check : List UInt8 → α → Option (List UInt8))
    (ok : UserCopy.Exact q m n r)
    (alias : Alias sender.table sender.permit sender.cache sender.base q.dst r.done) :
    ∃ bs, source q m r.done = some bs ∧ bs.length = r.done ∧
      ∀ tr, withPayload check sender r tr = check bs tr := by
  obtain ⟨bs, src, len⟩ := completed_prefix ok
  refine ⟨bs, src, len, fun tr => ?_⟩
  rw [withPayload, buffered_prefix ok alias, src]
  rfl

end Solver.EndToEnd.CopyOut

/-! Synchronous and immediately drained posted output share the sender's
translated read of the completed copy. The handler chooses to offer this
prefix even on a fault. The copy and device runs share physical memory.
Finite captures assume neither control flow between sites nor progress. -/
namespace Solver.EndToEnd
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId) (sender : UserCopy.Window)
  {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}

namespace PolledCopy

/-- Return the recovered status samples. -/
abbrev replay := CopyOut.withPayload (PolledOutput.replay c i d)

/-- The sender sees exactly the completed bytes of the pre-copy source. -/
theorem payload (ok : UserCopy.Exact q m n r)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst r.done) :
    ∃ bs, CopyOut.source q m r.done = some bs ∧ bs.length = r.done ∧
      ∀ tr, replay c i d sender r tr = PolledOutput.replay c i d bs tr :=
  CopyOut.payload sender (PolledOutput.replay c i d) ok alias

/-- Acceptance is equivalent to generation by a status schedule over the
original source prefix. The schedule may run out before the bytes do. -/
theorem replay_iff (ok : UserCopy.Exact q m n r)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst r.done)
    (tr : Trace) :
    (∃ vs, replay c i d sender r tr = some vs) ↔
      ∃ bs vs, CopyOut.source q m r.done = some bs ∧ trace c i d vs bs = tr := by
  obtain ⟨bs, src, _, eq⟩ := payload c i d sender ok alias
  rw [eq, PolledOutput.replay_iff]
  simp [src]

/-- A successful capture gives a physical copy run and an execution of
the captured events starting with that RAM. Busy polls can shorten the
observed prefix further. The device leaves RAM unchanged. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    (safe : UserCopy.Safe q n)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {tr : Trace} {vs : List UInt8}
    (accepted : replay c i d sender (UserCopy.run q s.memory n) tr = some vs)
    (z : DMA.State p c.bank.spec) (same : z.memory = (UserCopy.run q s.memory n).ram)
    (empty : z.bus d = []) :
    let result := UserCopy.run q s.memory n
    UserCopy.Exact q s.memory n result ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := result.ram } ∧
      path.length = 2 * result.done) ∧
    (∃ bs, CopyOut.source q s.memory result.done = some bs ∧ bs.length = result.done ∧
      observe c i d tr = bs.take (vs.countP c.ready)) ∧
    ∃ t, Steps (DMA.machine p c.bank.spec) z tr t ∧ t.bus d = [] ∧ t.memory = result.ram := by
  have ok := UserCopy.exact_copy q s.memory n safe
  obtain ⟨bs, src, len, eq⟩ := payload c i d sender ok alias
  rw [eq] at accepted
  obtain ⟨out, t, steps, drained, mem⟩ := replay_execute c i d valid accepted z empty
  exact ⟨ok, UserCopy.physical s i q n safe, ⟨bs, src, len, out⟩, t, steps, drained, mem.trans same⟩

end PolledCopy

namespace PostedCopy

/-- A chunk may end between a request and its completion. Return the unsent suffix. -/
abbrev check := CopyOut.withPayload (PostedOutput.Stream.checkChunks c i d)

/-- Full replay on the pre-copy source recovers exactly the status samples
in the chunks and determines the unsent suffix. -/
theorem check_iff
    (ok : UserCopy.Exact q m n r)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst r.done)
    (chunks : List Trace) (rest : List UInt8) :
    check c i d sender r chunks = some rest ↔
      let vs := chunks.flatMap (List.filterMap sample)
      ∃ bs, CopyOut.source q m r.done = some bs ∧ bs.length = r.done ∧
        PostedOutput.replay c i d bs chunks.flatten = some vs ∧
        bs.drop (vs.countP c.ready) = rest := by
  obtain ⟨bs, src, len, eq⟩ :=
    CopyOut.payload sender (PostedOutput.Stream.checkChunks c i d) ok alias
  rw [check, eq]
  simp [PostedOutput.Stream.checkChunks_iff, src, len]

/-- The physical copy ends in the RAM used for the captured device steps.
The queue drains even when polling stops before the last copied byte. Only
observed bytes update the selected bank. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {chunks : List Trace} {rest : List UInt8}
    (accepted : check c i d sender (UserCopy.run q s.memory n) chunks = some rest)
    (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let seen := observe c i d chunks.flatten
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    ∃ t, Steps (DMA.machine p (c.registerBank true).spec) z chunks.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) := by
  have ok := UserCopy.exact_copy q s.memory n safe
  obtain ⟨bs, src, len, eq⟩ :=
    CopyOut.payload sender (PostedOutput.Stream.checkChunks c i d) ok alias
  rw [check, eq, PostedOutput.Stream.checkChunks_eq] at accepted
  obtain ⟨split, t, steps, drained, mem, bank⟩ :=
    PostedOutput.Stream.check_execute c i d valid accepted z empty
  subst bs
  rw [List.length_append] at len
  exact ⟨ok, UserCopy.physical s i q n safe, src, len, t, steps, drained, mem.trans same, bank⟩

end PostedCopy

namespace CopyReplay

/-- The visible requests must pass synchronous replay. Checking the original
schedule separately prevents erasure from hiding a missing or extra completion. -/
theorem check_iff (r : UserCopy.Result) (chunks : List Trace) (rest : List UInt8) :
    let requests := chunks.flatten.filter (· != .tau)
    let samples := chunks.flatMap (List.filterMap sample)
    PostedCopy.check c i d sender r chunks = some rest ↔
      schedule c i d true requests = chunks.flatten ∧
      ∃ bs, TranslatedPort.buffer sender.table sender.permit r.ram sender.cache
          sender.base r.done = some bs ∧
        PolledCopy.replay c i d sender r requests = some samples ∧
        bs.drop (samples.countP c.ready) = rest := by
  intro requests samples
  unfold PostedCopy.check PolledCopy.replay CopyOut.withPayload
  cases read : TranslatedPort.buffer sender.table sender.permit r.ram sender.cache
      sender.base r.done with
  | none => simp
  | some bs =>
    simp [PostedOutput.Stream.checkChunks_iff, PostedOutput.replay, requests, samples, and_assoc]

/-- One physical copy supplies both executions. When the selected banks
start equal, both runs commit the same prefix and leave the same bank,
even if a fault shortened the copy or the polls exhausted early. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {chunks : List Trace} {rest : List UInt8}
    (accepted : PostedCopy.check c i d sender (UserCopy.run q s.memory n) chunks = some rest)
    (x : DMA.State p c.bank.spec) (y : DMA.State p (c.registerBank true).spec)
    (syncMem : x.memory = (UserCopy.run q s.memory n).ram) (sameMem : y.memory = x.memory)
    (sameBank : x.devices d = y.devices d) (syncEmpty : x.bus d = []) (postedEmpty : y.bus d = []) :
    let r := UserCopy.run q s.memory n
    let requests := chunks.flatten.filter (· != .tau)
    let seen := observe c i d chunks.flatten
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    observe c i d requests = seen ∧
    ∃ u v, Steps (DMA.machine p c.bank.spec) x requests u ∧
      Steps (DMA.machine p (c.registerBank true).spec) y chunks.flatten v ∧
      u.bus d = [] ∧ v.bus d = [] ∧ u.memory = r.ram ∧ v.memory = r.ram ∧
      u.devices d = v.devices d ∧ v.devices d = seen.foldl (applyByte c) (y.devices d) := by
  intro r requests seen
  obtain ⟨ok, path, src, _, v, posted, drained, mem, bank⟩ :=
    PostedCopy.execute c i d sender valid s safe alias accepted y (sameMem.trans syncMem) postedEmpty
  obtain ⟨_, bs, read, replayed, _⟩ :=
    (check_iff c i d sender r chunks rest).mp accepted
  rw [PolledCopy.replay, CopyOut.withPayload, read] at replayed
  obtain ⟨_, u, sync, empty, keep, update⟩ :=
    replay_schedule c i d false valid (bs := bs) (requests := requests) replayed
      (tr := requests) rfl x syncEmpty
  have same : observe c i d requests = seen := PostedOutput.observe_filter c i d _
  rw [same, sameBank, ← bank] at update
  exact ⟨ok, path, src, same, u, v, sync, posted, empty, drained, keep.trans syncMem, mem,
    update, bank⟩

end CopyReplay
end Solver.EndToEnd
