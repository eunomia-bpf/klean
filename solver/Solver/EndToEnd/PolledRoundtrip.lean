import Solver.EndToEnd.WritePath
import Solver.Machine.Device.PostedPrefix

/-! Returning the byte count after synchronous or immediately drained posted
output. The handler offers the copied prefix and supplies the result register.
Control flow between sites and delivery beyond the bank remain external. -/
namespace Solver.EndToEnd
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath

section
variable {p : Platform} (s : Memory.State p .sc) (i : CpuId)
    {site : UserCopy.Site} {space : Privilege.Space} {entries : Tlb} {priv : Region}
    {b : Arch.X86.State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12)
    (c : Config) (d : DeviceId) (valid : c.valid = true) (sender : UserCopy.Window)
include copy sep bounds text table valid

namespace PolledReturn
export PolledOutput (ready_count)

/-- The capture may stop on a busy poll or exhaust the copied bytes.
Its writes and the unsent suffix partition the original source prefix.
The device runs on copy RAM and the resumed caller reads exactly the
observed bytes using the value returned in RAX. -/
theorem execute (tr : Trace) (vs : List UInt8) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    let seen := observe c i d tr
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PolledCopy.replay c i d sender r tr = some vs →
    ∀ z : DMA.State p c.bank.spec, z.memory = r.ram → z.bus d = [] →
    UserCopy.Exact q s.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    seen.length = vs.countP c.ready ∧
    ∃ rest, prefixBytes space entries s.memory b r.done = some (seen ++ rest) ∧
      seen.length + rest.length = r.done ∧
      ∃ t, Steps (DMA.machine p c.bank.spec) z tr t ∧
        t.bus d = [] ∧ t.memory = r.ram ∧
        t.devices d = seen.foldl (applyByte c) (z.devices d) ∧
        ReturnsPrefix p i space entries priv b t.memory r.done seen rest := by
  intro q r seen alias accepted z same empty
  obtain ⟨ok, _, recover, path, bs, steps, len, read, size, returned⟩ :=
    copy_return s i copy sep bounds text table
  have buffered := CopyOut.buffered_prefix ok alias
  rw [prefix_source_eq, read] at buffered
  rw [PolledCopy.replay, CopyOut.withPayload, buffered] at accepted
  change PolledOutput.replay c i d bs tr = some vs at accepted
  obtain ⟨out, t, run, drained, mem, bank⟩ :=
    replay_schedule c i d false valid accepted (tr := tr) rfl z empty
  obtain ⟨rest, split⟩ : seen <+: bs := ⟨bs.drop (vs.countP c.ready), by rw [show seen = _ from out, List.take_append_drop]⟩
  subst bs
  rw [List.length_append] at size
  exact ⟨ok, recover, ⟨path, steps, len⟩, ready_count accepted, rest, read, size,
    t, run, drained, mem.trans same, bank, returns_prefix (mem.trans same) size ok.bound returned⟩

end PolledReturn

namespace PostedReturn
export WritePath (prefix_take)

/-- Replay the visible requests for the caller guarantee, then use the
paired executions to transport it to the posted bank at the same RAM.
The original chunks still have to pass the completion checks. -/
theorem execute (chunks : List Trace) (rest : List UInt8) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    let seen := observe c i d chunks.flatten
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PostedCopy.check c i d sender r chunks = some rest →
    ∀ z : DMA.State p (c.registerBank true).spec, z.memory = r.ram → z.bus d = [] →
    UserCopy.Exact q s.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    prefixBytes space entries s.memory b r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    ∃ t, Steps (DMA.machine p (c.registerBank true).spec) z chunks.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) ∧
      ReturnsPrefix p i space entries priv b t.memory r.done seen rest := by
  intro q r seen alias accepted z same empty
  obtain ⟨_, _, _, sync, _⟩ := (CopyReplay.check_iff c i d sender r chunks rest).mp accepted
  obtain ⟨ok, recover, path, _, tail, read, size, u, _, _, ram, _, leave⟩ :=
    PolledReturn.execute s i copy sep bounds text table c d valid sender _ _ alias sync z same empty
  obtain ⟨_, _, src, equal, _, t, _, run, _, drained, _, mem, _, bank⟩ :=
    CopyReplay.execute c i d sender valid s (safe sep bounds) alias accepted z z same rfl rfl empty empty
  rw [prefix_source_eq] at src
  rw [equal] at read size leave
  obtain rfl := List.append_cancel_left (Option.some.inj (read.symm.trans src))
  rw [ram, ← mem] at leave
  exact ⟨ok, recover, path, read, size, t, run, drained, mem, bank, leave⟩

end PostedReturn
end

/-! Synchronous PIO or MMIO output between translated syscall entry and
return. The handler still connects the sites, offers the copied bytes,
restores the frame and reports the ready count. Observation ends at the
device register bank. -/
namespace PolledRoundtrip
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu)

/-- Count ready polls recovered from the capture, including when it ends
on a busy poll. The resumed caller can read both the entire copied prefix
and, using RAX as the length, precisely the bytes sent to the device. -/
theorem execute {p : Platform} {i : CpuId} {space : Privilege.Space} {priv : Region}
    {s : LinkedBlock.State p} {a : Arch.X86.State} {stub : Binary.Chunks}
    {ms : List Binary.Stub.Move} {entry : Nat}
    (start : Entry space s i a stub ms entry)
    (m : Memory.State p .sc) (ram : m.memory = s.memory)
    {site : UserCopy.Site} (copy : UserCopy.Verified site m.memory)
    (sep : Separate space (tlb s i) priv) (dst sender : UserCopy.Window)
    (c : Config) (d : DeviceId) (valid : c.valid = true) (tr : Trace) (samples : List UInt8)
    (z : DMA.State p c.bank.spec) (empty : z.bus d = [])
    (cfg : Arch.X86.Config) (w : LinkedBlock.State p) (pa next : Nat) :
    let b := Binary.Stub.shuffle ms a
    let q := request space (tlb s i) b dst
    let r := UserCopy.run q m.memory (count b)
    let seen := observe c i d tr
    CopyBounds priv b dst →
    UserCopy.Protected q (count b) site.text 2 → UserCopy.Protected q (count b) site.record 12 →
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PolledCopy.replay c i d sender r tr = some samples → z.memory = r.ram →
    w.memory = r.ram → Saved b (w.cpus i).arch →
    (cpu w i).regs.get .rax = BitVec.ofNat 64 (samples.countP c.ready) →
    (cpu w i).stopped = false → (w.cpus i).arch.mode = .kernel →
    ((w.cpus i).arch.read .efer)[0] = true → _root_.X86.canonical (b.isa.rip + 2) = true →
    Maps space.kernel (tlb w i) (cpu w i).rip.toNat pa Isa.Syscall.Direction.leave.bytes.length →
    (Image.fetch w.memory pa Isa.Syscall.Direction.leave.bytes.length).map UInt8.toBitVec =
      Isa.Syscall.Direction.leave.bytes →
    Maps space.user (space.restrict (tlb w i)) (b.isa.rip + 2).toNat next 1 →
    Separate space (tlb w i) priv → SamePrefixMapping space (tlb s i) (tlb w i) b r.done →
    Entered space s i a stub ms m dst ∧
    UserCopy.Exact q m.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) m path { m with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    seen.length = samples.countP c.ready ∧
    ∃ rest, prefixBytes space (tlb s i) s.memory b r.done = some (seen ++ rest) ∧
      seen.length + rest.length = r.done ∧
      ∃ f u, Steps (DMA.machine p c.bank.spec) z tr f ∧
        f.bus d = [] ∧ f.memory = w.memory ∧
        f.devices d = seen.foldl (applyByte c) (z.devices d) ∧
        (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u ∧
        u.memory = f.memory ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
        ((cpu u i).regs.get .rax).toNat = seen.length ∧
        prefixBytes space (tlb u i) u.memory (u.cpus i).arch r.done = some (seen ++ rest) ∧
        prefixBytes space (tlb u i) u.memory (u.cpus i).arch
          ((cpu u i).regs.get .rax).toNat = some seen := by
  intro b q r seen bounds text table alias accepted same exitRam saved result running kernel
    enabled canonical mapped fetched back separate mapping
  obtain ⟨ok, recover, path, ready, rest, read, size, f, dma, drained, finalRam, bank, leave⟩ :=
    PolledReturn.execute m i copy sep bounds text table c d valid sender tr samples
      alias accepted z same empty
  rw [← ready] at result
  obtain ⟨u, ret, mode, pc, amount, full, visible⟩ :=
    leave cfg w (exitRam.trans finalRam.symm) saved result running kernel enabled canonical
      pa next mapped fetched back separate mapping
  refine ⟨enter_copy start m ram dst, ok, recover, path, ready, rest, ?_, size, f, u,
    dma, drained, finalRam.trans exitRam.symm, bank, ret, ?_, mode, pc, amount, full, visible⟩
  · rw [← ram]
    exact read
  · rw [finalRam, ← exitRam]
    obtain ⟨_, _, _, _, _, rfl⟩ := ret
    rfl

end PolledRoundtrip

/-! A translated user stub, the block at LSTAR, a faultable copy, posted
output and a translated return. The handler must connect these sites,
offer the copied prefix, save the frame and report the completed writes.
The device observation ends at the register bank. -/
namespace PostedRoundtrip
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

end PostedRoundtrip

end Solver.EndToEnd

namespace Solver.EndToEnd
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

variable (c : Config) (i : CpuId) (d : DeviceId)

/-! Replay a posted capture in two pieces, sharing the intermediate device
state. The split can fall inside a chunk, even just before a completion. -/
namespace PostedSplit
open Solver.Machine.PostedOutput.Stream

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

end PostedSplit

/-! Each attempt finishes at a polling boundary. A retry only receives
the remaining payload, with no pending write or completion to inherit. -/
namespace PostedRetry

/-- Chunks may cut anywhere within an attempt. Each attempt must finish. -/
def retry (bs : List UInt8) (attempts : List (List Trace)) : Option (List UInt8) :=
  attempts.foldlM (PostedOutput.Stream.checkChunks c i d) bs

/-- Read the completed copy once. Later attempts consume its unsent suffix. -/
abbrev check := CopyOut.withPayload (retry c i d)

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

end PostedRetry

/-! Recover independently drained attempts from a checked posted capture. -/
namespace RetryBoundary
open Solver.Machine.PostedOutput.Stream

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

end RetryBoundary

namespace PostedRetry

open PostedOutput.Stream in
private theorem joined {bs rest : List UInt8} {attempts : List (List Trace)}
    (accepted : retry c i d bs attempts = some rest) :
    checkChunks c i d bs attempts.flatten = some rest := by
  rw [RetryBoundary.retry_eq] at accepted
  split at accepted
  · rwa [checkChunks_eq]
  · contradiction

/-- Removing attempt boundaries preserves the accepted suffix. The converse
fails if a ready poll or a posted request straddles a boundary. -/
theorem flatten {sender : UserCopy.Window} {r : UserCopy.Result} {attempts : List (List Trace)}
    {rest : List UInt8} (accepted : check c i d sender r attempts = some rest) :
    PostedCopy.check c i d sender r attempts.flatten = some rest := by
  exact ((RetryBoundary.check_iff c i d sender r attempts rest).mp accepted).1

end PostedRetry

/-! Finite polling schedules for independently drained retries. A batch
offers status samples. Polling stops as soon as the payload runs out. -/
namespace PostedBudget

/-- Give each attempt the bytes left by earlier batches. -/
def attempts (bs : List UInt8) : List (List UInt8) → List (List Trace)
  | [] => []
  | vs :: more =>
    [schedule c i d true (trace c i d vs bs)] ::
      attempts (bs.drop (vs.countP c.ready)) more

/-- Attempt boundaries change neither the requests nor their completions. -/
theorem flatten (bs : List UInt8) (batches : List (List UInt8)) :
    (attempts c i d bs batches).flatten.flatten =
      schedule c i d true (trace c i d batches.flatten bs) := by
  induction batches generalizing bs with
  | nil => rfl
  | cons vs more ih =>
    simp only [attempts, List.flatten_cons, List.flatten_append, List.flatten_nil,
      List.append_nil, ih, trace_split, schedule, ite_true, List.flatMap_append]

private theorem check_batch (vs bs : List UInt8) :
    PostedOutput.Stream.checkChunks c i d bs [schedule c i d true (trace c i d vs bs)] =
      some (bs.drop (vs.countP c.ready)) := by
  rw [PostedOutput.Stream.checkChunks_eq, List.flatten_cons, List.flatten_nil, List.append_nil,
    PostedOutput.Stream.check_iff]
  simp only [PostedOutput.replay, PostedOutput.visible, ite_true]
  exact (PolledOutput.Stream.check_iff c i d _ _ _).mp
    (PolledOutput.Stream.check_trace c i d vs bs)

/-- Count offered ready samples, even if the last batch had unused samples. -/
theorem retry (bs : List UInt8) (batches : List (List UInt8)) :
    PostedRetry.retry c i d bs (attempts c i d bs batches) =
      some (bs.drop (batches.flatten.countP c.ready)) := by
  induction batches generalizing bs with
  | nil => rfl
  | cons vs more ih =>
    rw [PostedRetry.retry, attempts, List.foldlM_cons, check_batch, List.flatten_cons,
      List.countP_append, ← List.drop_drop]
    exact ih _

/-- Draining the copied payload can still fall short of the request.
Full output requires both a fault-free copy and sufficient readiness. -/
theorem complete_iff {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat}
    {r : UserCopy.Result} (ok : UserCopy.Exact q m n r)
    {bs : List UInt8} (len : bs.length = r.done) (batches : List (List UInt8)) :
    (observe c i d (attempts c i d bs batches).flatten.flatten).length = n ↔
      r.fault = none ∧ n ≤ batches.flatten.countP c.ready := by
  rw [flatten, PostedOutput.observed_schedule, List.length_take, len]
  have status := ok.status
  cases h : r.fault <;> simp [h] at status ⊢ <;> omega

/-- Construct a replay from finite poll batches without assuming a successful
capture. The device starts with the RAM left by the physical copy and drains
after each batch. This makes no claim about later external transmission. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    (batches : List (List UInt8)) (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let budget := batches.flatten.countP c.ready
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    ∃ bs, CopyOut.source q s.memory r.done = some bs ∧ bs.length = r.done ∧
      let runs := attempts c i d bs batches
      let tr := runs.flatten.flatten
      let seen := observe c i d tr
      PostedRetry.check c i d sender r runs = some (bs.drop budget) ∧
      seen = bs.take budget ∧
      (seen.length = n ↔ r.fault = none ∧ n ≤ budget) ∧
      ∃ t, PostedRetry.Drained c i d z runs t ∧
        Steps (DMA.machine p (c.registerBank true).spec) z tr t ∧
        t.bus d = [] ∧ t.memory = r.ram ∧
        t.devices d = seen.foldl (applyByte c) (z.devices d) := by
  intro r budget
  have ok := UserCopy.exact_copy q s.memory n safe
  obtain ⟨bs, src, len, eq⟩ := CopyOut.payload sender (PostedRetry.retry c i d) ok alias
  have checked : PostedRetry.check c i d sender r (attempts c i d bs batches) =
      some (bs.drop budget) := by
    rw [PostedRetry.check, eq]
    exact retry c i d bs batches
  obtain ⟨_, path, _, _, run⟩ := PostedRetry.execute c i d valid s safe sender alias checked z same empty
  exact ⟨ok, path, bs, src, len, checked, by rw [flatten, PostedOutput.observed_schedule],
    complete_iff c i d ok len batches, run⟩

/-! Pause a finite polling schedule at a drained batch boundary. -/

/-- The next batch starts with the suffix left by earlier ready polls. -/
theorem attempts_append (bs : List UInt8) (xs ys : List (List UInt8)) :
    attempts c i d bs (xs ++ ys) = attempts c i d bs xs ++
      attempts c i d (bs.drop (xs.flatten.countP c.ready)) ys := by
  induction xs generalizing bs with
  | nil => rfl
  | cons vs more ih =>
    simp only [List.cons_append, attempts, ih, List.flatten_cons, List.countP_append,
      List.drop_drop]

section
variable {p : Platform} {z t : DMA.State p (c.registerBank true).spec}

private theorem cut (xs ys : List (List Trace))
    (run : PostedRetry.Drained c i d z (xs ++ ys) t) :
    ∃ u, PostedRetry.Drained c i d z xs u ∧ PostedRetry.Drained c i d u ys t := by
  induction xs generalizing z with
  | nil => exact ⟨z, rfl, run⟩
  | cons chunks more ih =>
    rw [List.cons_append, PostedRetry.Drained] at run
    obtain ⟨v, steps, empty, ram, bank, tail⟩ := run
    obtain ⟨u, left, right⟩ := ih tail
    exact ⟨u, ⟨v, steps, empty, ram, bank, left⟩, right⟩

private theorem effects {runs : List (List Trace)}
    (run : PostedRetry.Drained c i d z runs t) (empty : z.bus d = []) :
    Steps (DMA.machine p (c.registerBank true).spec) z runs.flatten.flatten t ∧
    t.bus d = [] ∧ t.memory = z.memory ∧
    t.devices d = (observe c i d runs.flatten.flatten).foldl (applyByte c) (z.devices d) := by
  induction runs generalizing z with
  | nil =>
    rw [PostedRetry.Drained] at run
    subst t
    exact ⟨.refl _, empty, rfl, rfl⟩
  | cons chunks more ih =>
    obtain ⟨v, steps, clear, ram, bank, tail⟩ := run
    obtain ⟨path, done, keep, sent⟩ := ih tail clear
    simp only [List.flatten_cons, List.flatten_append, observe, List.filterMap_append]
    exact ⟨steps.trans path, done, keep.trans ram, by rw [sent, bank]; exact List.foldl_append.symm⟩

/-- One part of the run, with its own starting payload and poll budget. -/
structure Segment (bs : List UInt8) (batches : List (List UInt8))
    (start finish : DMA.State p (c.registerBank true).spec) : Prop where
  drained : PostedRetry.Drained c i d start (attempts c i d bs batches) finish
  steps : Steps (DMA.machine p (c.registerBank true).spec) start
    (attempts c i d bs batches).flatten.flatten finish
  empty : finish.bus d = []
  memory : finish.memory = start.memory
  bank : finish.devices d =
    (bs.take (batches.flatten.countP c.ready)).foldl (applyByte c) (start.devices d)

private theorem segment {bs : List UInt8} {batches : List (List UInt8)}
    (run : PostedRetry.Drained c i d z (attempts c i d bs batches) t)
    (empty : z.bus d = []) : Segment c i d bs batches z t := by
  obtain ⟨steps, clear, ram, bank⟩ := effects c i d run empty
  rw [flatten, PostedOutput.observed_schedule] at bank
  exact ⟨run, steps, clear, ram, bank⟩

/-- Both segments share the boundary state. A saturated prefix leaves
no steps at all for the suffix, including its status reads. -/
def Resumes (bs : List UInt8) (xs ys : List (List UInt8))
    (start finish : DMA.State p (c.registerBank true).spec) : Prop :=
    let k := xs.flatten.countP c.ready
    ∃ u, Segment c i d bs xs start u ∧ Segment c i d (bs.drop k) ys u finish ∧
      (bs.length ≤ k → (attempts c i d (bs.drop k) ys).flatten.flatten = [] ∧ finish = u)

/-- Split an existing execution, retaining its final state. When the first
budget covers the payload, even busy polls in later batches disappear. -/
theorem resume (bs : List UInt8) (xs ys : List (List UInt8))
    (run : PostedRetry.Drained c i d z (attempts c i d bs (xs ++ ys)) t)
    (empty : z.bus d = []) :
    Resumes c i d bs xs ys z t := by
  unfold Resumes
  intro k
  rw [attempts_append] at run
  obtain ⟨u, left, right⟩ := cut c i d _ _ run
  have first := segment c i d left empty
  have last := segment c i d right first.empty
  refine ⟨u, first, last, fun enough => ?_⟩
  have silent : (attempts c i d (bs.drop k) ys).flatten.flatten = [] := by
    rw [flatten, List.drop_eq_nil_of_le enough]
    simp [trace, schedule]
  have steps := last.steps
  rw [silent] at steps
  cases steps
  exact ⟨silent, rfl⟩

/-- Construct one execution from the physical copy and the offered polls.
At any batch boundary the sender can resume on the exact remaining bytes
without rereading the source, even if the copy stopped on a fault. -/
theorem execute_resume (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    (batches : List (List UInt8)) (start : DMA.State p (c.registerBank true).spec)
    (same : start.memory = (UserCopy.run q s.memory n).ram) (empty : start.bus d = []) :
    let r := UserCopy.run q s.memory n
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    ∃ bs t, CopyOut.source q s.memory r.done = some bs ∧ bs.length = r.done ∧
      Segment c i d bs batches start t ∧
      ∀ xs ys, batches = xs ++ ys →
        let rest := bs.drop (xs.flatten.countP c.ready)
        PostedRetry.check c i d sender r (attempts c i d bs xs) = some rest ∧
        PostedRetry.retry c i d rest (attempts c i d rest ys) =
          some (bs.drop (batches.flatten.countP c.ready)) ∧
        Resumes c i d bs xs ys start t := by
  intro r
  obtain ⟨ok, path, bs, src, len, _, _, _, finish, run, _⟩ :=
    execute c i d valid s safe sender alias batches start same empty
  obtain ⟨payload, read, _, replay⟩ := CopyOut.payload sender (PostedRetry.retry c i d) ok alias
  have agree := Option.some.inj (read.symm.trans src)
  subst payload
  refine ⟨ok, path, bs, finish, src, len, segment c i d run empty, ?_⟩
  intro xs ys eq rest
  subst batches
  refine ⟨?_, ?_, resume c i d bs xs ys run empty⟩
  · rw [PostedRetry.check, replay, retry]
  · rw [retry, List.flatten_append, List.countP_append, ← List.drop_drop]

end

/-! Exact DMA step counts for finite posted polling schedules. -/

/-- Stop at the first poll that exhausts the payload, or at the end of the
offered samples if they cannot transfer every byte. -/
def polls : List UInt8 → Nat → Nat
  | [], _ | _, 0 => 0
  | v :: vs, n + 1 => polls vs (if c.ready v then n else n + 1) + 1

/-- A prefix covers all actual reads exactly when it contains every offered
sample or has enough ready samples to drain the payload. -/
theorem polls_le_iff (vs : List UInt8) (n k : Nat) :
    polls c vs n ≤ k ↔ vs.length ≤ k ∨ n ≤ (vs.take k).countP c.ready := by
  induction vs generalizing n k with
  | nil => simp [polls]
  | cons v vs ih =>
    cases n with
    | zero => simp [polls]
    | succ n =>
      cases k with
      | zero => simp [polls]
      | succ k =>
        cases h : c.ready v <;> simp [polls, h, ih]

/-- When the payload can drain, the poll count is the least sufficient
prefix length. This includes the empty payload. -/
theorem polls_minimal (vs : List UInt8) (n : Nat) (enough : n ≤ vs.countP c.ready) (k : Nat) :
    polls c vs n ≤ k ↔ n ≤ (vs.take k).countP c.ready := by
  rw [polls_le_iff]
  refine ⟨fun h => h.elim (fun all => ?_) id, Or.inr⟩
  rwa [List.take_of_length_le all]

/-- Even a final run of busy samples must be read if bytes remain unsent. -/
theorem polls_exhausted (vs : List UInt8) (n : Nat) (short : vs.countP c.ready < n) :
    polls c vs n = vs.length := by
  apply Nat.le_antisymm ((polls_le_iff c vs n _).mpr (.inl (Nat.le_refl _)))
  refine ((polls_le_iff c vs n _).mp (Nat.le_refl _)).resolve_right ?_
  intro enough
  rw [← List.take_append_drop (polls c vs n) vs, List.countP_append] at short
  omega

private theorem cost (vs bs : List UInt8) :
    (trace c i d vs bs).filterMap sample = vs.take (polls c vs bs.length) ∧
    (schedule c i d true (trace c i d vs bs)).length =
      polls c vs bs.length + 2 * min (vs.countP c.ready) bs.length := by
  have noRead (b : UInt8) : sample (.vis ((send c b).event i d)) = none := by
    rcases c with ⟨_ | _, _⟩ <;> rfl
  induction vs generalizing bs with
  | nil => simp [trace, polls, schedule]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace, polls, schedule]
    | cons b bs =>
      cases h : c.ready v with
      | false =>
        specialize ih (b :: bs)
        simp [trace, polls, h, sample_poll, schedule, output_poll] at ih ⊢
        exact ⟨ih.1, by omega⟩
      | true =>
        specialize ih bs
        simp [trace, polls, h, sample_poll, noRead, schedule, output_poll, output_send] at ih ⊢
        exact ⟨ih.1, by omega⟩

/-- The existing capture checker recovers exactly the polls charged to the
trace. Each emitted byte adds a request and its silent completion. -/
theorem replay_cost (bs : List UInt8) (batches : List (List UInt8)) :
    let tr := (attempts c i d bs batches).flatten.flatten
    let vs := batches.flatten
    let reads := polls c vs bs.length
    PostedOutput.replay c i d bs tr = some (vs.take reads) ∧
      tr.length = reads + 2 * min (vs.countP c.ready) bs.length := by
  intro tr vs reads
  unfold tr
  rw [flatten]
  obtain ⟨samples, steps⟩ := cost c i d vs bs
  refine ⟨?_, steps⟩
  obtain ⟨used, checked, _⟩ := PostedOutput.replay_generated c i d vs bs
  suffices used = vs.take reads from checked.trans (congrArg some this)
  simp only [PostedOutput.replay, PostedOutput.visible, ite_true, replay, samples] at checked
  split at checked
  · exact (Option.some.inj checked).symm
  · contradiction

/-- Count both physical copy steps and posted DMA steps for one execution.
A fault limits the payload to the bytes actually copied. Only the emitted
prefix incurs write and completion steps. -/
theorem execute_cost {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    (batches : List (List UInt8)) (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let vs := batches.flatten
    let reads := polls c vs r.done
    let sent := min (vs.countP c.ready) r.done
    ∃ path bs t, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done ∧
      CopyOut.source q s.memory r.done = some bs ∧ bs.length = r.done ∧
      let runs := attempts c i d bs batches
      let tr := runs.flatten.flatten
      PostedRetry.Drained c i d z runs t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z tr t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      PostedOutput.replay c i d bs tr = some (vs.take reads) ∧
      (observe c i d tr).length = sent ∧ tr.length = reads + 2 * sent := by
  intro r vs reads sent
  obtain ⟨_, ⟨path, copy, size⟩, bs, src, len, _, seen, _, t, drained, dma, clear, ram, _⟩ :=
    execute c i d valid s safe sender alias batches z same empty
  obtain ⟨checked, steps⟩ := replay_cost c i d bs batches
  rw [len] at checked steps
  exact ⟨path, bs, t, copy, size, src, len, drained, dma, clear, ram, checked,
    by rw [seen, List.length_take, len], steps⟩

/-! Recover consumed status samples from independently drained captures. -/

/-- Project candidate status bytes while retaining all attempt boundaries.
Even an empty attempt contributes one batch. -/
def recovered (runs : List (List Trace)) : List (List UInt8) :=
  runs.map fun chunks => chunks.flatMap (List.filterMap sample)

/-- Combining chunks within an attempt preserves the final cursor check. -/
private theorem regroup (bs : List UInt8) (runs : List (List Trace)) :
    PostedRetry.retry c i d bs (runs.map fun chunks => [chunks.flatten]) =
      PostedRetry.retry c i d bs runs := by
  induction runs generalizing bs with
  | nil => rfl
  | cons chunks more ih =>
    simp only [PostedRetry.retry, List.map_cons, List.foldlM_cons,
      PostedOutput.Stream.checkChunks_eq, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact congrArg (Option.bind _) (funext ih)

/-- Regenerating from the recovered polls must reproduce each attempt in
full, including the silent completions. Matching only the concatenation
would allow a request and its completion to straddle two retries. -/
theorem retry_iff (bs rest : List UInt8) (runs : List (List Trace)) :
    PostedRetry.retry c i d bs runs = some rest ↔
      attempts c i d bs (recovered runs) = runs.map (fun chunks => [chunks.flatten]) ∧
      bs.drop ((recovered runs).flatten.countP c.ready) = rest := by
  constructor
  · intro accepted
    induction runs generalizing bs with
    | nil =>
      change some bs = some rest at accepted
      exact ⟨rfl, Option.some.inj accepted⟩
    | cons chunks more ih =>
      rw [PostedRetry.retry, List.foldlM_cons] at accepted
      obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨replay, rfl⟩ :=
        (PostedOutput.Stream.checkChunks_iff c i d bs mid chunks).mp first
      obtain ⟨tail, dropped⟩ := ih _ later
      simp only [recovered, List.map_cons, attempts, PostedOutput.replay_sound c i d replay,
        List.flatten_cons, List.countP_append, ← List.drop_drop]
      exact ⟨congrArg (List.cons _) tail, dropped⟩
  · rintro ⟨regen, rfl⟩
    rw [← regroup, ← regen, retry]

/-- Unlike offered budgets, recovered batches contain no unused ready
samples. Each ready sample in an accepted capture sent exactly one byte. -/
theorem recovered_count {sender : UserCopy.Window} {r : UserCopy.Result}
    {runs : List (List Trace)} {rest : List UInt8}
    (accepted : PostedRetry.check c i d sender r runs = some rest) :
    (observe c i d runs.flatten.flatten).length = (recovered runs).flatten.countP c.ready := by
  obtain ⟨_, bs, read, replay, _⟩ := (CopyReplay.check_iff c i d sender r runs.flatten rest).mp
    (PostedRetry.flatten c i d accepted)
  rw [PolledCopy.replay, CopyOut.withPayload, read] at replay
  change PolledOutput.replay c i d bs _ = some _ at replay
  rw [← PostedOutput.observe_filter, ready_count replay]
  rw [← List.flatMap_id', List.flatMap_assoc]
  rfl

/-- The original capture executes from the copied RAM. Full output requires
a fault-free copy as well as enough captured ready polls. The observation
ends at the drained device bank. -/
theorem execute_recovered {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {q : UserCopy.Request} {n : Nat} (safe : UserCopy.Safe q n)
    (sender : UserCopy.Window)
    (alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst
      (UserCopy.run q s.memory n).done)
    {runs : List (List Trace)} {rest : List UInt8}
    (accepted : PostedRetry.check c i d sender (UserCopy.run q s.memory n) runs = some rest)
    (z : DMA.State p (c.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory n).ram) (empty : z.bus d = []) :
    let r := UserCopy.run q s.memory n
    let seen := observe c i d runs.flatten.flatten
    let budget := (recovered runs).flatten.countP c.ready
    UserCopy.Exact q s.memory n r ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    CopyOut.source q s.memory r.done = some (seen ++ rest) ∧
    attempts c i d (seen ++ rest) (recovered runs) = runs.map (fun chunks => [chunks.flatten]) ∧
    seen.length = budget ∧ budget + rest.length = r.done ∧
    (seen.length = n ↔ r.fault = none ∧ n ≤ budget) ∧
    ∃ t, PostedRetry.Drained c i d z runs t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z runs.flatten.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) := by
  intro r seen budget
  obtain ⟨ok, path, src, len, run⟩ :=
    PostedRetry.execute c i d valid s safe sender alias accepted z same empty
  have count : seen.length = budget := recovered_count c i d accepted
  obtain ⟨bs, read, size, payload⟩ := CopyOut.payload sender (PostedRetry.retry c i d) ok alias
  obtain rfl := Option.some.inj (read.symm.trans src)
  rw [PostedRetry.check, payload] at accepted
  have regen := ((retry_iff c i d _ _ _).mp accepted).1
  refine ⟨ok, path, src, regen, count, by rw [← count]; exact len, ?_, run⟩
  have full := complete_iff c i d ok size (recovered runs)
  rw [regen] at full
  simpa only [seen, List.flatten_flatten, List.map_map, Function.comp_def,
    List.flatten_cons, List.flatten_nil, List.append_nil] using full

/-! Two finite posted schedules on different devices share the same final DMA state. -/
variable {p : Platform}

/-- The drained schedule updates one bank with the prefix covered by ready polls. -/
def finish (d : DeviceId) (bs : List UInt8) (batches : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) : DMA.State p (c.registerBank true).spec :=
  { s with devices :=
      DMA.update s.devices d ((bs.take (batches.flatten.countP c.ready)).foldl
        (applyByte c) (s.devices d)) }

theorem finish_steps (valid : c.valid = true) (i : CpuId) (d : DeviceId)
    (bs : List UInt8) (batches : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) (empty : s.bus d = []) :
    Steps (DMA.machine p (c.registerBank true).spec) s
      (attempts c i d bs batches).flatten.flatten (finish c d bs batches s) := by
  rw [flatten]
  exact execute_schedule_exact c i d true valid batches.flatten bs s empty

variable {a b : DeviceId} (xs ys : List UInt8) (left right : List (List UInt8))
  (s : DMA.State p (c.registerBank true).spec)

theorem finish_commute (distinct : a ≠ b) :
    finish c b ys right (finish c a xs left s) =
      finish c a xs left (finish c b ys right s) := by
  unfold finish
  congr 1
  funext k
  by_cases ha : k = a
  · subst k
    simp [DMA.update, distinct]
  · simp [DMA.update, ha, Ne.symm distinct]

/-- Both orders have executions ending in the same state. The traces can
differ, and port events need not identify a unique device. Only the two
participating queues must start empty. -/
theorem execute_pair (valid : c.valid = true) (i j : CpuId) (distinct : a ≠ b)
    (first : s.bus a = []) (second : s.bus b = []) :
    let l := (attempts c i a xs left).flatten.flatten
    let r := (attempts c j b ys right).flatten.flatten
    let t := finish c b ys right (finish c a xs left s)
    Steps (DMA.machine p (c.registerBank true).spec) s (l ++ r) t ∧
    Steps (DMA.machine p (c.registerBank true).spec) s (r ++ l) t ∧
    t.memory = s.memory ∧ t.bus = s.bus ∧
    (∀ k, k ≠ a → k ≠ b → t.devices k = s.devices k) ∧
    t.devices a = (xs.take (left.flatten.countP c.ready)).foldl (applyByte c) (s.devices a) ∧
    t.devices b = (ys.take (right.flatten.countP c.ready)).foldl (applyByte c) (s.devices b) := by
  intro l r t
  refine ⟨(finish_steps c valid i a xs left s first).trans
    (finish_steps c valid j b ys right _ second), ?_, rfl, rfl, ?_, ?_, ?_⟩
  · unfold t
    rw [finish_commute c xs ys left right s distinct]
    exact (finish_steps c valid j b ys right s second).trans
      (finish_steps c valid i a xs left _ first)
  · intro k ha hb
    simp [t, finish, DMA.update, ha, hb]
  · simp [t, finish, DMA.update, distinct]
    rfl
  · simp [t, finish, DMA.update, Ne.symm distinct]
    rfl

/-! Interleaving whole drained attempts on two distinct devices. -/

/-- Each choice appends one complete attempt, preserving local retry order. -/
inductive Interleave : List (List Trace) → List (List Trace) → Trace → Prop where
  | nil : Interleave [] [] []
  | left {xs ys tr} (x : List Trace) (rest : Interleave xs ys tr) :
      Interleave (x :: xs) ys (x.flatten ++ tr)
  | right {xs ys tr} (y : List Trace) (rest : Interleave xs ys tr) :
      Interleave xs (y :: ys) (y.flatten ++ tr)

private theorem finish_nil (d : DeviceId) (bs : List UInt8)
    (s : DMA.State p (c.registerBank true).spec) : finish c d bs [] s = s := by
  unfold finish
  congr 1
  funext k
  by_cases h : k = d <;> simp [DMA.update, h]
  rfl

/-- Draining the first batch and resuming with the unsent suffix is the
same state update as draining the whole budget at once. -/
theorem finish_cons (d : DeviceId) (bs vs : List UInt8) (more : List (List UInt8))
    (s : DMA.State p (c.registerBank true).spec) :
    finish c d bs (vs :: more) s =
      finish c d (bs.drop (vs.countP c.ready)) more (finish c d bs [vs] s) := by
  have split (m n : Nat) : bs.take (m + n) = bs.take m ++ (bs.drop m).take n := by
    rw [List.take_drop]
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_add_right m n)] using
      (List.take_append_drop m (bs.take (m + n))).symm
  unfold finish
  congr 1
  funext k
  by_cases h : k = d
  · subst k
    simp only [DMA.update, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.countP_append, split]
    exact List.foldl_append
  · simp [DMA.update, h]

/-- Every order-preserving merge of complete attempts admits a DMA execution
to the serial final state from `execute_pair`. No other queue needs to be
empty. The merged labels need not determine a unique device in port space. -/
theorem execute_interleave (valid : c.valid = true) {i j : CpuId} {a b : DeviceId}
    (distinct : a ≠ b) {xs ys : List UInt8} {left right : List (List UInt8)}
    {tr : Trace} (merged : Interleave (attempts c i a xs left) (attempts c j b ys right) tr)
    (s : DMA.State p (c.registerBank true).spec) (first : s.bus a = []) (second : s.bus b = []) :
    Steps (DMA.machine p (c.registerBank true).spec) s tr
      (finish c b ys right (finish c a xs left s)) := by
  generalize hl : attempts c i a xs left = l at merged
  generalize hr : attempts c j b ys right = r at merged
  induction merged generalizing xs ys left right s with
  | nil =>
    cases left <;> cases right <;> simp [attempts] at hl hr
    rw [finish_nil, finish_nil]
    exact .refl _
  | left x _ ih =>
    cases left with
    | nil => contradiction
    | cons vs more =>
      rw [attempts] at hl
      obtain ⟨rfl, tail⟩ := List.cons.inj hl
      have run := finish_steps c valid i a xs [vs] s first
      rw [finish_cons]
      exact run.trans (ih _ first second tail hr)
  | right y _ ih =>
    cases right with
    | nil => contradiction
    | cons vs more =>
      rw [attempts] at hr
      obtain ⟨rfl, tail⟩ := List.cons.inj hr
      have run := finish_steps c valid j b ys [vs] s second
      rw [finish_cons, finish_commute c xs ys left [vs] s distinct]
      exact run.trans (ih _ first second hl tail)

end PostedBudget

/-! Posted attempts share a single copy. Each completed attempt leaves
the next attempt exactly the bytes still owed to the caller. -/
namespace PostedRetryReturn
open Solver.Machine.Privilege WritePath

/-- Bytes observed across all completed attempts, in capture order. -/
def sent (attempts : List (List Trace)) : List UInt8 :=
  observe c i d attempts.flatten.flatten

theorem sent_append (xs ys : List (List Trace)) :
    sent c i d (xs ++ ys) = sent c i d xs ++ sent c i d ys := by
  simp only [sent, List.flatten_append, observe, List.filterMap_append]

private theorem payload {bs rest : List UInt8} {attempts : List (List Trace)}
    (accepted : PostedRetry.retry c i d bs attempts = some rest) :
    sent c i d attempts ++ rest = bs := by
  obtain ⟨replayed, rfl⟩ :=
    (PostedOutput.Stream.checkChunks_iff c i d bs rest attempts.flatten).mp
      (PostedRetry.joined c i d accepted)
  rw [sent, ← PostedOutput.replay_sound c i d replayed, PostedOutput.observed_schedule,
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

end PostedRetryReturn

/-! Compare synchronous and posted execution at each completed retry. -/
namespace RetryReplay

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

/-! Transition counts at cuts of a captured posted execution. -/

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

end RetryReplay

end Solver.EndToEnd
