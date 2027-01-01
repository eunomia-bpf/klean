import Solver.EndToEnd.CopyOut
import Solver.EndToEnd.SyscallEntry

/-! The buffer named by the second and third system call arguments, followed
from the trap to the port and back to user mode. Entry and return are steps of
the translated machines. The copy and the port exchanges run in their own
machines, linked by equal physical memory. The handler code which builds the
copy request, reaches both instructions and restores the trap frame is not
proved here. A short copy can tolerate missing mappings. The complete
output path requires total mappings. Both assume a saved frame at return. -/
namespace Solver.EndToEnd.WritePath
open Solver.Core Solver.Machine Solver.Machine.Image Solver.Machine.Privilege _root_.X86
open Solver.Machine.Arch.X86 (State syscall sysret)
open Solver.Machine.Arch.X86.PortIO
open Solver.Certificate.LinkedPort (System)
open TranslatedPort (output cache Live Sink Calls)
open SyscallEntry (args stubMachine returnMachine)
open LinkedBlock (code cpu)
open TranslatedBlock (tlb Maps)

/-- Requested length, from RDX. -/
def count (a : State) : Nat := (a.isa.regs.get .rdx).toNat

/-- The source of the copy: RSI through the user view of the address space. -/
def userWindow (space : Privilege.Space) (entries : Tlb) (a : State) : UserCopy.Window :=
  ⟨(a.isa.regs.get .rsi).toNat, space.user, space.restrict entries, fun _ _ => true⟩

def request (space : Privilege.Space) (entries : Tlb) (a : State) (dst : UserCopy.Window) :
    UserCopy.Request := ⟨userWindow space entries a, dst⟩

/-- Read just the completed bytes, even when a later address faults. -/
def prefixBytes (space : Privilege.Space) (entries : Tlb) (m : PhysicalMemory) (a : State)
    (n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun j =>
    userRead space entries m ⟨((a.isa.regs.get .rsi).toNat + j).toUInt64⟩

/-- What user code reads in the buffer named by RSI and RDX. -/
def buffer (space : Privilege.Space) (entries : Tlb) (m : PhysicalMemory) (a : State) :
    Option (List UInt8) :=
  prefixBytes space entries m a (count a)

private def translation (space : Privilege.Space) (entries : Tlb) (a : State) (j : Nat) :=
  (MMU.translate space.user (space.restrict entries)
    ⟨((a.isa.regs.get .rsi).toNat + j).toUInt64⟩).1

/-- Compare effective user translations only on the caller's buffer.
An entry can be filled or evicted if the walk gives the same address. -/
def SamePrefixMapping (space : Privilege.Space) (before after : Tlb) (a : State) (n : Nat) : Prop :=
  ∀ j < n, translation space after a j = translation space before a j

def SameBufferMapping (space : Privilege.Space) (before after : Tlb) (a : State) : Prop :=
  SamePrefixMapping space before after a (count a)

private theorem restricted (space : Privilege.Space) (entries : Tlb) (v : CpuVA) :
    (MMU.translate space.user (space.restrict entries) v).1 =
      if space.permitted v then (MMU.translate space.kernel entries v).1 else none := by
  cases ok : space.permitted v <;> cases hit : entries v <;>
    simp [MMU.translate, MMU.walk, Space.user, Space.restrict, ok, hit]

/-- Any sequence of handler accesses through the shared root satisfies the
mapping obligation when the only cache updates are translation fills. -/
theorem SameBufferMapping.fills (space : Privilege.Space) (entries : Tlb) (a : State)
    (accesses : List CpuVA) :
    SameBufferMapping space entries
      (accesses.foldl (fun c v => (MMU.translate space.kernel c v).2) entries) a := by
  induction accesses generalizing entries with
  | nil => exact fun _ _ => rfl
  | cons v vs ih =>
    intro j hj
    refine (ih (MMU.translate space.kernel entries v).2 j hj).trans ?_
    simp only [translation, restricted, TranslatedBlock.fill_stable]

theorem SamePrefixMapping.read {space : Privilege.Space} {before after : Tlb} {a : State} {n : Nat}
    (h : SamePrefixMapping space before after a n) (m : PhysicalMemory) :
    prefixBytes space after m a n = prefixBytes space before m a n := by
  have same := List.map_congr_left (l := List.range n)
    (fun j hj => h j (List.mem_range.mp hj))
  have bytes := congrArg (fun xs => xs.mapM (fun pa => pa.map m)) same
  simp only [List.mapM_map] at bytes
  exact bytes

theorem SameBufferMapping.read {space : Privilege.Space} {before after : Tlb} {a : State}
    (h : SameBufferMapping space before after a) (m : PhysicalMemory) :
    buffer space after m a = buffer space before m a :=
  SamePrefixMapping.read h m

theorem prefix_source_eq (space : Privilege.Space) (entries : Tlb) (m : PhysicalMemory) (a : State)
    (dst : UserCopy.Window) (n : Nat) :
    CopyOut.source (request space entries a dst) m n = prefixBytes space entries m a n := by
  unfold CopyOut.source prefixBytes
  congr 1
  funext j
  simp only [request, userWindow, UserCopy.Window.resolve, UserCopy.Window.va, userRead]
  cases (MMU.translate space.user (space.restrict entries) ⟨_⟩).1 <;> rfl

theorem source_eq (space : Privilege.Space) (entries : Tlb) (m : PhysicalMemory) (a : State)
    (dst : UserCopy.Window) :
    CopyOut.source (request space entries a dst) m (count a) = buffer space entries m a :=
  prefix_source_eq space entries m a dst _

/-- Neither window wraps. Every resolved destination byte is private and
distinct, but either window may fault. -/
structure CopyBounds (priv : Region) (a : State) (dst : UserCopy.Window) : Prop where
  srcFit : (a.isa.regs.get .rsi).toNat + count a ≤ 2^64
  dstFit : dst.base + count a ≤ 2^64
  owned : ∀ j < count a, ∀ d, dst.resolve j = some d → priv d = true
  distinct : ∀ i j d, i < j → j < count a → dst.resolve i = some d → dst.resolve j ≠ some d

/-- The complete output path additionally needs every byte to resolve. -/
structure Buffers (space : Privilege.Space) (entries : Tlb) (priv : Region) (a : State)
    (dst : UserCopy.Window) : Prop extends CopyBounds priv a dst where
  mapped : ∀ j < count a,
    ((userWindow space entries a).resolve j).isSome ∧ (dst.resolve j).isSome

private theorem public_source {space : Privilege.Space} {entries : Tlb} {priv : Region} {a : State}
    (sep : Separate space entries priv) {j : Nat} {d : PhysAddr}
    (hit : (userWindow space entries a).resolve j = some d) : priv d = false := by
  simp only [userWindow, UserCopy.Window.resolve, UserCopy.Window.va] at hit
  generalize (((a.isa.regs.get .rsi).toNat + j).toUInt64) = va at hit
  by_cases ok : space.permitted ⟨va⟩ = true
  · refine sep ⟨va⟩ d ok ?_
    cases cached : entries ⟨va⟩ with
    | some p =>
      simp [MMU.translate, Space.restrict, ok, cached, guard] at hit
      exact .inr (congrArg some hit)
    | none =>
      cases walk : space.kernel ⟨va⟩ with
      | none => simp [MMU.translate, MMU.walk, Space.user, Space.restrict, ok, cached, walk] at hit
      | some p =>
        simp [MMU.translate, MMU.walk, Space.user, Space.restrict, ok, cached, walk, guard] at hit
        exact .inl (congrArg some hit)
  · simp [MMU.translate, MMU.walk, Space.user, Space.restrict, ok] at hit

/-- User and supervisor separation discharges the overlap condition between
the source and the destination of the copy. -/
theorem safe {space : Privilege.Space} {entries : Tlb} {priv : Region} {a : State}
    {dst : UserCopy.Window} (sep : Separate space entries priv)
    (b : CopyBounds priv a dst) :
    UserCopy.Safe (request space entries a dst) (count a) := by
  refine ⟨b.srcFit, b.dstFit, fun i j d lt hj hit => ⟨fun src => ?_, b.distinct i j d lt hj hit⟩⟩
  have supervisor := b.owned i (Nat.lt_trans lt hj) d hit
  rw [public_source sep src] at supervisor
  contradiction

/-- A copy into supervisor storage leaves the user view unchanged. -/
theorem unchanged {space : Privilege.Space} {entries : Tlb} {priv : Region} {a : State}
    {dst : UserCopy.Window} (sep : Separate space entries priv)
    (b : CopyBounds priv a dst) (m : PhysicalMemory) :
    userRead space entries (UserCopy.run (request space entries a dst) m (count a)).ram =
      userRead space entries m := by
  have ok := UserCopy.exact_copy _ m _ (safe sep b)
  refine isolated sep fun pa outside => ok.frame pa fun j hj hit => ?_
  have supervisor := b.owned j (Nat.lt_of_lt_of_le hj ok.bound) pa hit
  rw [outside] at supervisor
  contradiction

/-- The copy itself witnesses readability up to its stopping point. -/
private theorem completed_prefix {space : Privilege.Space} {entries : Tlb} {a : State}
    {dst : UserCopy.Window} {m : PhysicalMemory} {r : UserCopy.Result}
    (ok : UserCopy.Exact (request space entries a dst) m (count a) r) :
    ∃ bs, prefixBytes space entries m a r.done = some bs ∧ bs.length = r.done := by
  obtain ⟨bs, read, size⟩ := CopyOut.mapM_total
    (f := fun j => ((request space entries a dst).src.resolve j).map m)
    (l := List.range r.done) fun j hj => by
      obtain ⟨_, _, hit, _⟩ := ok.copied j (List.mem_range.mp hj)
      simp [hit]
  exact ⟨bs, (prefix_source_eq space entries m a dst r.done).symm.trans read,
    size.trans (List.length_range ..)⟩

theorem buffer_trap (space : Privilege.Space) (entries : Tlb) (m : PhysicalMemory) (a : State) :
    buffer space entries m (syscall a) = buffer space entries m a := by
  have keep : (syscall a).isa.regs.get .rsi = a.isa.regs.get .rsi ∧
      (syscall a).isa.regs.get .rdx = a.isa.regs.get .rdx := by
    constructor <;> simp [syscall, Arch.X86.restore, Cpu.setFlags, Cpu.setRip, Cpu.setReg]
  simp only [buffer, prefixBytes, count, keep.1, keep.2]

/-- With the registers of the trap: the copy completes, the port observes
exactly the bytes the caller could read in its buffer, in order, and the
caller reads the same bytes afterwards. -/
def Sent (pc pa : Nat) (space : Privilege.Space) (entries : Tlb)
    (m : PhysicalMemory) (a : State) (dst : UserCopy.Window) (bs : List UInt8) : Prop :=
  let q := request space entries a dst
  let r := UserCopy.run q m (count a)
  buffer space entries m a = some bs ∧ bs.length = count a ∧
  buffer space entries r.ram a = some bs ∧
  (∀ (p : Platform) (s : Memory.State p .sc), s.memory = m → ∀ _ : CpuId,
    ∃ tr, Steps (Memory.semantics p .sc) s tr { s with memory := r.ram } ∧
      tr.length = 2 * count a) ∧
  ∀ (P : Platform) (z : System P) (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool)
    (cfg : DeviceConfig) (i d : Nat) (port : UInt16) (k : Nat),
    z.memory = r.ram → Live pt z i pc pa → Sink cfg port →
    CopyOut.Alias pt allow (cache z i) k dst (count a) →
    ∀ out : Trace, out.length = count a →
      (Calls pt allow cfg i d pc port k z out ↔ out = bs.map (output i port))

/-- `copy` and `out` are facts about the loaded bytes alone. -/
theorem sent {site : UserCopy.Site} {pc pa : Nat} {space : Privilege.Space} {entries : Tlb}
    {priv : Region} {m : PhysicalMemory} {a : State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site m) (small : pc < 2^64) (out : fetch m pa 1 = [0xee])
    (sep : Separate space entries priv) (b : Buffers space entries priv a dst)
    (text : UserCopy.Protected (request space entries a dst) (count a) site.text 2)
    (table : UserCopy.Protected (request space entries a dst) (count a) site.record 12)
    (sender : UserCopy.Protected (request space entries a dst) (count a) pa 1) :
    ∃ bs, Sent pc pa space entries m a dst bs := by
  have fit : count a < 2^64 := (a.isa.regs.get .rdx).isLt
  have disjoint := safe sep b.toCopyBounds
  have ok := UserCopy.exact_copy _ m _ disjoint
  obtain ⟨bs, before, size⟩ := completed_prefix ok
  rw [(ok.complete b.mapped).2] at before size
  change buffer space entries m a = some bs at before
  have source := (source_eq space entries m a dst).trans before
  have same : buffer space entries
      (UserCopy.run (request space entries a dst) m (count a)).ram a = some bs := by
    rw [← before]
    unfold buffer prefixBytes
    rw [unchanged sep b.toCopyBounds m]
  refine ⟨bs, before, size, same, fun p s start i => ?_, ?_⟩
  · obtain ⟨_, ⟨tr, path, len⟩, _⟩ := copy p s i _ _ start fit disjoint text table
    exact ⟨tr, path, by rw [len, (ok.complete b.mapped).2]⟩
  · intro P z pt allow cfg i d port k mem live sink alias trace length
    have dec : Certificate.LinkedPort.decode (fetch z.memory pa 1) =
        some TranslatedPort.byteOut := by
      rw [mem, UserCopy.preserved ok sender, out]
      rfl
    rw [TranslatedPort.stream live small dec sink, length, mem,
      CopyOut.buffered ok b.mapped alias, source, Option.map_some, Option.some.injEq, eq_comm]

/-- Both instruction checks come from the physical load image of one file. -/
theorem replay {f : Binary.Artifact.File} {site : UserCopy.Site} {pc pa : Nat}
    (copy : UserCopy.Receipt f site)
    (out : TranslatedPort.Receipt f pc pa [0xee] TranslatedPort.byteOut) (small : pc < 2^64) :
    ∃ img, parse f.bytes true = some img ∧ ∀ prior (space : Privilege.Space) (entries : Tlb)
      (priv : Region) (a : State) (dst : UserCopy.Window),
      Separate space entries priv → Buffers space entries priv a dst →
      UserCopy.Protected (request space entries a dst) (count a) site.text 2 →
      UserCopy.Protected (request space entries a dst) (count a) site.record 12 →
      UserCopy.Protected (request space entries a dst) (count a) pa 1 →
      ∃ bs, Sent pc pa space entries (load img prior) a dst bs := by
  obtain ⟨_, _, img, _, parsed, copied⟩ := copy
  obtain ⟨_, _, img', _, parsed', port⟩ := out
  obtain rfl : img = img' := Option.some.inj (parsed.symm.trans parsed')
  exact ⟨img, parsed, fun prior _ _ _ _ _ sep b text table sender =>
    sent (copied prior).2.2.2 small (port prior).2.1.1 sep b text table sender⟩

/-- The registers which the copy reads are those at the SYSCALL instruction. -/
theorem trapped (a : State) : count (syscall a) = count a ∧
    ∀ space entries, userWindow space entries (syscall a) = userWindow space entries a := by
  have keep (r : GPR) (rc : r ≠ .rcx) (rt : r ≠ .r11) :
      (syscall a).isa.regs.get r = a.isa.regs.get r := by
    simp [syscall, Arch.X86.restore, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Ne.symm rt, Ne.symm rc]
  refine ⟨?_, fun _ _ => ?_⟩
  · simp only [count, keep .rdx (by decide) (by decide)]
  · simp only [userWindow, keep .rsi (by decide) (by decide)]

variable {p : Platform} {i : CpuId} {space : Privilege.Space} {priv : Region} {site : UserCopy.Site}
  {pc pa : Nat} {dst : UserCopy.Window}

private theorem mapM_take {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (read : xs.mapM f = some ys) (k : Nat) :
    (xs.take k).mapM f = some (ys.take k) := by
  induction xs generalizing ys k with
  | nil => simp [List.mapM_nil] at read; subst ys; simp
  | cons x xs ih =>
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp [List.mapM_cons, hx, ht] at read
    subst ys
    cases k with
    | zero => rfl
    | succ k => simp [List.mapM_cons, hx, ih ht k]

/-- Reading fewer bytes through the returned translations gives the
corresponding initial segment, even if the full request would fault. -/
theorem prefix_take {space : Privilege.Space} {entries : Tlb} {m : PhysicalMemory}
    {a : Arch.X86.State} {n k : Nat} {bs : List UInt8}
    (read : prefixBytes space entries m a n = some bs) (le : k ≤ n) :
    prefixBytes space entries m a k = some (bs.take k) := by
  unfold prefixBytes at *
  simpa only [List.take_range, Nat.min_eq_left le] using mapM_take read k

/-- SYSRET retains the handler's cache and restores the buffer registers.
Read with the actual returned CPU state, even if the handler warmed the cache. -/
theorem returned_prefix {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    {b : State} {entries : Tlb}
    (step : (returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u)
    (saved : Saved b (w.cpus i).arch)
    {n : Nat} (mapping : SamePrefixMapping space entries (tlb w i) b n) :
    count (u.cpus i).arch = count b ∧
    prefixBytes space (tlb u i) u.memory (u.cpus i).arch n = prefixBytes space entries w.memory b n := by
  obtain ⟨_, _, j, c, ⟨op, ⟨rfl, rfl⟩, _, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := sysret (w.cpus j).arch } = c at state
  subst c
  have regs := (resume saved).2.2.2.2.2
  rw [← mapping.read w.memory]
  unfold tlb
  simp only [prefixBytes, count, replaceCpu, ↓reduceIte, regs .rsi (by decide) (by decide) (by decide),
    regs .rdx (by decide) (by decide) (by decide), and_self]

theorem returned_buffer {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    {b : State} {entries : Tlb}
    (step : (returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u)
    (saved : Saved b (w.cpus i).arch)
    (mapping : SameBufferMapping space entries (tlb w i) b) :
    buffer space (tlb u i) u.memory (u.cpus i).arch = buffer space entries w.memory b := by
  obtain ⟨len, read⟩ := returned_prefix step saved mapping
  unfold buffer
  rw [len]
  exact read

/-- A verified copy can stop at either window's first denied byte. The
physical trace and caller-visible prefix refer to the same completed count.
The handler must reach SYSRET with the saved registers and post-copy RAM.
Only the prefix needs stable translations, even for a zero-byte fault. -/
theorem copy_return (s : Memory.State p .sc) (i : CpuId) {b : State} {entries : Tlb}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    UserCopy.Exact q s.memory (count b) r ∧
    userRead space entries r.ram = userRead space entries s.memory ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    ∃ tr bs, Steps (Memory.semantics p .sc) s tr { s with memory := r.ram } ∧
      tr.length = 2 * r.done ∧
      prefixBytes space entries s.memory b r.done = some bs ∧ bs.length = r.done ∧
      ∀ {cfg : Arch.X86.Config} {w u : LinkedBlock.State p},
        w.memory = r.ram → Saved b (w.cpus i).arch →
        (returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u →
        SamePrefixMapping space entries (tlb w i) b r.done →
        prefixBytes space (tlb u i) u.memory (u.cpus i).arch r.done = some bs := by
  intro q r
  have fit : count b < 2^64 := (b.isa.regs.get .rdx).isLt
  obtain ⟨exactCopy, ⟨tr, steps, len⟩, _, _, recovery⟩ :=
    copy p s i q _ rfl fit (safe sep bounds) text table
  have isolatedView := unchanged sep bounds s.memory
  obtain ⟨bs, before, size⟩ := completed_prefix exactCopy
  refine ⟨exactCopy, isolatedView, recovery, tr, bs, steps, len, before, size, ?_⟩
  intro cfg w u ram saved step mapping
  rw [(returned_prefix step saved mapping).2, ram, ← before]
  unfold prefixBytes
  change userRead space entries r.ram = _ at isolatedView
  rw [isolatedView]

/-- The handler supplies the number of accepted bytes in RAX. After a
translated SYSRET, both the completed copy and its sent prefix are readable
in the caller's view. Only the completed range needs stable translations. -/
def ReturnsPrefix (p : Platform) (i : CpuId) (space : Privilege.Space) (entries : Tlb)
    (priv : Region) (b : State) (m : PhysicalMemory) (n : Nat) (seen rest : List UInt8) : Prop :=
  ∀ (cfg : Arch.X86.Config) (w : LinkedBlock.State p),
    w.memory = m → Saved b (w.cpus i).arch →
    (cpu w i).regs.get .rax = BitVec.ofNat 64 seen.length →
    (cpu w i).stopped = false → (w.cpus i).arch.mode = .kernel →
    ((w.cpus i).arch.read .efer)[0] = true → _root_.X86.canonical (b.isa.rip + 2) = true →
    ∀ pa next : Nat,
    Maps space.kernel (tlb w i) (cpu w i).rip.toNat pa Isa.Syscall.Direction.leave.bytes.length →
    (Image.fetch w.memory pa Isa.Syscall.Direction.leave.bytes.length).map UInt8.toBitVec =
      Isa.Syscall.Direction.leave.bytes →
    Maps space.user (space.restrict (tlb w i)) (b.isa.rip + 2).toNat next 1 →
    Separate space (tlb w i) priv → SamePrefixMapping space entries (tlb w i) b n →
    ∃ u, (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u ∧
      (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
      ((cpu u i).regs.get .rax).toNat = seen.length ∧
      prefixBytes space (tlb u i) u.memory (u.cpus i).arch n = some (seen ++ rest) ∧
      prefixBytes space (tlb u i) u.memory (u.cpus i).arch
        ((cpu u i).regs.get .rax).toNat = some seen

/-- Device execution preserves copy RAM. Transport the visibility guarantee
from `copy_return` across that execution and narrow it to the reported count. -/
theorem returns_prefix {entries : Tlb} {b : State} {m ram : PhysicalMemory}
    {n : Nat} {seen rest : List UInt8} (same : m = ram)
    (size : seen.length + rest.length = n) (limit : n ≤ count b)
    (returned : ∀ {cfg : Arch.X86.Config} {w u : LinkedBlock.State p},
      w.memory = ram → Saved b (w.cpus i).arch →
      (returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u →
      SamePrefixMapping space entries (tlb w i) b n →
      prefixBytes space (tlb u i) u.memory (u.cpus i).arch n = some (seen ++ rest)) :
    ReturnsPrefix p i space entries priv b m n seen rest := by
  have bound : seen.length ≤ n := size ▸ Nat.le_add_right _ _
  have fit : seen.length < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans bound limit) (b.isa.regs.get .rdx).isLt
  intro cfg w ram saved result live kernel sce validPC pa next maps bytes back separate mapping
  obtain ⟨u, step, _, mode, pc, rax, _⟩ :=
    SyscallEntry.leave (space := space) (i := i) cfg saved live kernel sce validPC maps bytes back separate
  have amount : ((cpu u i).regs.get .rax).toNat = seen.length := by
    rw [rax, result, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have visible := returned (ram.trans same) saved step mapping
  refine ⟨u, step, mode, pc, amount, visible, ?_⟩
  rw [amount, prefix_take visible bound, List.take_left]

/-- Decoded user stub and translated instruction bytes at both entry sites. -/
structure Entry (space : Privilege.Space) (s : LinkedBlock.State p) (i : CpuId)
    (a : State) (stub : Binary.Chunks) (ms : List Binary.Stub.Move) (entry : Nat) : Prop where
  start : (s.cpus i).arch = a
  user : a.mode = .user
  live : a.isa.stopped = false
  sce : (a.read .efer)[0] = true
  decoded : Binary.summarize a.isa.rip.toNat stub = some (.entry ms)
  bound : SyscallEntry.BoundText space (tlb s i) s.memory (Binary.layout a.isa.rip.toNat stub)
  target : canonical (a.read .lstar) = true
  block : LinkedBlock.accept (a.read .lstar).toNat (code s i) = true
  maps : Maps space.kernel (tlb s i) (a.read .lstar).toNat entry (code s i).flatten.length
  bytes : (fetch s.memory entry (code s i).flatten.length).map UInt8.toBitVec = (code s i).flatten

/-- The trapped registers supply the request and the block at LSTAR
preserves the RAM on which the copy starts. -/
def Entered (space : Privilege.Space) (s : LinkedBlock.State p) (i : CpuId)
    (a : State) (stub : Binary.Chunks) (ms : List Binary.Stub.Move)
    (m : Memory.State p .sc) (dst : UserCopy.Window) : Prop :=
    let b := Binary.Stub.shuffle ms a
    let q := request space (tlb s i) b dst
    ∃ t h, Steps (SyscallEntry.stubMachine p space (tlb s i) (Binary.layout a.isa.rip.toNat stub))
        s (Binary.Stub.trace ms i a) t ∧
      (t.cpus i).arch = Arch.X86.syscall b ∧ (cpu t i).rip = a.read .lstar ∧
      request space (tlb t i) (t.cpus i).arch dst = q ∧ count (t.cpus i).arch = count b ∧
      Steps (TranslatedBlock.machine p space.kernel i) t
        (List.replicate (code s i).length .tau) h ∧ code h i = [] ∧ h.memory = m.memory

theorem enter_copy {s : LinkedBlock.State p} {a : State} {stub : Binary.Chunks}
    {ms : List Binary.Stub.Move} {entry : Nat}
    (checkedEntry : Entry space s i a stub ms entry)
    (m : Memory.State p .sc) (ram : m.memory = s.memory) (dst : UserCopy.Window) :
    Entered space s i a stub ms m dst := by
  unfold Entered
  intro b q
  obtain ⟨start, user, live, sce, decoded, bound, target, block, maps, bytes⟩ := checkedEntry
  obtain ⟨t, steps, _, arch, _, rip, _, _, _, _, mem, cache, _, checked, h, run, done⟩ :=
    SyscallEntry.enter start user live sce decoded bound target block maps bytes
  have shared : h.memory = m.memory := by
    have inv := Steps.invariant_induction
      (Inv := fun x => Reachable (TranslatedBlock.machine p space.kernel i) t x ∧ x.memory = m.memory)
      (fun x l y hx step => ⟨hx.1.step step, (checked.stepGuar x l y hx.1 step).2.trans hx.2⟩)
      run ⟨.refl _, mem.trans ram.symm⟩
    exact inv.2
  refine ⟨t, h, steps, arch, rip, ?_, ?_, run, done, shared⟩
  · rw [cache, arch, request, (trapped b).2]
    rfl
  · rw [arch, (trapped b).1]

/-- Trap, copy, port output and return for one caller. `b` is the state at
the SYSCALL instruction after the stub's register moves. The first conjunct
runs the stub into the checked block at LSTAR. The last one applies to any
handler exit over the copied memory which restores the trap frame. Visibility to the resumed
caller additionally requires stable effective translations on its buffer. -/
theorem roundtrip (cfg : Arch.X86.Config) {s : LinkedBlock.State p}
    {chunks : Binary.Chunks} {ms : List Binary.Stub.Move} {a : State} {entry : Nat}
    (start : (s.cpus i).arch = a) (user : a.mode = .user) (live : a.isa.stopped = false)
    (sce : (a.read .efer)[0] = true)
    (stub : Binary.summarize a.isa.rip.toNat chunks = some (.entry ms))
    (bound : SyscallEntry.BoundText space (tlb s i) s.memory
      (Binary.layout a.isa.rip.toNat chunks))
    (target : canonical (a.read .lstar) = true)
    (block : LinkedBlock.accept (a.read .lstar).toNat (code s i) = true)
    (maps : Maps space.kernel (tlb s i) (a.read .lstar).toNat entry (code s i).flatten.length)
    (bytes : (fetch s.memory entry (code s i).flatten.length).map UInt8.toBitVec =
      (code s i).flatten)
    (copy : UserCopy.Verified site s.memory) (small : pc < 2^64)
    (out : fetch s.memory pa 1 = [0xee]) (sep : Separate space (tlb s i) priv)
    (buffers : Buffers space (tlb s i) priv (Binary.Stub.shuffle ms a) dst)
    (text : UserCopy.Protected (request space (tlb s i) (Binary.Stub.shuffle ms a) dst)
      (count (Binary.Stub.shuffle ms a)) site.text 2)
    (table : UserCopy.Protected (request space (tlb s i) (Binary.Stub.shuffle ms a) dst)
      (count (Binary.Stub.shuffle ms a)) site.record 12)
    (sender : UserCopy.Protected (request space (tlb s i) (Binary.Stub.shuffle ms a) dst)
      (count (Binary.Stub.shuffle ms a)) pa 1) :
    let b := Binary.Stub.shuffle ms a
    ∃ t bs, Steps (stubMachine p space (tlb s i) (Binary.layout a.isa.rip.toNat chunks))
        s (Binary.Stub.trace ms i a) t ∧
      (t.cpus i).arch = syscall b ∧ (cpu t i).rip = a.read .lstar ∧ t.memory = s.memory ∧
      tlb t i = tlb s i ∧
      Sent pc pa space (tlb s i) t.memory (t.cpus i).arch dst bs ∧
      ∀ w : LinkedBlock.State p,
        w.memory = (UserCopy.run (request space (tlb s i) b dst) s.memory (count b)).ram →
        Saved b (w.cpus i).arch → (cpu w i).stopped = false → (w.cpus i).arch.mode = .kernel →
        ((w.cpus i).arch.read .efer)[0] = true → canonical (b.isa.rip + 2) = true →
        ∀ leavePA next : Nat,
        Maps space.kernel (tlb w i) (cpu w i).rip.toNat leavePA
          Isa.Syscall.Direction.leave.bytes.length →
        (fetch w.memory leavePA Isa.Syscall.Direction.leave.bytes.length).map UInt8.toBitVec =
          Isa.Syscall.Direction.leave.bytes →
        Maps space.user (space.restrict (tlb w i)) (b.isa.rip + 2).toNat next 1 →
        Separate space (tlb w i) priv →
        ∃ u, (returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u ∧
          (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
          (cpu u i).regs.get .rax = (cpu w i).regs.get .rax ∧
          buffer space (tlb s i) u.memory b = some bs ∧
          (SameBufferMapping space (tlb s i) (tlb w i) b →
            buffer space (tlb u i) u.memory (u.cpus i).arch = some bs) := by
  intro b
  obtain ⟨t, steps, _, arch, _, rip, _, _, _, _, ram, cache, _⟩ :=
    SyscallEntry.enter start user live sce stub bound target block maps bytes
  obtain ⟨bs, done⟩ := sent copy small out sep buffers text table sender
  have kept := trapped b
  have moved : Sent pc pa space (tlb s i) s.memory (syscall b) dst bs := by
    simpa only [Sent, request, buffer_trap, kept.1, kept.2] using done
  refine ⟨t, bs, steps, arch, rip, ram, cache, by rw [ram, arch]; exact moved, ?_⟩
  intro w mem saved running kernel enabled valid leavePA next mapped leaving back separate
  obtain ⟨u, step, _, mode, ret, rax, _, same, _⟩ :=
    SyscallEntry.leave (space := space) (i := i) cfg saved running kernel enabled valid mapped
      leaving back separate
  have read : buffer space (tlb s i) w.memory b = some bs := by
    rw [mem]
    exact done.2.2.1
  exact ⟨u, step, mode, ret, rax, by rw [same, read],
    fun mapping => (returned_buffer step saved mapping).trans read⟩

end Solver.EndToEnd.WritePath
