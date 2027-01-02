import Solver.EndToEnd.PolledRoundtrip

/-! Full synchronous output. A complete poll schedule must account for every
requested byte. A successful replay of a shorter prefix alone is insufficient. -/
namespace Solver.EndToEnd.FullWrite
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu code)

/-- The application payload fixes the descriptor, request length and bytes
in the translated user view at the trap. -/
structure Call (space : Privilege.Space) (entries : Tlb) (ram : PhysicalMemory)
    (b : Arch.X86.State) (number fd : X86.Val) (payload : List UInt8) : Prop where
  syscall : b.isa.regs.get .rax = number
  descriptor : b.isa.regs.get .rdi = fd
  source : buffer space entries ram b = some payload

theorem read_range {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (read : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ j ∈ xs, (f j).isSome := by
  induction xs generalizing ys with
  | nil => simp at read; simp [read]
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at read
    obtain ⟨_, head, _, tail, rfl⟩ := read
    obtain ⟨len, hits⟩ := ih tail
    refine ⟨by simp [len], fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | h
    · simp [head]
    · exact hits _ h

/-- Invert the physical reads themselves. A matching payload rules out
both a different RDX and any missing effective source translation. -/
theorem Call.readable {space : Privilege.Space} {entries : Tlb} {ram : PhysicalMemory}
    {b : Arch.X86.State} {number fd : X86.Val} {payload : List UInt8}
    (call : Call space entries ram b number fd payload) :
    count b = payload.length ∧ ∀ j < count b, ((userWindow space entries b).resolve j).isSome := by
  have read := (source_eq space entries ram b (userWindow space entries b)).trans call.source
  unfold CopyOut.source at read
  obtain ⟨size, hits⟩ := read_range read
  refine ⟨by simpa using size, fun j hj => ?_⟩
  simpa only [request, Option.isSome_map] using hits j (List.mem_range.mpr hj)

/-- The states supplied by the handler at the boundaries of the three
machines. The state after SYSRET is produced by the proof. -/
structure Context (p : Platform) (c : Config) where
  i : CpuId
  d : DeviceId
  space : Privilege.Space
  priv : Region
  s : LinkedBlock.State p
  m : Memory.State p .sc
  dst : UserCopy.Window
  sender : UserCopy.Window
  z : DMA.State p c.bank.spec
  w : LinkedBlock.State p
  cfg : Arch.X86.Config

variable {p : Platform} {c : Config}

def Context.arch (x : Context p c) : Arch.X86.State := (x.s.cpus x.i).arch

def Context.copied (x : Context p c) (b : Arch.X86.State) :=
  UserCopy.run (request x.space (tlb x.s x.i) b x.dst) x.m.memory (count b)

/-- Runtime obligations independent of the application and device schedule.
The handler connects the LSTAR block to the copy, offers the whole copy,
then restores the saved registers and reports the completed byte count. -/
def Ready (x : Context p c) (stub : Binary.Chunks) (b : Arch.X86.State)
    (site : UserCopy.Site) : Prop :=
  let i := x.i
  let space := x.space
  let entries := tlb x.s i
  let q := request space entries b x.dst
  let r := x.copied b
  let w := x.w
  x.arch.mode = .user ∧ x.arch.isa.stopped = false ∧ (x.arch.read .efer)[0] = true ∧
  SyscallEntry.BoundText space entries x.s.memory (Binary.layout x.arch.isa.rip.toNat stub) ∧
  _root_.X86.canonical (x.arch.read .lstar) = true ∧
  LinkedBlock.accept (x.arch.read .lstar).toNat (code x.s i) = true ∧
  (∃ entry, Maps space.kernel entries (x.arch.read .lstar).toNat entry (code x.s i).flatten.length ∧
    (Image.fetch x.s.memory entry (code x.s i).flatten.length).map UInt8.toBitVec =
      (code x.s i).flatten) ∧
  x.m.memory = x.s.memory ∧ Separate space entries x.priv ∧
  CopyBounds x.priv b x.dst ∧ (∀ j < count b, (x.dst.resolve j).isSome) ∧
  UserCopy.Protected q (count b) site.text 2 ∧ UserCopy.Protected q (count b) site.record 12 ∧
  CopyOut.Alias x.sender.table x.sender.permit x.sender.cache x.sender.base x.dst r.done ∧
  x.z.memory = r.ram ∧ x.z.bus x.d = [] ∧ w.memory = r.ram ∧ Saved b (w.cpus i).arch ∧
  (cpu w i).regs.get .rax = BitVec.ofNat 64 r.done ∧
  (cpu w i).stopped = false ∧ (w.cpus i).arch.mode = .kernel ∧
  ((w.cpus i).arch.read .efer)[0] = true ∧
  (∃ pa, Maps space.kernel (tlb w i) (cpu w i).rip.toNat pa Isa.Syscall.Direction.leave.bytes.length ∧
    (Image.fetch w.memory pa Isa.Syscall.Direction.leave.bytes.length).map UInt8.toBitVec =
      Isa.Syscall.Direction.leave.bytes) ∧
  (∃ next, Maps space.user (space.restrict (tlb w i)) (b.isa.rip + 2).toNat next 1) ∧
  Separate space (tlb w i) x.priv ∧ SameBufferMapping space entries (tlb w i) b

def Completed (x : Context p c) (stub : Binary.Chunks) (ms : List Binary.Stub.Move)
    (number fd : X86.Val) (payload samples : List UInt8) (u : LinkedBlock.State p) : Prop :=
  let b := Binary.Stub.shuffle ms x.arch
  let i := x.i
  let r := x.copied b
  let tr := trace c i x.d samples payload
  Entered x.space x.s i x.arch stub ms x.m x.dst ∧
  Call x.space (tlb x.s i) x.s.memory b number fd payload ∧
  r.fault = none ∧ r.done = payload.length ∧
  (∃ path, Steps (Memory.semantics p .sc) x.m path { x.m with memory := r.ram } ∧
    path.length = 2 * payload.length) ∧
  (∃ used, PolledCopy.replay c i x.d x.sender r tr = some used) ∧
  observe c i x.d tr = payload ∧
  (∃ f, Steps (DMA.machine p c.bank.spec) x.z tr f ∧ f.bus x.d = [] ∧ f.memory = x.w.memory ∧
    f.devices x.d = payload.foldl (applyByte c) (x.z.devices x.d)) ∧
  (SyscallEntry.returnMachine p x.space x.cfg i).step x.w (.vis (.syscallReturn i)) u ∧
  u.memory = r.ram ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
  ((cpu u i).regs.get .rax).toNat = payload.length ∧
  buffer x.space (tlb u i) u.memory (u.cpus i).arch = some payload

/-- Construct an accepted trace from mapped buffers and sufficient readiness.
Neither an accepted capture nor equality of the observed bytes is a premise. -/
theorem execute {stub : Binary.Chunks} {ms : List Binary.Stub.Move} {site : UserCopy.Site}
    {number fd : X86.Val} {payload samples : List UInt8} (x : Context p c)
    (valid : c.valid = true) (enough : payload.length ≤ samples.countP c.ready)
    (decoded : Binary.summarize x.arch.isa.rip.toNat stub = some (.entry ms))
    (copy : UserCopy.Verified site x.m.memory)
    (call : Call x.space (tlb x.s x.i) x.s.memory (Binary.Stub.shuffle ms x.arch) number fd payload)
    (canonical : _root_.X86.canonical ((Binary.Stub.shuffle ms x.arch).isa.rip + 2) = true)
    (ready : Ready x stub (Binary.Stub.shuffle ms x.arch) site) :
    ∃ u, Completed x stub ms number fd payload samples u := by
  obtain ⟨user, live, sce, bound, target, block, ⟨entry, maps, bytes⟩, ram, sep, bounds, dst, text, table,
    alias, same, empty, exitRam, saved, result, running, kernel, enabled,
    ⟨pa, mapped, fetched⟩, ⟨next, back⟩, separate, mapping⟩ := ready
  let b := Binary.Stub.shuffle ms x.arch
  have start : Entry x.space x.s x.i x.arch stub ms entry :=
    ⟨rfl, user, live, sce, decoded, bound, target, block, maps, bytes⟩
  have ok := UserCopy.exact_copy _ x.m.memory _ (safe sep bounds)
  obtain ⟨len, srcMapped⟩ := call.readable
  obtain ⟨fault, length⟩ := ok.complete fun j hj => ⟨srcMapped j hj, dst j hj⟩
  have size := length.trans len
  have src := (source_eq x.space (tlb x.s x.i) x.m.memory b x.dst).trans
    (show buffer x.space (tlb x.s x.i) x.m.memory b = some payload by rw [ram]; exact call.source)
  let tr := trace c x.i x.d samples payload
  obtain ⟨used, replay, _⟩ := replay_generated c x.i x.d samples payload
  have accepted : PolledCopy.replay c x.i x.d x.sender (x.copied b) tr = some used := by
    unfold PolledCopy.replay CopyOut.withPayload Context.copied
    rw [CopyOut.buffered_prefix ok alias, length, src]
    exact replay
  have observed : observe c x.i x.d tr = payload := complete c x.i x.d samples payload enough
  have reported := PolledReturn.ready_count replay
  rw [observed] at reported
  obtain ⟨entered, _, _, ⟨path, physical, len⟩, _, _, _, _, f, u, dma, drained, finalRam, bank,
      ret, resumed, mode, pc, amount, _, _⟩ :=
    PolledRoundtrip.execute start x.m ram copy sep x.dst x.sender c x.d valid tr used x.z empty
      x.cfg x.w pa next bounds text table alias accepted same exitRam saved
      (result.trans (congrArg (BitVec.ofNat 64) (size.trans reported))) running kernel enabled
      canonical mapped fetched back separate (by rw [length]; exact mapping)
  rw [observed] at bank amount
  refine ⟨u, entered, call, fault, size, ⟨path, physical, len.trans (congrArg (2 * ·) size)⟩,
    ⟨used, accepted⟩, observed, ⟨f, dma, drained, finalRam, bank⟩, ret,
    resumed.trans (finalRam.trans exitRam), mode, pc, amount, ?_⟩
  rw [returned_buffer ret saved mapping, exitRam]
  unfold Context.copied buffer prefixBytes
  rw [unchanged sep bounds, ram]
  exact call.source

end Solver.EndToEnd.FullWrite
