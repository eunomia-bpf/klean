import Solver.EndToEnd.PolledRoundtrip
import Solver.EndToEnd.UserSegment

/-! Full synchronous output. A complete poll schedule must account for every
requested byte. A successful replay of a shorter prefix alone is insufficient. -/
namespace Solver.EndToEnd.FullWrite
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu code)

/-- Evidence at the trap, derived by execution from the import arguments.
The translated source read fixes the request length. -/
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

/-- A direct map for a supervisor interval and identity translations for
the rest of user RAM. The interval includes private scratch space. -/
structure Layout where
  va : Nat
  pa : Nat
  limit : Nat
  scratch : Nat
  entry : Nat
  leave : Nat

def Layout.phys (l : Layout) (pc : Nat) := l.pa + (pc - l.va)
def Layout.priv (l : Layout) : Region := fun a => decide (l.pa ≤ a.toNat ∧ a.toNat < l.limit)

def Layout.space (l : Layout) : Privilege.Space where
  kernel v := if v.addr.toNat < l.va then some v.addr else some (l.phys v.addr.toNat).toUInt64
  permitted v := decide (v.addr.toNat < l.va) && !l.priv v.addr

def Layout.dst (l : Layout) : UserCopy.Window :=
  ⟨l.va + (l.scratch - l.pa), l.space.kernel, fun _ => none, fun _ _ => true⟩

theorem Layout.separate (l : Layout) : Separate l.space (fun _ => none) l.priv := by
  intro v pa allowed hit
  simp only [space, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at allowed
  simp [space, allowed.1] at hit
  exact hit ▸ allowed.2

/-- A successful read cannot wrap: it would have to read the last
address, which is outside the user view even on a stale cache hit. -/
theorem Call.fits {l : Layout} {entries : Tlb} {ram : PhysicalMemory}
    {b : Arch.X86.State} {number fd : X86.Val} {payload : List UInt8}
    (call : Call l.space entries ram b number fd payload) (limit : l.va < 2^64) :
    (b.isa.regs.get .rsi).toNat + count b ≤ 2^64 := by
  apply Classical.byContradiction
  intro wrap
  let a := (b.isa.regs.get .rsi).toNat
  have small : a < 2^64 := (b.isa.regs.get .rsi).isLt
  change ¬ a + count b ≤ 2^64 at wrap
  have hit := call.readable.2 (2^64 - 1 - a) (by omega)
  have top : (b.isa.regs.get .rsi).toNat + (2^64 - 1 - a) = 2^64 - 1 := by
    change a + _ = _
    omega
  have denied : l.space.permitted ⟨(2^64 - 1 : Nat).toUInt64⟩ = false := by
    have eq : (2^64 - 1 : Nat).toUInt64.toNat = 2^64 - 1 := by decide
    simp only [Layout.space, show ¬ (2^64 - 1 : Nat).toUInt64.toNat < l.va by omega, decide_false, Bool.false_and]
  simp only [userWindow, UserCopy.Window.resolve, UserCopy.Window.va, top, MMU.translate,
    MMU.walk, Space.user, Space.restrict, denied] at hit
  contradiction

/-- The two sites are fetched from one executable segment of the physical
image. No execution between the landing instruction and SYSRET is implied. -/
def Layout.Text (l : Layout) (ram : PhysicalMemory) : Prop :=
  Image.fetch ram (l.phys l.entry) 4 = [0xf3, 0x0f, 0x1e, 0xfa] ∧
  Image.fetch ram (l.phys l.leave) 3 = [0x48, 0x0f, 0x07]

open Solver.Binary.Artifact in
theorem Layout.loaded {l : Layout} {f : File} {pi vi : Image.Image}
    {v r : Binary.Artifact.Mapping}
    (virt : Image.parse f.bytes false = some vi) (phys : Image.parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (bounds : v.base = l.va ∧ r.base = l.pa ∧ v.off = r.off ∧
      v.base ≤ l.entry ∧ l.entry + 4 ≤ v.base + v.len ∧
      v.base ≤ l.leave ∧ l.leave + 3 ≤ v.base + v.len ∧
      r.base ≤ l.phys l.entry ∧ l.phys l.entry + 4 ≤ r.base + r.len ∧
      r.base ≤ l.phys l.leave ∧ l.phys l.leave + 3 ≤ r.base + r.len)
    (landing : f.slice (v.off + (l.entry - v.base)) 4 = [0xf3, 0x0f, 0x1e, 0xfa])
    (returning : f.slice (v.off + (l.leave - v.base)) 3 = [0x48, 0x0f, 0x07]) :
    ∀ before, l.Text (Image.load pi before) ∧
      Image.fetch (Image.load vi before) l.entry 4 = [0xf3, 0x0f, 0x1e, 0xfa] ∧
      Image.fetch (Image.load vi before) l.leave 3 = [0x48, 0x0f, 0x07] := by
  intro before
  obtain ⟨va, pa, off, a, b, d, e, g, h, j, k⟩ := bounds
  have V := Image.load_loaded (Image.parse_check virt) before
  have P := Image.load_loaded (Image.parse_check phys) before
  refine ⟨⟨?_, ?_⟩, (fetch_slice vv vm V a b).trans landing,
    (fetch_slice vv vm V d e).trans returning⟩
  · rw [fetch_slice pv pm P g h, ← off, pa, Layout.phys, Nat.add_sub_cancel_left, ← va]
    exact landing
  · rw [fetch_slice pv pm P j k, ← off, pa, Layout.phys, Nat.add_sub_cancel_left, ← va]
    exact returning

/-- Finite checks over the proposed translation and the requested size.
They depend on neither the caller state nor the contents of scratch RAM. -/
def Layout.Valid (l : Layout) (site : UserCopy.Site) (n : Nat) (resume : X86.Val) : Prop :=
  l.va < 2^64 ∧ l.entry + 4 ≤ 2^64 ∧ l.leave + 3 ≤ 2^64 ∧
  _root_.X86.canonical (BitVec.ofNat 64 l.entry) = true ∧
  Maps l.space.kernel (fun _ => none) (BitVec.ofNat 64 l.entry).toNat (l.phys l.entry) 4 ∧
  Maps l.space.kernel (fun _ => none) (BitVec.ofNat 64 l.leave).toNat (l.phys l.leave) 3 ∧
  Maps l.space.user (l.space.restrict (fun _ => none)) resume.toNat resume.toNat 1 ∧
  l.dst.base + n ≤ 2^64 ∧
  (∀ j < n, (l.dst.resolve j).isSome) ∧
  (∀ j < n, ∀ d, l.dst.resolve j = some d → l.priv d = true) ∧
  (∀ j < n, ∀ i < j, ∀ d, l.dst.resolve i = some d → l.dst.resolve j ≠ some d) ∧
  (∀ j < n, ∀ k < 2, l.dst.resolve j ≠ some (site.text+k).toUInt64) ∧
  (∀ j < n, ∀ k < 12, l.dst.resolve j ≠ some (site.record+k).toUInt64) ∧
  (∀ j < n, ∀ k < 3, l.dst.resolve j ≠ some (l.phys l.leave+k).toUInt64)

/-- SC and device state supply their own non-RAM components. The output
uses the copy window directly. The handler still supplies its register file. -/
structure Context (p : Platform) (c : Config) where
  i : CpuId
  d : DeviceId
  layout : Layout
  s : LinkedBlock.State p
  sc : Memory.State p .sc
  device : DMA.State p c.bank.spec
  regs : X86.Regs
  cfg : Arch.X86.Config

variable {p : Platform} {c : Config}

def Context.space (x : Context p c) := x.layout.space
def Context.arch (x : Context p c) : Arch.X86.State := (x.s.cpus x.i).arch
def Context.m (x : Context p c) : Memory.State p .sc := { x.sc with memory := x.s.memory }

def Context.copied (x : Context p c) (b : Arch.X86.State) :=
  UserCopy.run (request x.space (tlb x.s x.i) b x.layout.dst) x.s.memory (count b)

def Context.z (x : Context p c) (b : Arch.X86.State) : DMA.State p c.bank.spec :=
  { x.device with memory := (x.copied b).ram }

/-- A synchronous boundary with the trap's system state and translations.
Only the supplied registers and the checked return PC replace CPU fields.
This construction does not establish that a handler reaches this site. -/
def Context.w (x : Context p c) (b : Arch.X86.State) : LinkedBlock.State p :=
  let t := Arch.X86.syscall b
  let a := { t with isa := { t.isa with regs := x.regs, rip := BitVec.ofNat 64 x.layout.leave } }
  { replaceCpu x.s x.i { x.s.cpus x.i with arch := a, control := [] } with
    memory := (x.copied b).ram }

/-- Initialize the architectural inputs of this replay once, before the
first user step. No registers are changed at either library boundary. -/
def launch (s : LinkedBlock.State p) (i : CpuId) (l : Layout) (ram : PhysicalMemory)
    (store : X86.Mem) : LinkedBlock.State p :=
  let a := (s.cpus i).arch
  let arch := { a with mode := .user, isa := { a.isa with mem := store }
                       msrFile := fun
                         | .lstar => BitVec.ofNat 64 l.entry
                         | .efer => a.read .efer ||| 1
                         | r => a.msrFile r }
  let c := { s.cpus i with arch, control := [[0xf3, 0x0f, 0x1e, 0xfa]], tlb := fun _ => none }
  { replaceCpu s i c with memory := ram }

/-- The copy determines the byte count, not the register at SYSRET.
The landing and return sites do not execute the intervening handler:
it must restore the saved frame and put that count in the result register. -/
def Ready (x : Context p c) (b : Arch.X86.State) : Prop :=
  (∀ r, r ≠ X86.GPR.rax → x.regs.get r = (Arch.X86.syscall b).isa.regs.get r) ∧
  x.regs.get .rax = BitVec.ofNat 64 (x.copied b).done

/-- Retire the first handler instruction even when it falls through to
privileged code outside the terminal-block fragment. -/
theorem enter {stub : Binary.Chunks} {ms : List Binary.Stub.Move} (x : Context p c)
    (decoded : Binary.summarize x.arch.isa.rip.toNat stub = some (.entry ms))
    {seed : LinkedBlock.State p} {ram : PhysicalMemory} {store : X86.Mem}
    {cuts : List Binary.Slice} {tr : Trace}
    (run : Steps (UserSegment.machine p x.space x.i cuts)
      (launch seed x.i x.layout ram store) tr x.s)
    (live : x.arch.isa.stopped = false)
    (installed : SyscallEntry.BoundText x.space (fun _ => none) ram
      (Binary.layout x.arch.isa.rip.toNat stub))
    (target : _root_.X86.canonical (BitVec.ofNat 64 x.layout.entry) = true)
    (mapped : Maps x.space.kernel (fun _ => none) (BitVec.ofNat 64 x.layout.entry).toNat
      (x.layout.phys x.layout.entry) 4)
    (text : x.layout.Text x.s.memory) :
    Entered x.space x.s x.i x.arch stub ms x.m x.layout.dst ∧
    _root_.X86.canonical (x.arch.read .lstar) = true := by
  obtain ⟨_, memory, cache, _, enabled⟩ := UserSegment.replay run
  obtain ⟨targetPC, blockCode⟩ := UserSegment.handler run
  have sce : (x.arch.read .efer)[0] = true :=
    enabled.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have pc : x.arch.read .lstar = BitVec.ofNat 64 x.layout.entry :=
    targetPC.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have control : code x.s x.i = [[0xf3, 0x0f, 0x1e, 0xfa]] :=
    blockCode.trans (by simp [launch, code, replaceCpu])
  have cold : tlb x.s x.i = (fun _ => none) :=
    cache.trans (by funext a; simp [launch, tlb, replaceCpu])
  have bound : SyscallEntry.BoundText x.space (tlb x.s x.i) x.s.memory
      (Binary.layout x.arch.isa.rip.toNat stub) := by rw [memory, cold]; exact installed
  have lifted := (Binary.summarize_sound decoded).2
  rw [BitVec.ofNat_toNat] at lifted
  have path := Binary.Stub.enters (g := Binary.chain x.arch.isa.rip (Binary.Stub.entry ms))
    ms x.i x.arch (List.Subset.refl _) live sce
  obtain ⟨t, run, arch, ram, cache, block⟩ :=
    SyscallEntry.translated lifted path (s := x.s) rfl bound
  let b := Binary.Stub.shuffle ms x.arch
  have rip : (cpu t x.i).rip = x.arch.read .lstar := by
    rw [cpu, arch]
    exact (SyscallEntry.shuffle_frame ms x.arch).2.1
  obtain ⟨last, fetch⟩ := TranslatedBlock.read_mapped x.s.memory mapped
  rw [text.1] at fetch
  let h := TranslatedBlock.put t x.i (LinkedBlock.Action.landing.run 4 (cpu t x.i)) [] last
  have step : (TranslatedBlock.machine p x.space.kernel x.i).step t .tau h := by
    refine ⟨rfl, ?_⟩
    rw [block, control]
    have hit : TranslatedBlock.readText x.space.kernel t.memory (tlb t x.i)
        (cpu t x.i).rip.toNat 4 = some ([0xf3, 0x0f, 0x1e, 0xfa], last) := by
      rw [ram, cache, cold, rip, pc]
      exact fetch
    change (match TranslatedBlock.readText x.space.kernel t.memory (tlb t x.i)
        (cpu t x.i).rip.toNat 4 with
      | none => True
      | some (bs, next) => match LinkedBlock.decode bs with
        | none => True
        | some a => (a.run 4 (cpu t x.i)).mem = (cpu t x.i).mem →
            h = TranslatedBlock.put t x.i (a.run 4 (cpu t x.i)) [] next)
    rw [hit]
    exact fun _ => rfl
  refine ⟨⟨t, h, run, arch, rip, ?_, ?_, ?_, ?_, ram⟩, pc ▸ target⟩
  · rw [cache, arch, request, (trapped b).2]
    rfl
  · rw [arch, (trapped b).1]
  · rw [control]
    exact Steps.single step
  · exact TranslatedBlock.code_put ..

/-- Complete older writes to this bank before issuing synchronous requests.
The initial queue may be nonempty. Its effects precede the new payload. -/
def drained (c : Config) (z : DMA.State p c.bank.spec) (d : DeviceId) : DMA.State p c.bank.spec :=
  { z with devices := DMA.update z.devices d (Bus.drain c.bank.spec (z.devices d) (z.bus d))
           bus := DMA.update z.bus d [] }

def Completed (x : Context p c) (stub : Binary.Chunks) (ms : List Binary.Stub.Move)
    (number fd : X86.Val) (payload samples : List UInt8) (u : LinkedBlock.State p) : Prop :=
  let b := Binary.Stub.shuffle ms x.arch
  let i := x.i
  let w := x.w b
  let z := x.z b
  let r := x.copied b
  let tr := trace c i x.d samples payload
  x.arch.mode = .user ∧ _root_.X86.canonical (x.arch.read .lstar) = true ∧
  Entered x.space x.s i x.arch stub ms x.m x.layout.dst ∧
  Call x.space (tlb x.s i) x.s.memory b number fd payload ∧
  r.fault = none ∧ r.done = payload.length ∧
  (∃ path, Steps (Memory.semantics p .sc) x.m path { x.m with memory := r.ram } ∧
    path.length = 2 * payload.length) ∧
  (∃ used, PolledCopy.replay c i x.d x.layout.dst r tr = some used) ∧
  observe c i x.d tr = payload ∧
  (∃ f, Steps (DMA.machine p c.bank.spec) z
      (List.replicate (z.bus x.d).length .tau ++ tr) f ∧ f.bus x.d = [] ∧ f.memory = w.memory ∧
    f.devices x.d = payload.foldl (applyByte c) ((drained c z x.d).devices x.d)) ∧
  (SyscallEntry.returnMachine p x.space x.cfg i).step w (.vis (.syscallReturn i)) u ∧
  u.memory = r.ram ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
  ((cpu u i).regs.get .rax).toNat = payload.length ∧
  userRead x.space (tlb x.s i) r.ram = userRead x.space (tlb x.s i) x.s.memory ∧
  buffer x.space (tlb u i) u.memory (u.cpus i).arch = some payload

theorem direct (dst : UserCopy.Window) {n : Nat} (fit : dst.base + n ≤ 2^64) :
    CopyOut.Alias dst.table dst.permit dst.cache dst.base dst n := by
  refine ⟨fit, fun j _ b hit => ?_⟩
  simp only [UserCopy.Window.resolve, UserCopy.Window.va] at hit
  cases h : (MMU.translate dst.table dst.cache ⟨(dst.base + j).toUInt64⟩).1 with
  | none => rw [h] at hit; contradiction
  | some a =>
    rw [h] at hit
    by_cases allow : dst.permit (dst.base + j).toUInt64 a = true
    · simp only [Option.bind_eq_bind, Option.bind_some, guard, allow, ↓reduceIte, pure, Option.some.injEq] at hit
      subst a
      exact ⟨rfl, allow⟩
    · simp only [Option.bind_eq_bind, Option.bind_some, guard, allow] at hit
      contradiction

theorem shuffle_efer (ms : List Binary.Stub.Move) (a : Arch.X86.State) :
    (Binary.Stub.shuffle ms a).read .efer = a.read .efer := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨_, _, act, _⟩
    cases act <;> exact ih _

/-- Generate the accepted capture, run the physical copy and device, and
return through the instruction preserved in the same RAM. -/
theorem execute {stub : Binary.Chunks} {ms : List Binary.Stub.Move} {site : UserCopy.Site}
    {number fd : X86.Val} {payload samples : List UInt8} (x : Context p c)
    (valid : c.valid = true) (enough : payload.length ≤ samples.countP c.ready)
    (decoded : Binary.summarize x.arch.isa.rip.toNat stub = some (.entry ms))
    {seed wrapper : LinkedBlock.State p} {image : PhysicalMemory} {store : X86.Mem}
    {cuts route : List Binary.Slice} {tr : Trace}
    (left : Steps (UserSegment.machine p x.space x.i cuts)
      (launch seed x.i x.layout image store) tr wrapper)
    (follow : UserSegment.follow x.i route wrapper = some x.s)
    (copy : UserCopy.Verified site image)
    (routeText : SyscallEntry.BoundText x.space (fun _ => none) image route)
    (installed : SyscallEntry.BoundText x.space (fun _ => none) image
      (Binary.layout x.arch.isa.rip.toNat stub))
    (descriptor : (cpu wrapper x.i).regs.get .rdi = fd)
    (source : buffer x.space (tlb wrapper x.i) wrapper.memory (wrapper.cpus x.i).arch = some payload)
    (transfer : ∀ (a : _root_.X86.Cpu) (z : Arch.X86.State), a.regs.get .rdi = fd →
      (a.regs.get .rdx).toNat = payload.length →
      route.foldl UserSegment.project { a with rip := 0 } = { z.isa with rip := 0 } →
      z.isa.stopped = false ∧ SyscallEntry.args (Binary.Stub.shuffle ms z) =
        (number, fd, a.regs.get .rsi, a.regs.get .rdx))
    (canonical : _root_.X86.canonical ((Binary.Stub.shuffle ms x.arch).isa.rip + 2) = true)
    (text : x.layout.Text image)
    (layout : x.layout.Valid site payload.length ((Binary.Stub.shuffle ms x.arch).isa.rip + 2))
    (ready : Ready x (Binary.Stub.shuffle ms x.arch)) :
    Steps (UserSegment.machine p x.space x.i (cuts ++ route))
      (launch seed x.i x.layout image store) (tr ++ List.replicate route.length .tau) x.s ∧
    ∃ u, Completed x stub ms number fd payload samples u := by
  let b := Binary.Stub.shuffle ms x.arch
  let dst := x.layout.dst
  let r := x.copied b
  let w := x.w b
  obtain ⟨_, ramW, cacheW, _⟩ := UserSegment.replay left
  have initial : tlb (launch seed x.i x.layout image store) x.i = (fun _ => none) := by
    funext a; simp [launch, tlb, replaceCpu]
  have boundW : SyscallEntry.BoundText x.space (tlb wrapper x.i) wrapper.memory route := by
    rw [cacheW, initial, ramW]
    exact routeText
  obtain ⟨right, effect⟩ := UserSegment.follow_sound (cuts := cuts ++ route)
    follow boundW (fun _ h => List.mem_append_right _ h)
  have run := (UserSegment.append_cuts route left).trans right
  refine ⟨run, ?_⟩
  obtain ⟨_, memory, cache, mode, enabled⟩ := UserSegment.replay run
  change x.s.memory = image at memory
  rw [← memory] at copy text
  have user : x.arch.mode = .user := mode.trans (by simp [launch, replaceCpu])
  have sce : (x.arch.read .efer)[0] = true :=
    enabled.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have cold := cache.trans initial
  have n : ((cpu wrapper x.i).regs.get .rdx).toNat = payload.length := by
    have read := source
    unfold buffer prefixBytes at read
    simpa [count, cpu] using (read_range read).1
  obtain ⟨live, args⟩ := transfer (cpu wrapper x.i) x.arch descriptor n effect
  simp only [SyscallEntry.args, Prod.mk.injEq] at args
  obtain ⟨num, desc, addr, size⟩ := args
  obtain ⟨_, ram, same, _⟩ := UserSegment.replay right
  have call : Call x.space (tlb x.s x.i) x.s.memory b number fd payload := by
    refine ⟨num, desc, ?_⟩
    unfold b buffer prefixBytes count
    rw [addr, size, ram, same]
    exact source
  obtain ⟨len, srcMapped⟩ := call.readable
  rw [← len] at layout
  obtain ⟨limit, _, _, target, mapped, leave, back, fit, mappedDst, owned, distinct, codeSafe, table, retSafe⟩ := layout
  obtain ⟨entered, entryPC⟩ := enter x decoded run live installed target mapped text
  obtain ⟨frame, result⟩ := ready
  have sep : Separate x.space (tlb x.s x.i) x.layout.priv := by
    rw [cold]; exact x.layout.separate
  have bounds : CopyBounds x.layout.priv b dst :=
    ⟨call.fits limit, fit, owned, fun i j d lt hj => distinct j hj i lt d⟩
  have ok := UserCopy.exact_copy _ x.s.memory _ (safe sep bounds)
  obtain ⟨fault, length⟩ := ok.complete fun j hj => ⟨srcMapped j hj, mappedDst j hj⟩
  have size := length.trans len
  have alias := direct dst (n := r.done) (by unfold r Context.copied; rw [length]; exact fit)
  have src := (source_eq x.space (tlb x.s x.i) x.s.memory b dst).trans call.source
  let tr := trace c x.i x.d samples payload
  obtain ⟨used, replay, _⟩ := replay_generated c x.i x.d samples payload
  have accepted : PolledCopy.replay c x.i x.d dst r tr = some used := by
    unfold PolledCopy.replay CopyOut.withPayload
    erw [CopyOut.buffered_prefix ok alias, length, src]
    exact replay
  have observed : observe c x.i x.d tr = payload := complete c x.i x.d samples payload enough
  have flush := DMA.flush_queue (x.z b) x.d
  have empty : (drained c (x.z b) x.d).bus x.d = [] := by simp [drained, DMA.update]
  obtain ⟨_, _, ⟨path, physical, steps⟩, _, rest, _, _, f, dma, drained, ram, bank, returns⟩ :=
    PolledReturn.execute x.m x.i copy sep bounds codeSafe table c x.d valid dst tr used
      alias accepted (drained c (x.z b) x.d) rfl empty
  have saved : Saved b (w.cpus x.i).arch := by
    simp only [w, Context.w, replaceCpu, ↓reduceIte]; exact frame
  have amount : (cpu w x.i).regs.get .rax = BitVec.ofNat 64 (observe c x.i x.d tr).length := by
    rw [observed, ← size]
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]; exact result
  have cache : tlb w x.i = tlb x.s x.i := by
    funext v; simp [tlb, w, Context.w, replaceCpu]
  have mapping : SameBufferMapping x.space (tlb x.s x.i) (tlb w x.i) b := by
    rw [cache]; exact fun _ _ => rfl
  have bytes : Image.fetch w.memory (x.layout.phys x.layout.leave) 3 = [0x48, 0x0f, 0x07] :=
    (UserCopy.preserved ok retSafe).trans text.2
  have active : (cpu w x.i).stopped = false := by
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]
    exact (SyscallEntry.shuffle_frame ms x.arch).2.2.trans live
  have pc : (cpu w x.i).rip = BitVec.ofNat 64 x.layout.leave := by
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]
  obtain ⟨u, ret, mode, resumed, countEq, _⟩ := returns x.cfg w ram.symm saved amount active
    (by simp only [w, Context.w, replaceCpu, ↓reduceIte]; rfl)
    (by simp only [w, Context.w, replaceCpu, ↓reduceIte]
        change (b.read .efer)[0] = true
        rw [shuffle_efer]; exact sce)
    canonical (x.layout.phys x.layout.leave) (b.isa.rip + 2).toNat
    (by rw [pc, cache, cold]; exact leave)
    (by change (Image.fetch w.memory _ 3).map _ = _; rw [bytes]; rfl)
    (by rw [cache, cold]; exact back) (by rw [cache]; exact sep)
    (by erw [length]; exact mapping)
  rw [observed] at bank countEq
  refine ⟨u, user, entryPC, entered, call, fault, size,
    ⟨path, physical, steps.trans (congrArg (2 * ·) size)⟩, ⟨used, accepted⟩, observed,
    ⟨f, flush.trans dma, drained, ram, bank⟩, ret, ?_, mode, resumed, countEq, unchanged sep bounds _, ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := ret
    rfl
  · rw [returned_buffer ret saved mapping]
    change buffer x.space (tlb x.s x.i) r.ram b = _
    unfold buffer prefixBytes r Context.copied
    rw [unchanged sep bounds]
    exact call.source

end Solver.EndToEnd.FullWrite
