import Solver.EndToEnd.FullWrite
import Solver.EndToEnd.UserSegment
import Solver.Certificate.LinkedArrayReloc

/-! A selected application entry, a client call through an installed import
and two translated system calls. User stores reach RAM through the user view.
The kernel handler runs its decoded save, dispatch, exit work and restore; only
the system call service is assumed to follow the calling convention.
The client and library replays and the application path before them remain
explicit hypotheses. The caller's comparison of the returned count is replayed
from its own bytes; the paths into and out of it are still hypotheses. Termination after the second trap is outside the
statement. -/
namespace Solver.EndToEnd.LinkedWrite
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath FullWrite
open Solver.Binary.Artifact Solver.Certificate.LinkedArray
open LinkedBlock (cpu mirror)
open TranslatedBlock (tlb)

structure Fragment where
  pc : Nat
  chunks : Binary.Chunks

def Fragment.moves (f : Fragment) (bias : Nat) : List Binary.Stub.Move :=
  match Binary.summarize (bias + f.pc) f.chunks with
  | some (.entry ms) => ms
  | _ => []

/-- Bind the entire proposed instruction sequence to the same executable
mapping as the imported definition. Replay at the proposed runtime PC. -/
structure Checked (lib : File) (text : Binary.Artifact.Mapping) (bias : Nat)
    (f : Fragment) : Prop where
  low : text.base ≤ f.pc
  high : f.pc + f.chunks.flatten.length ≤ text.base + text.len
  bytes : lib.slice (text.off + (f.pc - text.base)) f.chunks.flatten.length = f.chunks.flatten
  decoded : Binary.summarize (bias + f.pc) f.chunks = some (.entry (f.moves bias))

/-- A move advances RIP by its decoded length even when it writes the
virtual stack. SYSCALL saves the address after its two-byte encoding. -/
def Fragment.resume (f : Fragment) (bias : Nat) : X86.Val :=
  (f.moves bias).foldl (fun pc m => pc + BitVec.ofNat 64 m.len)
    (BitVec.ofNat 64 (bias + f.pc)) + 2

theorem shuffle_pc (ms : List Binary.Stub.Move) (a : Arch.X86.State) :
    (Binary.Stub.shuffle ms a).isa.rip =
      ms.foldl (fun pc m => pc + BitVec.ofNat 64 m.len) a.isa.rip := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨sz, reg, act, len⟩
    cases act <;> exact ih _

theorem Fragment.resume_eq {f : Fragment} {bias : Nat} {a : Arch.X86.State}
    (pc : a.isa.rip.toNat = bias + f.pc) :
    (Binary.Stub.shuffle (f.moves bias) a).isa.rip + 2 = f.resume bias := by
  rw [shuffle_pc, Fragment.resume, ← pc, BitVec.ofNat_toNat]
  rfl

structure Invocation where
  number : X86.Val
  fd : X86.Val
  exitNumber : X86.Val
  payload : List UInt8
  samples : List UInt8
  output : Fragment
  finish : Fragment

/-- Register sources before the library's decoded shuffle. -/
structure Inputs where
  number : X86.GPR
  fd : X86.GPR
  address : X86.GPR
  length : X86.GPR

def Inputs.read (r : Inputs) (a : Arch.X86.State) :=
  (a.isa.regs.get r.number, a.isa.regs.get r.fd, a.isa.regs.get r.address, a.isa.regs.get r.length)

variable {p : Platform} {c : Config}

/-- Install the file-backed executable range at the observed bias, leaving
the rest of the client store intact. The physical kernel loads last. -/
def provider (lib : File) (text : Binary.Artifact.Mapping) (bias : Nat)
    (prior : PhysicalMemory) : PhysicalMemory := fun a =>
  let base := bias + text.base
  if base ≤ a.toNat ∧ a.toNat < base + text.len then
    lib.data.read (text.off + (a.toNat - base))
  else prior a

/-- A finite byte check, independent of the client's initial store. -/
def installedCuts (l : Layout) (pi : Image.Image) (lib : File)
    (text : Binary.Artifact.Mapping) (bias : Nat) (cuts : List Binary.Slice) : Prop :=
  ∀ x ∈ cuts,
    TranslatedBlock.Maps l.space.user (l.space.restrict (fun _ => none)) x.pc x.pc x.bytes.length ∧
    ∀ j (hj : j < x.bytes.length),
      let a := (x.pc + j).toUInt64.toNat
      (Image.find pi a).isNone ∧ bias + text.base ≤ a ∧ a < bias + text.base + text.len ∧
      lib.data.read (text.off + (a - (bias + text.base))) = x.bytes[j]

/-- Client instructions survive all relocation orders, the provider overlay
and the physical image. Only file bytes of an executable segment qualify. -/
def clientCuts (l : Layout) (pi : Image.Image) (client : File)
    (code text : Binary.Artifact.Mapping) (bias : Nat) (rows : List Binary.Import.Row)
    (cuts : List Binary.Slice) : Prop :=
  ∀ x ∈ cuts,
    TranslatedBlock.Maps l.space.user (l.space.restrict (fun _ => none)) x.pc x.pc x.bytes.length ∧
    ∀ j (hj : j < x.bytes.length),
      let a := (x.pc + j).toUInt64
      (Image.find pi a.toNat).isNone ∧ ¬ (bias + text.base ≤ a.toNat ∧
        a.toNat < bias + text.base + text.len) ∧
      (∀ r ∈ rows, a.toBitVec ∉ X86.Mem.span .q (BitVec.ofNat 64 r.site)) ∧
      code.base ≤ a.toNat ∧ a.toNat < code.base + code.len ∧
      client.data.read (code.off + (a.toNat - code.base)) = x.bytes[j]

theorem bindClient {l : Layout} {pi img : Image.Image} {client : File}
    {code text : Binary.Artifact.Mapping} {bias : Nat} {rows order : List Binary.Import.Row}
    {cuts : List Binary.Slice} {store : X86.Mem}
    (ok : code.ok client) (mem : code.segment client ∈ img.segments)
    (loaded : Image.Loaded img (mirror store)) (perm : rows.Perm order)
    (checked : clientCuts l pi client code text bias rows cuts) (lib : File)
    {keep : Region} (cover : ∀ a : PhysAddr, code.base ≤ a.toNat →
      a.toNat < code.base + code.len → keep a = true) :
    UserSegment.Frozen keep l.space (fun _ => none)
      (Image.load pi (provider lib text bias (mirror (install store (BitVec.ofNat 64 bias) order))))
      cuts := by
  intro x hx
  obtain ⟨mapped, bytes⟩ := checked x hx
  refine ⟨x.pc, mapped, Image.fetch_of_bytes fun j hj => ?_, fun j hj => by
    obtain ⟨_, _, _, lo, hi, _⟩ := bytes j hj
    exact cover _ lo hi⟩
  let a := (x.pc + j).toUInt64
  obtain ⟨free, outside, apart, lo, hi, byte⟩ := bytes j hj
  have covers : (code.segment client).covers a.toNat = true := by
    change (decide (code.base ≤ a.toNat) && decide (a.toNat < code.base + code.size)) = true
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,
      decide_eq_true (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left ok.2 _))⟩
  have src := loaded _ mem _ covers
  rw [UInt64.ofNat_toNat, Binary.Artifact.Mapping.segment,
    File.segment_byte _ _ _ _ _ _ _ ok.1 lo hi] at src
  simp only [Image.load, Option.isNone_iff_eq_none.mp free, provider, ite_eq_right outside]
  have same := install_frame store (BitVec.ofNat 64 bias) order a.toBitVec
    (fun r hr => apart r (perm.mem_iff.mpr hr))
  exact (congrArg UInt8.ofBitVec same).trans (src.trans byte)

def installedText (l : Layout) (pi : Image.Image) (lib : File)
    (text : Binary.Artifact.Mapping) (bias : Nat) (f : Fragment) : Prop :=
  installedCuts l pi lib text bias (Binary.layout (bias + f.pc) f.chunks)

theorem bindCuts {l : Layout} {pi : Image.Image} {lib : File}
    {text : Binary.Artifact.Mapping} {bias : Nat} {xs : List Binary.Slice}
    (checked : installedCuts l pi lib text bias xs) (prior : PhysicalMemory)
    {keep : Region} (cover : ∀ a : PhysAddr, bias + text.base ≤ a.toNat →
      a.toNat < bias + text.base + text.len → keep a = true) :
    UserSegment.Frozen keep l.space (fun _ => none)
      (Image.load pi (provider lib text bias prior)) xs := by
  intro x hx
  obtain ⟨mapped, bytes⟩ := checked x hx
  refine ⟨x.pc, mapped, Image.fetch_of_bytes fun j hj => ?_, fun j hj => by
    obtain ⟨_, lo, hi, _⟩ := bytes j hj
    exact cover _ lo hi⟩
  obtain ⟨free, lo, hi, byte⟩ := bytes j hj
  simp only [Image.load, Option.isNone_iff_eq_none.mp free, provider, ite_eq_left (And.intro lo hi)]
  exact byte

theorem bindText {l : Layout} {pi : Image.Image} {lib : File}
    {text : Binary.Artifact.Mapping} {bias : Nat} {f : Fragment}
    (checked : installedText l pi lib text bias f) (prior : PhysicalMemory)
    {keep : Region} (cover : ∀ a : PhysAddr, bias + text.base ≤ a.toNat →
      a.toNat < bias + text.base + text.len → keep a = true) :
    UserSegment.Frozen keep l.space (fun _ => none)
      (Image.load pi (provider lib text bias prior)) (Binary.layout (bias + f.pc) f.chunks) :=
  bindCuts checked prior cover

/-- An unchanged translated view preserves every bound instruction,
including cuts crossing page boundaries. -/
theorem preserve_text {space : Privilege.Space} {entries : Tlb} {m n : PhysicalMemory}
    {cuts : List Binary.Slice} {keep : Region}
    (same : userRead space entries n = userRead space entries m)
    (bound : UserSegment.Frozen keep space entries m cuts) :
    UserSegment.Frozen keep space entries n cuts := by
  intro x hx
  obtain ⟨pa, mapped, bytes, kept⟩ := bound x hx
  refine ⟨pa, mapped, Eq.trans (Image.fetch_congr ?_) bytes, kept⟩
  intro j hj
  have read := congrFun same ⟨(x.pc + j).toUInt64⟩
  rw [userRead, userRead, mapped j hj] at read
  exact Option.some.inj read

/-- Write-protected frames: the supervisor interval, the installed library
text and the client's executable segment. -/
def textFrames (l : Layout) (text code : Binary.Artifact.Mapping) (bias : Nat) : Region := fun a =>
  l.priv a || decide (bias + text.base ≤ a.toNat ∧ a.toNat < bias + text.base + text.len) ||
    decide (code.base ≤ a.toNat ∧ a.toNat < code.base + code.len)

theorem lookup_target {slot pc kind target : Nat} {bytes : List UInt8}
    (row : UserCopy.lookup slot pc kind bytes = some target) : target < 2^64 := by
  unfold UserCopy.lookup at row
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at row
  obtain ⟨_, _, _, ok, rfl⟩ := row
  simp only [guard] at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · cases ok

export FullWrite (launch)

/-- Client registers naming the payload before the call sequence. -/
structure Payload where
  address : X86.GPR
  length : X86.GPR

/-- Only the payload bytes are required, named by the client's own registers
and read from the RAM which the kernel will copy, after the user stores of the
replayed path. The descriptor comes from the decoded instructions. -/
def Prepared (x : Context p c) (v : Invocation) (src : Payload) (s : LinkedBlock.State p)
    (ram : PhysicalMemory) : Prop :=
  (List.range ((cpu s x.i).regs.get src.length).toNat).mapM (fun j =>
    userRead x.space (tlb s x.i) ram
      ⟨(((cpu s x.i).regs.get src.address).toNat + j).toUInt64⟩) = some v.payload

/-- For every input CPU the client sequence sets the descriptor and passes
the named payload registers as the second and third arguments. -/
def Supplies (setup : List Binary.Slice) (src : Payload) (v : Invocation) : Prop :=
  ∀ a : _root_.X86.Cpu,
    let t := setup.foldl UserSegment.project { a with rip := 0 }
    t.regs.get .rdi = v.fd ∧ t.regs.get .rsi = a.regs.get src.address ∧
    t.regs.get .rdx = a.regs.get src.length

/-- Replaying the client sequence yields both import-time facts. -/
theorem supply {x : Context p c} {v : Invocation} {src : Payload} {setup cuts : List Binary.Slice}
    {s t : LinkedBlock.State p} {keep : Region} {ram : PhysicalMemory}
    (supplies : Supplies setup src v)
    (follow : UserSegment.follow x.space keep x.i setup s = some t)
    (bound : UserSegment.Frozen keep x.space (tlb s x.i) s.memory setup)
    (ready : Prepared x v src s ram) :
    Steps (UserSegment.machine p x.space x.i (cuts ++ setup) keep) s
      (List.replicate setup.length .tau) t ∧
    (cpu t x.i).regs.get .rdi = v.fd ∧
    buffer x.space (tlb t x.i) ram (t.cpus x.i).arch = some v.payload := by
  obtain ⟨run, effect⟩ := UserSegment.follow_sound (cuts := cuts ++ setup) follow bound
    (fun _ h => List.mem_append_right _ h)
  obtain ⟨cache, _⟩ := UserSegment.replay run
  have facts := supplies (cpu s x.i)
  dsimp only at facts
  rw [effect] at facts
  obtain ⟨descriptor, address, length⟩ := facts
  change (cpu t x.i).regs.get .rsi = _ at address
  change (cpu t x.i).regs.get .rdx = _ at length
  refine ⟨run, descriptor, ?_⟩
  unfold buffer prefixBytes count
  change (List.range ((cpu t x.i).regs.get .rdx).toNat).mapM (fun j =>
    userRead x.space (tlb t x.i) ram
      ⟨(((cpu t x.i).regs.get .rsi).toNat + j).toUInt64⟩) = _
  rw [address, length, cache]
  exact ready

/-- A property of the decoded route for every input CPU. The projection
is used only after replay establishes that the actual branches followed it. -/
def Forwards (route : List Binary.Slice) (r : Inputs) (v : Invocation) : Prop :=
  ∀ a : _root_.X86.Cpu, a.regs.get .rdi = v.fd →
    let t := route.foldl UserSegment.project { a with rip := 0 }
    t.stopped = false ∧ t.regs.get r.number = v.number ∧ t.regs.get r.fd = a.regs.get .rdi ∧
    t.regs.get r.address = a.regs.get .rsi ∧ t.regs.get r.length = a.regs.get .rdx

/-- Installed instructions at both ends of the caller path. The middle
may cross images, return through the stack, and branch on runtime data. -/
structure ReturnRoute where
  resume : Binary.Slice
  transfer : Binary.Slice

def ReturnRoute.Checked (q : ReturnRoute) (v : Invocation) (bias : Nat) : Prop :=
  q.resume.pc = (v.output.resume bias).toNat ∧
  (∃ op, Binary.decode q.resume.bytes = some (.user op) ∧
    ∀ a : _root_.X86.Cpu, (_root_.X86.step op a).mem = a.mem) ∧
  UserSegment.Lands q.transfer [] (bias + v.finish.pc)

/-! ### The caller's comparison of the returned count, from its bytes -/

/-- Registers at the caller's comparison: the returned count and the requested
count are one value, and every other register is arbitrary. -/
def statusStart (pc : Nat) : Dispatch.Sym :=
  { pc := BitVec.ofNat 64 pc, regs := [(.rax, some .count), (.r15, some .count)], cells := [] }

/-- A finite check of the fetched instructions: replay from equal counts takes
every branch along the proposed cuts and leaves zero in the status register. -/
def StatusChecked : List Binary.Slice → Prop
  | [] => False
  | q :: qs => (∀ x ∈ q :: qs, Dispatch.masked x = false) ∧
    (Dispatch.symRun ⟨[], [], [], 0⟩ (q :: qs) (statusStart q.pc)).bind (·.get .rbp) =
      some (.lit 0)

instance : ∀ cuts, Decidable (StatusChecked cuts)
  | [] => isFalse id
  | _ :: _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem exec_run {cuts : List Binary.Slice} (plain : ∀ x ∈ cuts, Dispatch.masked x = false)
    (a : _root_.X86.Cpu) : Dispatch.exec cuts a = UserSegment.run cuts a := by
  induction cuts generalizing a with
  | nil => rfl
  | cons q qs ih =>
    have rest := ih (fun x hx => plain x (.tail _ hx))
    simp only [Dispatch.exec, Dispatch.kstep, UserSegment.run, plain q (.head _),
      Bool.false_eq_true, ↓reduceIte]
    split <;> try rfl
    cases Binary.decode q.bytes with
    | none => rfl
    | some i => cases i <;> first | exact rest _ | rfl

/-- The decoded comparison runs from any live CPU at its first instruction
whose result and requested count agree, and it computes status zero. -/
theorem StatusChecked.zero {q : Binary.Slice} {qs : List Binary.Slice}
    (checked : StatusChecked (q :: qs)) (a : _root_.X86.Cpu) (live : a.stopped = false)
    (at_ : a.rip.toNat = q.pc) {count : X86.Val} (result : a.regs.get .rax = count)
    (requested : a.regs.get .r15 = count) :
    ∃ b, UserSegment.run (q :: qs) a = some b ∧ b.regs.get .rbp = 0 := by
  obtain ⟨plain, replayed⟩ := checked
  rw [Option.bind_eq_some_iff] at replayed
  obtain ⟨last, path, status⟩ := replayed
  let e : Dispatch.Env := ⟨a.regs, a.mem, a.gsBase, 0, count⟩
  have sound : Dispatch.Sound e ⟨[], [], [], 0⟩ :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), Nat.zero_le _⟩
  have models : Dispatch.Models e ⟨[], [], [], 0⟩ (statusStart q.pc) a := by
    refine ⟨?_, live, rfl, fun r t h => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h)⟩
    · change a.rip = BitVec.ofNat 64 q.pc
      rw [← at_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have unfolded : (statusStart q.pc).get r =
          if r = .rax then some .count else if r = .r15 then some .count else some (.reg r) := by
        cases r <;> rfl
      rw [unfolded] at h
      split at h
      · rename_i eq
        subst r
        cases h
        exact result
      · split at h
        · rename_i eq
          subst r
          cases h
          exact requested
        · cases h
          rfl
  obtain ⟨b, ran, final⟩ := Dispatch.symRun_sound models sound path
  exact ⟨b, (exec_run plain a).symm.trans ran, final.regs _ _ status⟩

/-- What the runtime still owes around the decoded comparison: a replayable
return path which preserves the result and the requested count, and a cleanup
and exit path which carries the computed status into the first argument. The
status itself is not an input. -/
def Continuation (x : Context p c) (q : ReturnRoute) (v : Invocation)
    (status : List Binary.Slice) (keep : Region) (u : LinkedBlock.State p) : Prop :=
  ∃ before after y w z, UserSegment.Frozen keep x.space (tlb u x.i) u.memory (before ++ after) ∧
    UserSegment.follow x.space keep x.i (q.resume :: before) u = some y ∧
    (cpu y x.i).regs.get .rax = (cpu u x.i).regs.get .rax ∧
    (cpu y x.i).regs.get .r15 = BitVec.ofNat 64 v.payload.length ∧
    UserSegment.follow x.space keep x.i status y = some w ∧
    UserSegment.follow x.space keep x.i (after ++ [q.transfer]) w = some z ∧
    (cpu z x.i).regs.get .rdi = (cpu w x.i).regs.get .rbp

/-- SYSRET supplies the running CPU. Fetch and execute the first instruction
even without a witness for the caller's stack or subsequent branches. -/
theorem resume_step {q : ReturnRoute} {v : Invocation} {bias : Nat}
    {space : Privilege.Space} {cfg : Arch.X86.Config} {i : CpuId} {w u : LinkedBlock.State p}
    (checked : q.Checked v bias)
    (ret : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u)
    (pc : (cpu u i).rip = v.output.resume bias)
    (bound : SyscallEntry.BoundText space (tlb u i) u.memory [q.resume]) (keep : Region) :
    ∃ t, Steps (UserSegment.machine p space i [q.resume] keep) u [.tau] t := by
  obtain ⟨start, ⟨op, dec, quiet⟩, _⟩ := checked
  have at_ : (cpu u i).rip.toNat = q.resume.pc := (congrArg BitVec.toNat pc).trans start.symm
  obtain ⟨pa, maps, bytes⟩ := bound _ (.head _)
  obtain ⟨last, got⟩ := TranslatedBlock.read_mapped u.memory maps
  rw [bytes, ← at_] at got
  have stepped : UserSegment.next space keep i op u =
      some (UserSegment.advance i u op u.memory) := by
    rw [UserSegment.next, quiet, UserSegment.store_self]
    rfl
  exact ⟨_, Steps.single ⟨op, ⟨_, .head _, at_.symm, _, last, got, dec⟩,
    UserSegment.return_live ret, rfl, stepped⟩⟩

def ExitRequest (x : Context p c) (q : ReturnRoute)
    (v : Invocation) (bias : Nat) (keep : Region) (u : LinkedBlock.State p) : Prop :=
  ∃ middle y z,
    let cuts := q.resume :: middle ++ [q.transfer]
    Steps (UserSegment.machine p x.space x.i cuts keep) u
      (List.replicate cuts.length .tau) y ∧
    (y.cpus x.i).arch.mode = .user ∧
    Steps (SyscallEntry.stubMachine p x.space (tlb y x.i)
      (Binary.layout (bias + v.finish.pc) v.finish.chunks)) y
      (List.replicate (v.finish.moves bias).length .tau ++
        [.vis (.syscallEnter x.i v.exitNumber.toNat)]) z ∧
    (z.cpus x.i).arch.mode = .kernel ∧ (cpu z x.i).regs.get .rdi = 0

/-- The dispatch and import reads use the same post-installation store.
One replay covers the client call sequence and the library route to the
output stub. The return to the final stub is supplied separately. -/
def Certificate (client lib kernel : File) (img : Image.Image)
    (array : Symbol) (targets : List Symbol) (idx : Fin targets.length)
    (rows : List Binary.Import.Row) (row : Binary.Import.Row)
    (site : UserCopy.Site) (bias : Nat) (r : Inputs) (v : Invocation) (device : Config)
    (l : Layout) (setup route : List Binary.Slice) (src : Payload) (q : ReturnRoute)
    (h : Handler) (k : Dispatch.Code) (status : List Binary.Slice) : Prop :=
  UserCopy.Receipt kernel site ∧
  h.Checked ∧ h.Placed l ∧ k.Checked h v.number ∧ k.Placed l ∧
  _root_.X86.canonical (v.output.resume bias) = true ∧
  (∀ a, SyscallEntry.args (Binary.Stub.shuffle (v.output.moves bias) a) = r.read a) ∧
  (∀ i d, observe device i d (trace device i d v.samples v.payload) = v.payload) ∧
  ∃ pi text code, Image.parse kernel.bytes true = some pi ∧
  (∀ before, l.Text (Image.load pi before) ∧ h.Text l (Image.load pi before) ∧
    k.Text l (Image.load pi before)) ∧
  l.Valid site v.payload.length (v.output.resume bias) ∧
  installedText l pi lib text bias v.output ∧ installedText l pi lib text bias v.finish ∧
  installedCuts l pi lib text bias route ∧ Forwards route r v ∧
  route.head?.map (·.pc) = some (bias + row.pc) ∧ Supplies setup src v ∧
  (code.ok client ∧ code.segment client ∈ img.segments ∧
    clientCuts l pi client code text bias rows setup) ∧
  installedCuts l pi lib text bias [q.resume, q.transfer] ∧ q.Checked v bias ∧
  StatusChecked status ∧ clientCuts l pi client code text bias rows status ∧
  (∀ s ∈ status, targets[idx].addr ≤ s.pc ∧
    s.pc + s.bytes.length ≤ targets[idx].addr + targets[idx].size) ∧
  ∀ (prior : X86.Mem) (order : List Binary.Import.Row), rows.Perm order →
    let m := install (LinkedPointer.store img prior) (BitVec.ofNat 64 bias) order
    let app := (layout array.addr targets.length).load (mirror m) idx.val
    let fn := m.readSize .q (BitVec.ofNat 64 row.site)
    app = targets[idx].addr ∧ targets[idx].matches client true = true ∧
    fn = BitVec.ofNat 64 bias + BitVec.ofNat 64 row.pc ∧
    Binary.Import.Receipt client lib text row ∧
    Checked lib text bias v.output ∧ Checked lib text bias v.finish ∧
    ∀ (p : Platform) (env : Context p device) (cuts : List Binary.Slice)
        (seed entry : LinkedBlock.State p) (first : Trace),
      let x := { env with layout := l }
      let keep := textFrames l text code bias
      let start := launch seed x.i l (Image.load pi (provider lib text bias (mirror m))) m
      let b := Binary.Stub.shuffle (v.output.moves bias) x.arch
      (cpu start x.i).rip.toNat = app →
      Steps (UserSegment.machine p x.space x.i cuts keep) start first entry →
      UserSegment.follow x.space keep x.i (setup ++ route) entry = some x.s →
      x.arch.isa.rip.toNat = bias + v.output.pc → Prepared x v src entry x.s.memory →
      Handled x b h k →
      (cpu start x.i).rip.toNat = targets[idx].addr ∧
      (∃ wrapper, UserSegment.follow x.space keep x.i setup entry = some wrapper ∧
        (cpu wrapper x.i).rip = BitVec.ofNat 64 bias + BitVec.ofNat 64 row.pc ∧
        (cpu wrapper x.i).regs.get .rdi = v.fd) ∧
      Steps (UserSegment.machine p x.space x.i (cuts ++ setup ++ route) keep) start
        (first ++ List.replicate setup.length .tau ++ List.replicate route.length .tau) x.s ∧
      ∃ u, Completed x v.output.chunks (v.output.moves bias) v.number v.fd v.payload v.samples u ∧
        (cpu u x.i).rip = v.output.resume bias ∧
        (∃ t, Steps (UserSegment.machine p x.space x.i [q.resume] keep) u [.tau] t) ∧
        (Continuation x q v status keep u → ExitRequest x q v bias keep u)

theorem linked {client lib kernel : File} {img : Image.Image}
    {array : Symbol} {targets : List Symbol} (idx : Fin targets.length)
    {rows : List Binary.Import.Row} {row : Binary.Import.Row} {text : Binary.Artifact.Mapping}
    {site : UserCopy.Site} {bias : Nat} {r : Inputs} {v : Invocation}
    {l : Layout} {pi : Image.Image}
    (dispatch : Preserved client lib img array targets rows)
    (slots : Installed client lib rows) (member : row ∈ rows)
    (binding : Binary.Import.Receipt client lib text row)
    (copy : UserCopy.Receipt kernel site)
    (out : Checked lib text bias v.output) (last : Checked lib text bias v.finish)
    (canonical : _root_.X86.canonical (v.output.resume bias) = true)
    (abi : ∀ a, SyscallEntry.args (Binary.Stub.shuffle (v.output.moves bias) a) = r.read a)
    (exitABI : ∀ a, let b := Binary.Stub.shuffle (v.finish.moves bias) a
      b.isa.regs.get .rax = v.exitNumber ∧ b.isa.regs.get .rdi = a.isa.regs.get .rdi)
    (valid : c.valid = true) (enough : v.payload.length ≤ v.samples.countP c.ready)
    (parsed : Image.parse kernel.bytes true = some pi)
    (sites : ∀ before, l.Text (Image.load pi before))
    (layout : l.Valid site v.payload.length (v.output.resume bias))
    (writeText : installedText l pi lib text bias v.output)
    (exitText : installedText l pi lib text bias v.finish)
    {route : List Binary.Slice} (routeText : installedCuts l pi lib text bias route)
    (forward : Forwards route r v)
    (head : route.head?.map (·.pc) = some (bias + row.pc))
    {setup : List Binary.Slice} {src : Payload} (supplies : Supplies setup src v)
    {code : Binary.Artifact.Mapping} (codeOk : code.ok client)
    (codeMem : code.segment client ∈ img.segments)
    (setupText : clientCuts l pi client code text bias rows setup) {q : ReturnRoute}
    (returnText : installedCuts l pi lib text bias [q.resume, q.transfer])
    (checked : q.Checked v bias) {h : Handler} (frame : h.Checked) (placed : h.Placed l)
    (handlerText : ∀ before, h.Text l (Image.load pi before)) {k : Dispatch.Code}
    (body : k.Checked h v.number) (bodyPlaced : k.Placed l)
    (bodyText : ∀ before, k.Text l (Image.load pi before))
    {status : List Binary.Slice} (compared : StatusChecked status)
    (statusText : clientCuts l pi client code text bias rows status)
    (inside : ∀ s ∈ status, targets[idx].addr ≤ s.pc ∧
      s.pc + s.bytes.length ≤ targets[idx].addr + targets[idx].size) :
    Certificate client lib kernel img array targets idx rows row site bias r v c l
      setup route src q h k status := by
  refine ⟨copy, frame, placed, body, bodyPlaced, canonical, abi,
    fun i d => complete c i d _ _ enough, ?_⟩
  have copy' := copy
  obtain ⟨_, _, img', _, parsed', verified⟩ := copy
  have same : img' = pi := Option.some.inj (parsed'.symm.trans parsed)
  subst img'
  refine ⟨pi, text, code, parsed,
    fun before => ⟨sites before, handlerText before, bodyText before⟩, layout, writeText, exitText,
    routeText, forward, head, supplies, ⟨codeOk, codeMem, setupText⟩, returnText, checked,
    compared, statusText, inside, ?_⟩
  intro prior order perm m app fn
  have dispatchPC : app = targets[idx].addr := by
    apply dispatch.2.2 (LinkedPointer.store img prior) (dispatch.1.2.2.2.1 prior) _ _ idx.val idx.isLt
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map_of_mem (perm.mem_iff.mpr hs)
  have fnPC := (slots.2 (LinkedPointer.store img prior) (BitVec.ofNat 64 bias) order perm row member).2
  have loaded := dispatch.1.2.2.2.1 prior
  refine ⟨dispatchPC, (dispatch.1.2.2.2.2 _ loaded idx.val idx.isLt).2.1, fnPC,
    binding, out, last, ?_⟩
  intro p env cuts seed entry first x keep start b atApp left replayed pc prepared handled
  let before := provider lib text bias (mirror m)
  have guarded : ∀ pa, l.priv pa = true → keep pa = true := by
    intro pa h
    simp [keep, textFrames, h]
  have libFrames : ∀ a : PhysAddr, bias + text.base ≤ a.toNat →
      a.toNat < bias + text.base + text.len → keep a = true := by
    intro a lo hi
    simp [keep, textFrames, lo, hi]
  have codeFrames : ∀ a : PhysAddr, code.base ≤ a.toNat →
      a.toNat < code.base + code.len → keep a = true := by
    intro a lo hi
    simp [keep, textFrames, lo, hi]
  have initial : tlb start x.i = (fun _ => none) := by
    funext a; simp [start, launch, tlb, replaceCpu]
  have resume := Fragment.resume_eq (a := x.arch) pc
  rw [UserSegment.follow_append, Option.bind_eq_some_iff] at replayed
  obtain ⟨wrapper, client, follow⟩ := replayed
  obtain ⟨cacheE, _, _, ramE⟩ := UserSegment.replay left
  have setupBound : UserSegment.Frozen keep x.space (tlb entry x.i) entry.memory setup := by
    rw [cacheE, initial]
    exact (bindClient codeOk codeMem loaded perm setupText lib codeFrames).agree ramE
  obtain ⟨called, descriptor, source⟩ :=
    supply (cuts := cuts) supplies client setupBound prepared
  have atFn : (cpu wrapper x.i).rip = fn := by
    cases route with
    | nil => cases head
    | cons y ys =>
      have at_ := (UserSegment.follow_head follow).trans (Option.some.inj head)
      refine Eq.trans ?_ fnPC.symm
      rw [← BitVec.ofNat_add, ← at_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have through : Steps (UserSegment.machine p x.space x.i (cuts ++ setup ++ route) keep) start
      (first ++ List.replicate setup.length .tau ++ List.replicate route.length .tau) x.s := by
    have routeBound : UserSegment.Frozen keep x.space (tlb wrapper x.i) wrapper.memory route := by
      have done := UserSegment.replay ((UserSegment.append_cuts setup left).trans called)
      rw [done.1, initial]
      exact (bindCuts routeText (mirror m) libFrames).agree done.2.2.2
    exact (UserSegment.append_cuts route ((UserSegment.append_cuts setup left).trans called)).trans
      (UserSegment.follow_sound follow routeBound (fun _ h => List.mem_append_right _ h)).1
  obtain ⟨_, _, _, atSite⟩ := UserSegment.replay through
  change ∀ pa, keep pa = true → x.s.memory pa = Image.load pi before pa at atSite
  have site' : UserCopy.Verified site x.s.memory := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, textOwned, recordOwned, _, _⟩ := layout
    obtain ⟨_, _, img', _, parsed', receipt⟩ := copy'
    cases Option.some.inj (parsed'.symm.trans parsed)
    obtain ⟨op, row', _, _⟩ := receipt before
    have kept (base len : Nat) (own : ∀ k < len, l.priv (base+k).toUInt64 = true) :
        Image.fetch x.s.memory base len = Image.fetch (Image.load pi before) base len :=
      Image.fetch_congr fun k hk => atSite _ (guarded _ (own k hk))
    exact UserCopy.verified (by rw [kept _ _ textOwned]; exact op)
      (by rw [kept _ _ recordOwned]; exact row') (lookup_target row')
  obtain ⟨run, u, done⟩ := execute x valid enough (by rw [pc]; exact out.decoded)
    ((UserSegment.append_cuts setup left).trans called) follow site' guarded
    (bindCuts routeText (mirror m) libFrames)
    (by rw [pc]; exact bindText writeText (mirror m) libFrames) descriptor source
    (by
      intro a z fd _ same
      have facts := forward a fd
      dsimp only at facts
      rw [same] at facts
      obtain ⟨live, number, desc, address, length⟩ := facts
      exact ⟨live, (abi z).trans (Prod.ext number (Prod.ext (desc.trans fd) (Prod.ext address length)))⟩)
    (by rw [resume]; exact canonical) (sites before)
    (by rw [resume]; exact layout) (fun call => handled.ready frame body call)
  obtain ⟨cold, _, _, _⟩ := UserSegment.replay run
  refine ⟨atApp.trans dispatchPC, ⟨wrapper, client, atFn.trans fnPC, descriptor⟩, through, u, done, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ret, resumedRam, _, resumed, amount, view, _⟩ := done
  have coldU : tlb u x.i = (fun _ => none) := by
    rw [UserSegment.return_cache ret]
    refine Eq.trans ?_ (cold.trans initial)
    funext a; simp [Context.w, tlb, replaceCpu]
  rw [cold, initial] at view
  have imageU (cuts' : List Binary.Slice)
      (frozen : UserSegment.Frozen keep x.space (fun _ => none) (Image.load pi before) cuts') :
      UserSegment.Frozen keep x.space (tlb u x.i) u.memory cuts' := by
    rw [coldU, resumedRam]
    exact preserve_text view (frozen.agree atSite)
  have edges := imageU _ (bindCuts returnText (mirror m) libFrames)
  refine ⟨resumed.trans resume, resume_step checked ret (resumed.trans resume)
    (fun _ h => edges.bound _ (List.mem_append_left [q.transfer] h)) keep, ?_⟩
  intro cont
  obtain ⟨early, late, ret', w, y, boundMiddle, back, result, requested, compare, out, carried⟩ := cont
  have statusBound := imageU status (bindClient codeOk codeMem loaded perm statusText lib codeFrames)
  have zero : (cpu w x.i).regs.get .rbp = 0 := by
    cases status with
    | nil => exact compared.elim
    | cons s ss =>
      have ran := UserSegment.follow_run compare
      have start : (cpu ret' x.i).rip.toNat = s.pc ∧ (cpu ret' x.i).stopped = false := by
        apply Classical.byContradiction
        intro h
        simp only [UserSegment.run, ite_eq_right h] at ran
        cases ran
      have full : (cpu u x.i).regs.get .rax = BitVec.ofNat 64 v.payload.length := by
        rw [← amount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      obtain ⟨b, computed, status0⟩ := StatusChecked.zero compared _ start.2 start.1
        (result.trans full) requested
      exact Option.some.inj (ran.symm.trans computed) ▸ status0
  let middle := early ++ status ++ late
  have whole : UserSegment.follow x.space keep x.i (q.resume :: middle ++ [q.transfer]) u =
      some y := by
    have split : q.resume :: middle ++ [q.transfer] =
        (q.resume :: early) ++ status ++ (late ++ [q.transfer]) := by
      simp only [middle, List.cons_append, List.append_assoc]
    rw [split, UserSegment.follow_append, UserSegment.follow_append, back]
    simp only [Option.bind_some, compare]
    exact out
  have textPath : UserSegment.Frozen keep x.space (tlb u x.i) u.memory
      (q.resume :: middle ++ [q.transfer]) := by
    intro cut h
    simp only [middle, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | ((h | h) | h) | rfl
    · exact edges _ (.head _)
    · exact boundMiddle _ (List.mem_append_left _ h)
    · exact statusBound _ h
    · exact boundMiddle _ (List.mem_append_right _ h)
    · exact edges _ (.tail _ (.head _))
  obtain ⟨rip, live⟩ := checked.2.2.result (UserSegment.follow_run whole)
  have continuation := (UserSegment.follow_sound (cuts := q.resume :: middle ++ [q.transfer])
    whole textPath (List.Subset.refl _)).1
  obtain ⟨cacheY, mode, sce, ramY⟩ := UserSegment.replay continuation
  have coldY := cacheY.trans coldU
  have bound : SyscallEntry.BoundText x.space (tlb y x.i) y.memory
      (Binary.layout (bias + v.finish.pc) v.finish.chunks) := by
    have atU := imageU _ (bindText exitText (mirror m) libFrames)
    rw [cacheY]
    exact (atU.agree ramY).bound
  obtain ⟨user, enabled⟩ := UserSegment.returned ret
  rw [zero] at carried
  let a : Arch.X86.State := (y.cpus x.i).arch
  let ms := v.finish.moves bias
  have lifted := (Binary.summarize_sound last.decoded).2
  rw [← rip, BitVec.ofNat_toNat] at lifted
  rw [← rip] at bound
  have enters := Binary.Stub.enters (g := Binary.chain a.isa.rip (Binary.Stub.entry ms))
    ms x.i a (List.Subset.refl _) live (sce.trans enabled)
  obtain ⟨z, steps, arch, _⟩ := SyscallEntry.translated lifted enters (s := y) rfl bound
  obtain ⟨number, code'⟩ := exitABI a
  have frame' := (Binary.Stub.trap_frame ms a).2.2.2 .rdi (by decide) (by decide)
  refine ⟨middle, y, z, continuation, mode.trans user, ?_, ?_, ?_⟩
  · rw [← rip]
    simpa only [Binary.Stub.trace, ms, number] using steps
  · rw [arch]
    rfl
  · unfold cpu
    rw [arch]
    exact frame'.trans (code'.trans carried)

end Solver.EndToEnd.LinkedWrite
