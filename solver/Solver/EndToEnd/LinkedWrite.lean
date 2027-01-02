import Solver.EndToEnd.FullWrite
import Solver.EndToEnd.UserSegment
import Solver.Certificate.LinkedArrayReloc

/-! A selected application entry and an installed import, followed by two
translated system calls. The application and library paths between the
checked fragments remain explicit hypotheses. Termination after the second
trap is outside the statement. -/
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
def installedText (l : Layout) (pi : Image.Image) (lib : File)
    (text : Binary.Artifact.Mapping) (bias : Nat) (f : Fragment) : Prop :=
  ∀ x ∈ Binary.layout (bias + f.pc) f.chunks,
    TranslatedBlock.Maps l.space.user (l.space.restrict (fun _ => none)) x.pc x.pc x.bytes.length ∧
    ∀ j (hj : j < x.bytes.length),
      let a := (x.pc + j).toUInt64.toNat
      (Image.find pi a).isNone ∧ bias + text.base ≤ a ∧ a < bias + text.base + text.len ∧
      lib.data.read (text.off + (a - (bias + text.base))) = x.bytes[j]

theorem bindText {l : Layout} {pi : Image.Image} {lib : File}
    {text : Binary.Artifact.Mapping} {bias : Nat} {f : Fragment}
    (checked : installedText l pi lib text bias f) (prior : PhysicalMemory) :
    SyscallEntry.BoundText l.space (fun _ => none) (Image.load pi (provider lib text bias prior))
      (Binary.layout (bias + f.pc) f.chunks) := by
  intro x hx
  obtain ⟨mapped, bytes⟩ := checked x hx
  refine ⟨x.pc, mapped, Image.fetch_of_bytes fun j hj => ?_⟩
  obtain ⟨free, lo, hi, byte⟩ := bytes j hj
  simp only [Image.load, Option.isNone_iff_eq_none.mp free, provider, ite_eq_left (And.intro lo hi)]
  exact byte

/-- An unchanged translated view preserves every bound instruction,
including cuts crossing page boundaries. -/
theorem preserve_text {space : Privilege.Space} {entries : Tlb} {m n : PhysicalMemory}
    {cuts : List Binary.Slice} (same : userRead space entries n = userRead space entries m)
    (bound : SyscallEntry.BoundText space entries m cuts) :
    SyscallEntry.BoundText space entries n cuts := by
  intro x hx
  obtain ⟨pa, mapped, bytes⟩ := bound x hx
  refine ⟨pa, mapped, Eq.trans (Image.fetch_congr ?_) bytes⟩
  intro j hj
  have read := congrFun same ⟨(x.pc + j).toUInt64⟩
  rw [userRead, userRead, mapped j hj] at read
  exact Option.some.inj read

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

/-- The application supplies its bytes at the imported function. The
library passes the same pointer and count into the decoded instructions.
The read fixes the count. The path supplies the physical frame. -/
def Prepared (x : Context p c) (v : Invocation) (r : Inputs) (lib : LinkedBlock.State p) : Prop :=
  let a := (lib.cpus x.i).arch
  (cpu lib x.i).regs.get .rdi = v.fd ∧
  buffer x.space (tlb lib x.i) lib.memory a = some v.payload ∧
  r.read x.arch = (v.number, (cpu lib x.i).regs.get .rdi,
    (cpu lib x.i).regs.get .rsi, (cpu lib x.i).regs.get .rdx)

/-- User code tests the returned count and reaches the final stub. -/
def Continuation (x : Context p c) (cuts : List Binary.Slice)
    (v : Invocation) (bias : Nat) : Prop :=
  let b := Binary.Stub.shuffle (v.output.moves bias) x.arch
  ∀ u, (SyscallEntry.returnMachine p x.space x.cfg x.i).step (x.w b) (.vis (.syscallReturn x.i)) u →
    ∃ tr y, Steps (UserSegment.machine p x.space x.i cuts) u tr y ∧
      (cpu y x.i).rip.toNat = bias + v.finish.pc ∧
      (cpu y x.i).regs.get .rdi =
        (if ((cpu u x.i).regs.get .rax).toNat = v.payload.length then 0 else 1) ∧
      (cpu y x.i).stopped = false

def ExitRequest (x : Context p c) (cuts : List Binary.Slice)
    (v : Invocation) (bias : Nat) (u : LinkedBlock.State p) : Prop :=
  ∃ tr y z, Steps (SyscallEntry.stubMachine p x.space (tlb u x.i) cuts) u tr y ∧
    (y.cpus x.i).arch.mode = .user ∧
    Steps (SyscallEntry.stubMachine p x.space (tlb y x.i)
      (Binary.layout (bias + v.finish.pc) v.finish.chunks)) y
      (List.replicate (v.finish.moves bias).length .tau ++
        [.vis (.syscallEnter x.i v.exitNumber.toNat)]) z ∧
    (z.cpus x.i).arch.mode = .kernel ∧ (cpu z x.i).regs.get .rdi = 0

/-- The dispatch and import reads use the same post-installation store.
The runtime paths start at these pointers. Control flow to the output stub
and from the resumed caller to the final stub is supplied separately. -/
def Certificate (client lib kernel : File) (img : Image.Image)
    (array : Symbol) (targets : List Symbol) (idx : Fin targets.length)
    (rows : List Binary.Import.Row) (row : Binary.Import.Row)
    (site : UserCopy.Site) (bias : Nat) (r : Inputs) (v : Invocation) (device : Config)
    (l : Layout) : Prop :=
  UserCopy.Receipt kernel site ∧
  _root_.X86.canonical (v.output.resume bias) = true ∧
  (∀ a, SyscallEntry.args (Binary.Stub.shuffle (v.output.moves bias) a) = r.read a) ∧
  (∀ i d, observe device i d (trace device i d v.samples v.payload) = v.payload) ∧
  ∃ pi text, Image.parse kernel.bytes true = some pi ∧
  (∀ before, l.Text (Image.load pi before)) ∧
  l.Valid site v.payload.length (v.output.resume bias) ∧
  installedText l pi lib text bias v.output ∧ installedText l pi lib text bias v.finish ∧
  ∀ (prior : X86.Mem) (order : List Binary.Import.Row), rows.Perm order →
    let m := install (LinkedPointer.store img prior) (BitVec.ofNat 64 bias) order
    let app := (layout array.addr targets.length).load (mirror m) idx.val
    let fn := m.readSize .q (BitVec.ofNat 64 row.site)
    app = targets[idx].addr ∧ targets[idx].matches client true = true ∧
    fn = BitVec.ofNat 64 bias + BitVec.ofNat 64 row.pc ∧
    Binary.Import.Receipt client lib text row ∧
    Checked lib text bias v.output ∧ Checked lib text bias v.finish ∧
    ∀ (p : Platform) (env : Context p device) (cuts : List Binary.Slice)
        (seed wrapper : LinkedBlock.State p) (first second : Trace),
      let x := { env with layout := l }
      let start := launch seed x.i l (Image.load pi (provider lib text bias (mirror m))) m
      let b := Binary.Stub.shuffle (v.output.moves bias) x.arch
      (cpu start x.i).rip.toNat = app → Steps (UserSegment.machine p x.space x.i cuts) start first wrapper →
      (cpu wrapper x.i).rip = fn → Steps (UserSegment.machine p x.space x.i cuts) wrapper second x.s →
      x.arch.isa.rip.toNat = bias + v.output.pc → Prepared x v r wrapper →
      x.arch.isa.stopped = false → x.device.bus x.d = [] →
      (∀ reg, reg ≠ X86.GPR.rax → x.regs.get reg = (Arch.X86.syscall b).isa.regs.get reg) →
      x.regs.get .rax = BitVec.ofNat 64 (x.copied b).done →
      Continuation x cuts v bias →
      (cpu start x.i).rip.toNat = targets[idx].addr ∧
      (cpu wrapper x.i).rip = BitVec.ofNat 64 bias + BitVec.ofNat 64 row.pc ∧
      Steps (SyscallEntry.stubMachine p x.space (tlb start x.i) cuts) start (first ++ second) x.s ∧
      ∃ u, Completed x v.output.chunks (v.output.moves bias) v.number v.fd v.payload v.samples u ∧
        (cpu u x.i).rip = v.output.resume bias ∧ ExitRequest x cuts v bias u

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
    (exitText : installedText l pi lib text bias v.finish) :
    Certificate client lib kernel img array targets idx rows row site bias r v c l := by
  refine ⟨copy, canonical, abi, fun i d => complete c i d _ _ enough, ?_⟩
  obtain ⟨_, _, img', _, parsed', verified⟩ := copy
  have same : img' = pi := Option.some.inj (parsed'.symm.trans parsed)
  subst img'
  refine ⟨pi, text, parsed, sites, layout, writeText, exitText, ?_⟩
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
  intro p env cuts seed wrapper first second x start b atApp left atFn right pc prepared
    live empty saved result cont
  obtain ⟨descriptor, source, regs⟩ := prepared
  obtain ⟨path, memory, cold, user, enabled⟩ := UserSegment.replay (left.trans right)
  obtain ⟨target, control⟩ := UserSegment.handler (left.trans right)
  let before := provider lib text bias (mirror m)
  change x.s.memory = Image.load pi before at memory
  have initial : tlb start x.i = (fun _ => none) := by
    funext a; simp [start, launch, tlb, replaceCpu]
  have ready : Ready x v.output.chunks b := by
    refine ⟨user.trans ?_, live, enabled.trans ?_, ?_, target.trans ?_, control.trans ?_,
      cold.trans initial, empty, saved, result⟩
    · simp [start, launch, replaceCpu]
    · simp [start, launch, replaceCpu, Arch.X86.State.read]
    · rw [memory, cold, initial, pc]
      exact bindText writeText (mirror m)
    · simp [x, start, launch, replaceCpu, Arch.X86.State.read]
    · simp [start, launch, LinkedBlock.code, replaceCpu]
  obtain ⟨_, ram, cache, _⟩ := UserSegment.replay right
  have resume := Fragment.resume_eq (a := x.arch) pc
  have args := (abi x.arch).trans regs
  simp only [SyscallEntry.args, Prod.mk.injEq] at args
  obtain ⟨num, fd, addr, size⟩ := args
  have call : Call x.space (tlb x.s x.i) x.s.memory
      (Binary.Stub.shuffle (v.output.moves bias) x.arch) v.number v.fd v.payload := by
    refine ⟨num, fd.trans descriptor, ?_⟩
    unfold buffer prefixBytes count
    rw [addr, size, ram, cache]
    exact source
  obtain ⟨u, done⟩ := execute x valid enough (by rw [pc]; exact out.decoded)
    (by rw [memory]; exact (verified before).2.2.2) call (by rw [resume]; exact canonical)
    (by rw [memory]; exact sites before) (by rw [resume]; exact layout) ready
  refine ⟨atApp.trans dispatchPC, atFn.trans fnPC, path, u, done, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ret, resumedRam, _, resumed, amount, view, _⟩ := done
  refine ⟨resumed.trans resume, ?_⟩
  obtain ⟨tr, y, continuation, rip, status, live⟩ := cont u ret
  obtain ⟨back, ramY, cacheY, mode, sce⟩ := UserSegment.replay continuation
  have coldY : tlb y x.i = (fun _ => none) := by
    rw [cacheY, UserSegment.return_cache ret]
    refine Eq.trans ?_ (cold.trans initial)
    funext a; simp [Context.w, tlb, replaceCpu]
  have bound : SyscallEntry.BoundText x.space (tlb y x.i) y.memory
      (Binary.layout (bias + v.finish.pc) v.finish.chunks) := by
    rw [coldY, ramY, resumedRam]
    rw [cold, initial] at view
    apply preserve_text view
    rw [memory]
    exact bindText exitText (mirror m)
  obtain ⟨user, enabled⟩ := UserSegment.returned ret
  rw [amount, ite_eq_left rfl] at status
  let a : Arch.X86.State := (y.cpus x.i).arch
  let ms := v.finish.moves bias
  have lifted := (Binary.summarize_sound last.decoded).2
  rw [← rip, BitVec.ofNat_toNat] at lifted
  rw [← rip] at bound
  have enters := Binary.Stub.enters (g := Binary.chain a.isa.rip (Binary.Stub.entry ms))
    ms x.i a (List.Subset.refl _) live (sce.trans enabled)
  obtain ⟨z, steps, arch, _⟩ := SyscallEntry.translated lifted enters (s := y) rfl bound
  obtain ⟨number, code⟩ := exitABI a
  have frame := (Binary.Stub.trap_frame ms a).2.2.2 .rdi (by decide) (by decide)
  refine ⟨tr, y, z, back, mode.trans user, ?_, ?_, ?_⟩
  · rw [← rip]
    simpa only [Binary.Stub.trace, ms, number] using steps
  · rw [arch]
    rfl
  · unfold cpu
    rw [arch]
    exact frame.trans (code.trans status)

end Solver.EndToEnd.LinkedWrite
