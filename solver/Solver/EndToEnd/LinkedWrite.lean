import Solver.EndToEnd.FullWrite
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

/-- The application supplies its bytes at the imported function. The
library passes the same pointer and count into the decoded instructions.
The user view at the stub still contains those bytes. -/
def Prepared (x : Context p c) (v : Invocation) (r : Inputs) (lib : LinkedBlock.State p) : Prop :=
  let a := (lib.cpus x.i).arch
  (cpu lib x.i).regs.get .rdi = v.fd ∧ count a = v.payload.length ∧
  buffer x.space (tlb lib x.i) lib.memory a = some v.payload ∧
  r.read x.arch = (v.number, (cpu lib x.i).regs.get .rdi,
    (cpu lib x.i).regs.get .rsi, (cpu lib x.i).regs.get .rdx) ∧
  buffer x.space (tlb x.s x.i) x.s.memory a = buffer x.space (tlb lib x.i) lib.memory a

/-- User code tests the returned count and reaches the final stub. -/
def Continuation (x : Context p c) (user : MachineSemantics (LinkedBlock.platform p))
    (v : Invocation) (bias : Nat) : Prop :=
  ∀ u, (SyscallEntry.returnMachine p x.space x.cfg x.i).step x.w (.vis (.syscallReturn x.i)) u →
    ∃ tr y, Steps user u tr y ∧
      (cpu y x.i).rip.toNat = bias + v.finish.pc ∧
      (cpu y x.i).regs.get .rdi =
        (if ((cpu u x.i).regs.get .rax).toNat = v.payload.length then 0 else 1) ∧
      (y.cpus x.i).arch.mode = .user ∧ (cpu y x.i).stopped = false ∧
      ((y.cpus x.i).arch.read .efer)[0] = true ∧
      SyscallEntry.BoundText x.space (tlb y x.i) y.memory
        (Binary.layout (bias + v.finish.pc) v.finish.chunks)

def ExitRequest (x : Context p c) (user : MachineSemantics (LinkedBlock.platform p))
    (v : Invocation) (bias : Nat) (u : LinkedBlock.State p) : Prop :=
  ∃ tr y z, Steps user u tr y ∧ (y.cpus x.i).arch.mode = .user ∧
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
    (site : UserCopy.Site) (bias : Nat) (r : Inputs) (v : Invocation) (device : Config) : Prop :=
  UserCopy.Receipt kernel site ∧
  (∀ a, SyscallEntry.args (Binary.Stub.shuffle (v.output.moves bias) a) = r.read a) ∧
  (∀ i d, observe device i d (trace device i d v.samples v.payload) = v.payload) ∧
  ∃ pi, Image.parse kernel.bytes true = some pi ∧
  ∀ (prior : X86.Mem) (order : List Binary.Import.Row), rows.Perm order →
    let m := install (LinkedPointer.store img prior) (BitVec.ofNat 64 bias) order
    let app := (layout array.addr targets.length).load (mirror m) idx.val
    let fn := m.readSize .q (BitVec.ofNat 64 row.site)
    app = targets[idx].addr ∧ targets[idx].matches client true = true ∧
    fn = BitVec.ofNat 64 bias + BitVec.ofNat 64 row.pc ∧
    (∃ text, Binary.Import.Receipt client lib text row ∧
      Checked lib text bias v.output ∧ Checked lib text bias v.finish) ∧
    ∀ (p : Platform) (x : Context p device) (user : MachineSemantics (LinkedBlock.platform p))
        (start wrapper : LinkedBlock.State p) (first second : Trace) (before : PhysicalMemory),
      (cpu start x.i).rip.toNat = app → Steps user start first wrapper →
      (cpu wrapper x.i).rip = fn → Steps user wrapper second x.s →
      x.arch.isa.rip.toNat = bias + v.output.pc → Prepared x v r wrapper →
      x.m.memory = Image.load pi before →
      Ready x v.output.chunks (Binary.Stub.shuffle (v.output.moves bias) x.arch) site →
      Continuation x user v bias →
      (cpu start x.i).rip.toNat = targets[idx].addr ∧
      (cpu wrapper x.i).rip = BitVec.ofNat 64 bias + BitVec.ofNat 64 row.pc ∧
      Steps user start (first ++ second) x.s ∧
      ∃ u, Completed x v.output.chunks (v.output.moves bias) v.number v.fd v.payload v.samples u ∧
        ExitRequest x user v bias u

theorem linked {client lib kernel : File} {img : Image.Image}
    {array : Symbol} {targets : List Symbol} (idx : Fin targets.length)
    {rows : List Binary.Import.Row} {row : Binary.Import.Row} {text : Binary.Artifact.Mapping}
    {site : UserCopy.Site} {bias : Nat} {r : Inputs} {v : Invocation}
    (dispatch : Preserved client lib img array targets rows)
    (slots : Installed client lib rows) (member : row ∈ rows)
    (binding : Binary.Import.Receipt client lib text row)
    (copy : UserCopy.Receipt kernel site)
    (out : Checked lib text bias v.output) (last : Checked lib text bias v.finish)
    (abi : ∀ a, SyscallEntry.args (Binary.Stub.shuffle (v.output.moves bias) a) = r.read a)
    (exitABI : ∀ a, let b := Binary.Stub.shuffle (v.finish.moves bias) a
      b.isa.regs.get .rax = v.exitNumber ∧ b.isa.regs.get .rdi = a.isa.regs.get .rdi)
    (valid : c.valid = true) (enough : v.payload.length ≤ v.samples.countP c.ready) :
    Certificate client lib kernel img array targets idx rows row site bias r v c := by
  refine ⟨copy, abi, fun i d => complete c i d _ _ enough, ?_⟩
  obtain ⟨_, _, pi, _, parsed, verified⟩ := copy
  refine ⟨pi, parsed, ?_⟩
  intro prior order perm m app fn
  have dispatchPC : app = targets[idx].addr := by
    apply dispatch.2.2 (LinkedPointer.store img prior) (dispatch.1.2.2.2.1 prior) _ _ idx.val idx.isLt
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map_of_mem (perm.mem_iff.mpr hs)
  have fnPC := (slots.2 (LinkedPointer.store img prior) (BitVec.ofNat 64 bias) order perm row member).2
  have loaded := dispatch.1.2.2.2.1 prior
  refine ⟨dispatchPC, (dispatch.1.2.2.2.2 _ loaded idx.val idx.isLt).2.1, fnPC,
    ⟨text, binding, out, last⟩, ?_⟩
  intro p x user start wrapper first second before atApp left atFn right pc prepared memory ready cont
  obtain ⟨descriptor, len, source, regs, preserved⟩ := prepared
  have args := (abi x.arch).trans regs
  simp only [SyscallEntry.args, Prod.mk.injEq] at args
  obtain ⟨num, fd, addr, size⟩ := args
  have call : Call x.space (tlb x.s x.i) x.s.memory
      (Binary.Stub.shuffle (v.output.moves bias) x.arch) v.number v.fd v.payload := by
    refine ⟨num, fd.trans descriptor, ?_, ?_⟩
    · rw [count, size]
      exact len
    · unfold buffer prefixBytes count
      rw [addr, size]
      exact preserved.trans source
  obtain ⟨u, done⟩ := execute x valid enough (by rw [pc]; exact out.decoded)
    (by rw [memory]; exact (verified before).2.2.2) call ready
  refine ⟨atApp.trans dispatchPC, atFn.trans fnPC, left.trans right, u, done, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, ret, _, _, _, amount, _⟩ := done
  obtain ⟨tr, y, path, rip, status, mode, live, sce, bound⟩ := cont u ret
  rw [amount, ite_eq_left rfl] at status
  let a : Arch.X86.State := (y.cpus x.i).arch
  let ms := v.finish.moves bias
  have lifted := (Binary.summarize_sound last.decoded).2
  rw [← rip, BitVec.ofNat_toNat] at lifted
  rw [← rip] at bound
  have enters := Binary.Stub.enters (g := Binary.chain a.isa.rip (Binary.Stub.entry ms))
    ms x.i a (List.Subset.refl _) live sce
  obtain ⟨z, steps, arch, _⟩ := SyscallEntry.translated lifted enters (s := y) rfl bound
  obtain ⟨number, code⟩ := exitABI a
  have frame := (Binary.Stub.trap_frame ms a).2.2.2 .rdi (by decide) (by decide)
  refine ⟨tr, y, z, path, mode, ?_, ?_, ?_⟩
  · rw [← rip]
    simpa only [Binary.Stub.trace, ms, number] using steps
  · rw [arch]
    rfl
  · unfold cpu
    rw [arch]
    exact frame.trans (code.trans status)

end Solver.EndToEnd.LinkedWrite
