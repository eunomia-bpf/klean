import Solver.Certificate.LoadMap
import Solver.Machine.Interrupt.Shadow

/-! Indirect near calls on the sequential instruction port. The target
uses the original virtual data store, even when the operand aliases the
stack write. Executable bytes come from the immutable ELF load map. -/
namespace Solver.EndToEnd.IndirectCall
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 X86

def operand := decodeAs (fun op => match op with
  | .call (.indirect src) => some src
  | _ => none) (fun src => .call (.indirect src))

def Outcome (src : Operand) (n : Nat) (a b : Cpu) : Prop :=
  let next := a.rip + BitVec.ofNat 64 n
  let dst := a.readOperand .q next src
  let sp := a.regs.get .rsp - 8
  if canonical dst then
    b.stopped = false ∧ b.rip = dst ∧ b.regs.get .rsp = sp ∧
    b.mem = a.mem.writeSize .q sp next ∧ b.readMem .q sp = next
  else
    b.stopped = true ∧ b.rip = a.rip ∧ b.regs = a.regs ∧ b.mem = a.mem

theorem outcome (src : Operand) (n : Nat) (a : Cpu) (live : a.stopped = false)
    (legal : (Op.call (.indirect src)).lockIllegal = false) :
    Outcome src n a (X86.step ⟨.call (.indirect src), n⟩ a) := by
  simp only [Outcome, X86.step, live, legal, Bool.false_eq_true, ite_false]
  split
  · exact ⟨live, rfl, rfl, rfl, readBack ..⟩
  · have h : a.ms = none := by simpa [Cpu.stopped] using live
    simp [Cpu.halt, Cpu.stopped, h]

def contract (p : Platform) (x : Slice) (src : Operand) : Contract (platform p) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := t.memory = s.memory ∧ ∃ i, let a : State := (s.cpus i).arch
    a.isa.rip.toNat = x.pc ∧ (∀ j, j ≠ i → t.cpus j = s.cpus j) ∧
    Outcome src x.bytes.length a.isa (t.cpus i).arch.isa
  traceSafe _ := True

/-- Every concrete step has the decoded effect. Every live processor
at the call site can take such a step, including a refused transfer. -/
def Closed (x : Slice) (src : Operand) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)), s.memory = m →
    ContractSatisfied (machine p (fromBytes [x])) s (contract p x src) ∧
    ∀ i, let a : State := (s.cpus i).arch
      a.isa.rip.toNat = x.pc → a.isa.stopped = false →
      ∃ t, (machine p (fromBytes [x])).step s .tau t ∧
        Outcome src x.bytes.length a.isa (t.cpus i).arch.isa

theorem verified {x : Slice} {src : Operand} {m : PhysicalMemory}
    (span : x.pc + x.bytes.length ≤ 2^64) (bytes : fetch m x.pc x.bytes.length = x.bytes)
    (decoded : operand x.bytes = some src) : Closed x src m := by
  obtain ⟨dec, legal⟩ := decodeAs_exact decoded
  let op := Insn.user ⟨.call (.indirect src), x.bytes.length⟩
  have lifted : lift [x] = some [(x.pc, op)] := by simp [lift, guard, span, dec, op]
  intro p s loaded
  have bound : Bound [x] s.memory := by simpa [Bound, loaded] using bytes
  constructor
  · apply Solver.Binary.verified lifted bound
    refine checked_execution trivial (fun _ _ => trivial) (fun _ => trivial) ?_
    rintro u l t _ ⟨i, instr, hit, live, _, rfl⟩
    obtain ⟨pc, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
    refine ⟨trivial, rfl, i, pc, fun j ne => by simp [replaceCpu, ne], ?_⟩
    simp only [replaceCpu, ↓reduceIte]
    exact outcome _ _ _ live.1 legal
  · intro i a pc live
    refine ⟨_, (step_iff lifted bound).mpr ⟨i, op, ?_, ⟨live, by simp [op]⟩, rfl, rfl⟩, ?_⟩
    · exact List.mem_singleton.mpr (Prod.ext pc rfl)
    · simp only [replaceCpu, ↓reduceIte]
      exact outcome _ _ _ live legal

structure Site where
  pc : Nat
  bytes : List UInt8
  memory : Bool

def inspect (f : File) (text : Mapping) (r : Site) : Bool :=
  decide (text.base ≤ r.pc ∧ r.pc + r.bytes.length ≤ text.base + text.len ∧
    r.pc + r.bytes.length ≤ 2^64) &&
  f.slice (text.off + (r.pc - text.base)) r.bytes.length == r.bytes &&
  (operand r.bytes).any fun src => src.isMem == r.memory

def Receipt (f : File) (img : Image) (r : Site) : Prop :=
  Solver.Machine.Interrupt.Shadow.executable f = true ∧ parse f.bytes false = some img ∧
  (∃ text : Mapping, text.ok f ∧ text.segment f ∈ img.segments ∧
    text.base ≤ r.pc ∧ r.pc + r.bytes.length ≤ text.base + text.len) ∧
  ∃ src, operand r.bytes = some src ∧ src.isMem = r.memory ∧
    ∀ m, Loaded img m → fetch m r.pc r.bytes.length = r.bytes ∧ Closed ⟨r.pc, r.bytes⟩ src m

theorem replay {f : File} {img : Image} {text : Mapping} {sites : List Site}
    (parsed : parse f.bytes false = some img)
    (arch : Solver.Machine.Interrupt.Shadow.executable f = true)
    (valid : text.ok f) (mem : text.segment f ∈ img.segments)
    (checked : sites.all (inspect f text) = true) : ∀ r ∈ sites, Receipt f img r := by
  intro r member
  have ok := List.all_eq_true.mp checked r member
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at ok
  obtain ⟨⟨⟨lo, hi, span⟩, raw⟩, src, dec, kind⟩ := ok
  refine ⟨arch, parsed, ⟨text, valid, mem, lo, hi⟩, src, dec, kind, ?_⟩
  intro m loaded
  have bytes := (fetch_slice valid mem loaded lo hi).trans raw
  exact ⟨bytes, verified span bytes dec⟩

end Solver.EndToEnd.IndirectCall
