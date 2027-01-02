import Solver.Binary.Artifact
import Solver.Binary.BlockLift

/-! One indirect near CALL at a file-backed executable address.

The receipt covers the fetch and the single instruction. The destination is
whatever the register or memory operand holds before the return address is
pushed, so nothing is assumed about slots, destinations or callees, and
nothing is claimed about what runs at the destination.

The claim is about the sequential model, with the file loaded at its
link-time addresses. The data store is the CPU's own and is unconstrained.
A noncanonical destination halts the model; delivery of the architectural
fault is not modeled. Neither are canonicity of the operand and stack
addresses, page permissions or the resulting faults: on hardware the stated
transfer requires both accesses to succeed. -/
namespace Solver.Binary.IndirectCall
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86

def classify : X86.Op → Option Operand
  | .call (.indirect (.reg r h8)) => some (.reg r h8)
  | .call (.indirect (.mem ea)) => some (.mem ea)
  | _ => none

/-- The operand of an exact, LOCK-legal slice holding one indirect CALL. -/
def operand (bs : List UInt8) : Option Operand :=
  decodeAs classify (fun o => .call (.indirect o)) bs

structure Site where
  pc : Nat
  bytes : List UInt8

def Site.next (r : Site) : Val := BitVec.ofNat 64 r.pc + BitVec.ofNat 64 r.bytes.length
def Site.slice (r : Site) : Slice := ⟨r.pc, r.bytes⟩
def Site.insn (r : Site) (o : Operand) : Binary.Insn :=
  .user ⟨.call (.indirect o), r.bytes.length⟩

/-- Read in the state before the push. -/
def Site.target (r : Site) (o : Operand) (a : Cpu) : Val := a.readOperand .q r.next o

/-- A completed transfer. The frame is stated modulo `2^64`: only the eight
bytes at the new stack pointer may change. -/
structure Transferred (r : Site) (o : Operand) (a b : Cpu) : Prop where
  rip : b.rip = r.target o a
  sp : b.regs.get .rsp = a.regs.get .rsp - 8
  saved : b.readMem .q (a.regs.get .rsp - 8) = r.next
  frame : ∀ x : Val, 8 ≤ (x - (a.regs.get .rsp - 8)).toNat → b.mem.read x = a.mem.read x
  regs : ∀ g : GPR, g ≠ .rsp → b.regs.get g = a.regs.get g
  running : b.stopped = false

private theorem write_outside (x : Val) : ∀ (n : Nat) (m : Mem) (a v : Val),
    (∀ j < n, x ≠ a + BitVec.ofNat 64 j) → (m.writeN a v n).read x = m.read x
  | 0, _, _, _, _ => rfl
  | n+1, m, a, v, out => by
    rw [Mem.writeN, write_outside x n _ _ _ fun j hj e => out (j+1) (by omega) (by rw [e]; bv_omega)]
    exact Mem.read_write_ne _ _ _ _ fun e => out 0 (by omega) (by rw [e]; bv_omega)

private theorem pushed (r : Site) (o : Operand) (a : Cpu) (live : a.stopped = false) :
    Transferred r o a ((a.push .q r.next).setRip (r.target o a)) where
  rip := rfl
  sp := by simp [Cpu.push, Cpu.setRip, Cpu.setReg, Value.writeView, Size.bytes]
  saved := by
    simp [Cpu.push, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Value.writeView,
      readBack, Size.bytes]
  frame x out := by
    change (a.mem.writeN (a.regs.get .rsp - 8) r.next 8).read x = _
    exact write_outside _ _ _ _ _ fun j hj e => by rw [e] at out; bv_omega
  regs g ne := by
    simp [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne _ _ _ _ (Ne.symm ne)]
  running := live

/-- The instruction either transfers or, for a noncanonical destination,
halts before pushing. -/
theorem outcome {r : Site} {o : Operand} (legal : (X86.Op.call (.indirect o)).lockIllegal = false)
    (a : Cpu) (start : a.rip.toNat = r.pc) (live : a.stopped = false) :
    let b := X86.step ⟨.call (.indirect o), r.bytes.length⟩ a
    (canonical (r.target o a) = true ∧ Transferred r o a b) ∨
    (canonical (r.target o a) = false ∧
      b = a.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")) := by
  intro b
  have nr : a.rip + BitVec.ofNat 64 r.bytes.length = r.next := by
    simp [Site.next, ← start]
  have eq : b = if canonical (r.target o a) then (a.push .q r.next).setRip (r.target o a)
      else a.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
    simp only [b, X86.step, legal, live, Bool.false_eq_true, ite_false, nr, Site.target]
    rfl
  cases h : canonical (r.target o a)
  · exact .inr ⟨rfl, by simpa [h] using eq⟩
  · refine .inl ⟨rfl, ?_⟩
    rw [eq, ite_eq_left h]
    exact pushed r o a live

/-- Every byte the instruction occupies has a canonical address. -/
def Site.occupied (r : Site) : Bool :=
  (List.range r.bytes.length).all fun j => canonical (BitVec.ofNat 64 (r.pc + j))

def inspect (f : File) (text : Mapping) (r : Site) : Bool :=
  (operand r.bytes).isSome && r.occupied &&
    decide (text.base ≤ r.pc ∧ r.pc + r.bytes.length ≤ text.base + text.len) &&
    f.slice (text.off + (r.pc - text.base)) r.bytes.length == r.bytes

/-- Every CPU at the site, under any contents of its registers and data
store, fetches this CALL and can execute it. -/
def Receipt (f : File) (img : Image) (r : Site) : Prop :=
  parse f.bytes false = some img ∧ f.x86_64 = true ∧
  f.Executable img r.pc r.bytes ∧ r.occupied = true ∧
  ∃ o, operand r.bytes = some o ∧
    ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : Cpu := (s.cpus i).arch.isa
    Loaded img s.memory → a.rip.toNat = r.pc → a.stopped = false →
    (∀ op, fromBytes [r.slice] s.memory r.pc op ↔ op = r.insn o) ∧
    ∃ v, (machine p (fromBytes [r.slice])).step s .tau v ∧ v.memory = s.memory ∧
      let b : Cpu := (v.cpus i).arch.isa
      b = X86.step ⟨.call (.indirect o), r.bytes.length⟩ a ∧
      ((canonical (r.target o a) = true ∧ Transferred r o a b) ∨
       (canonical (r.target o a) = false ∧
        b = a.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")))

theorem batch {f : File} {img : Image} {text : Mapping} {rs : List Site}
    (parsed : parse f.bytes false = some img) (ident : f.x86_64 = true)
    (valid : text.ok f) (mem : text.segment f ∈ img.segments)
    (ok : rs.all (inspect f text) = true) :
    ∀ r ∈ rs, Receipt f img r := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨found, span⟩, extent⟩, raw⟩ := h
  obtain ⟨o, dec⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨decoded, legal⟩ := decodeAs_exact dec
  refine ⟨parsed, ident, ⟨text, valid, mem, extent.1, extent.2, raw⟩, span, o, dec, ?_⟩
  intro p s i a loaded start live
  have fetched : fetch s.memory r.pc r.bytes.length = r.bytes := by
    rw [fetch_slice valid mem loaded extent.1 extent.2, raw]
  have exactly : ∀ op, fromBytes [r.slice] s.memory r.pc op ↔ op = r.insn o := by
    intro op
    simp only [fromBytes, List.mem_singleton, exists_eq_left, Site.slice, true_and, fetched,
      decoded, Option.some.injEq, Site.insn, eq_comm]
  refine ⟨exactly, ?_⟩
  let v := replaceCpu s i { s.cpus i with arch := (effect (r.insn o) i (s.cpus i).arch).2 }
  have moved : (v.cpus i).arch.isa = X86.step ⟨.call (.indirect o), r.bytes.length⟩ a := by
    simp only [v, a, replaceCpu, ↓reduceIte, Site.insn, effect, retire]
  refine ⟨v, ⟨i, r.insn o, ?_, ⟨live, by simp [Site.insn]⟩, rfl, rfl⟩, rfl, moved, ?_⟩
  · change fromBytes [r.slice] s.memory a.rip.toNat (r.insn o)
    rw [start]; exact (exactly _).mpr rfl
  · rw [moved]
    exact outcome legal a start live

end Solver.Binary.IndirectCall
