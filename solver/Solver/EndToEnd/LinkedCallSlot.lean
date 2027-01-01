import Solver.CallGraph.Linked

/-! The instruction, pre-push qword and executable function entry are bound
to one virtual ELF64 load. The sequential cut ends on transfer. -/
namespace Solver.EndToEnd.LinkedCallSlot
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.CallGraph.Linked X86
open Solver.EndToEnd.LinkedBlock (mirror)
open Solver.Certificate.LinkedFlow (saved)

structure Row where
  site : Nat
  bytes : List UInt8
  slot : Nat
  target : Nat
  size : Nat
  table : Nat
  symbol : Nat

def Row.next (r : Row) : Val := BitVec.ofNat 64 r.site + BitVec.ofNat 64 r.bytes.length

def Row.operand (r : Row) : Operand :=
  .mem { ripRel := true, disp := BitVec.ofNat 64 r.slot - r.next }

def Row.instr (r : Row) : Instr := ⟨.call (.indirect r.operand), r.bytes.length⟩

def inspect (f : File) (src data dst : Mapping) (r : Row) : Bool :=
  decide (src.base ≤ r.site ∧ r.site + r.bytes.length ≤ src.base + src.len ∧
    data.write = false ∧ data.base ≤ r.slot ∧ r.slot + 8 ≤ data.base + data.len ∧
    dst.base ≤ r.target ∧ r.target + r.size ≤ dst.base + dst.len) &&
  f.slice (src.off + (r.site - src.base)) r.bytes.length == r.bytes &&
  decide (decode r.bytes = some (.user r.instr)) &&
  (word (f.slice (data.off + (r.slot - data.base)) 8)).toNat == r.target &&
  canonical (BitVec.ofNat 64 r.target) &&
  f.function r.table r.symbol r.target r.size

/-- At a live site with space for a return word, the loaded operand itself
selects the checked function entry. No continuation or callee code is assumed. -/
def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.target r.size = true ∧
  ∃ (src data dst : Mapping) (exec : Bool),
    src.ok f ∧ src.segment f ∈ img.segments ∧
    src.base ≤ r.site ∧ r.site + r.bytes.length ≤ src.base + src.len ∧
    data.ok f ∧ data.segment f exec ∈ img.segments ∧ data.write = false ∧
    data.base ≤ r.slot ∧ r.slot + 8 ≤ data.base + data.len ∧
    dst.ok f ∧ dst.segment f ∈ img.segments ∧
    dst.base ≤ r.target ∧ r.target + r.size ≤ dst.base + dst.len ∧
    ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      let a := cpu s i
      Loaded img s.memory → s.memory = mirror a.mem → a.rip.toNat = r.site →
      a.stopped = false → 8 ≤ (sp a).toNat →
      decode (fetch s.memory r.site r.bytes.length) = some (.user r.instr) ∧
      (a.readOperand .q r.next r.operand).toNat = r.target ∧
      ∃ v, (machine p (fromBytes [⟨r.site, r.bytes⟩])).step s .tau v ∧
        cpu v i = (a.push .q r.next).setRip (BitVec.ofNat 64 r.target) ∧
        (cpu v i).rip.toNat = r.target ∧ sp (cpu v i) = sp a - 8 ∧ saved (cpu v i) = r.next ∧
        fetch v.memory r.target r.size = f.slice (dst.off + (r.target - dst.base)) r.size

theorem batch {f : File} {img : Image} {src data dst : Mapping} {exec : Bool} {rows : List Row}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : data.ok f) (dm : data.segment f exec ∈ img.segments)
    (tv : dst.ok f) (tm : dst.segment f ∈ img.segments)
    (ok : rows.all (inspect f src data dst) = true) :
    ∀ r ∈ rows, Receipt f img r := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨sl, sh, ro, dl, dh, tl, th⟩, bytes⟩, dec⟩, value⟩, can⟩, sym⟩ := h
  refine ⟨parsed, sym, src, data, dst, exec, sv, sm, sl, sh, dv, dm, ro, dl, dh,
    tv, tm, tl, th, ?_⟩
  intro p s i a loaded agree start live space
  have hit := (fetch_slice sv sm loaded sl sh).trans bytes
  have fetched := (congrArg decode hit).trans dec
  have read : (a.readOperand .q r.next r.operand).toNat = r.target := by
    change (a.mem.readN (r.next + (BitVec.ofNat 64 r.slot - r.next)) 8).toNat = r.target
    rw [BitVec.add_comm, BitVec.sub_add_cancel, read_word, ← agree, fetch_slice dv dm loaded dl dh]
    exact value
  have target : a.readOperand .q r.next r.operand = BitVec.ofNat 64 r.target := by
    rw [← read, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have nr : a.rip + BitVec.ofNat 64 r.bytes.length = r.next := by simp [Row.next, ← start]
  have step : X86.step r.instr a = (a.push .q r.next).setRip (BitVec.ofNat 64 r.target) := by
    have legal : r.instr.op.lockIllegal = false := rfl
    simp only [X86.step, legal, live, Bool.false_eq_true, ite_false]
    simp only [Row.instr, nr, target, can, ↓reduceIte]
  let op := Insn.user r.instr
  let v := replaceCpu s i { s.cpus i with arch := (effect op i (s.cpus i).arch).2 }
  have eq : cpu v i = (a.push .q r.next).setRip (BitVec.ofNat 64 r.target) := by
    simpa only [v, op, a, cpu, replaceCpu, ↓reduceIte, effect, retire] using step
  refine ⟨fetched, read, v, ⟨i, op, ⟨⟨r.site, r.bytes⟩, .head _, start.symm, fetched⟩,
    ⟨live, by simp [op]⟩, rfl, rfl⟩, eq, ?_, ?_, ?_, fetch_slice tv tm loaded tl th⟩
  · rw [eq, ← target]; exact read
  · rw [eq]; exact (pushed a r.next _ space).1
  · rw [eq]; exact (pushed a r.next _ space).2.2.1

end Solver.EndToEnd.LinkedCallSlot
