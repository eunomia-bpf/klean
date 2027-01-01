import Solver.Binary.Artifact

/-! Guarded x86-64 position-independent dispatch. A CMP/JA guard bounds
a scaled MOVSXD load. LEA supplies the same base for the load and the
signed displacement. The destination register can reuse the index. -/
namespace Solver.Binary.JumpTable
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

structure Dispatch where
  width : Size
  index : GPR
  limit : Val
  fallback : Val
  base : GPR
  disp : Val
  dst : GPR
  cmpLen : Nat
  jaLen : Nat
  leaLen : Nat
  loadLen : Nat
  addLen : Nat
  jmpLen : Nat

namespace Dispatch

def ops (d : Dispatch) : List Insn :=
  [.user ⟨.bin .cmp d.width (.reg d.index) (.imm d.limit), d.cmpLen⟩,
   .user ⟨.jcc .a d.fallback, d.jaLen⟩,
   .user ⟨.lea .q d.base {ripRel := true, disp := d.disp}, d.leaLen⟩,
   .user ⟨.movx .sign .q .d d.dst (.mem {base := some d.base, index := some d.index, scale := .s4}), d.loadLen⟩,
   .user ⟨.bin .add .q (.reg d.dst) (.reg d.base), d.addLen⟩,
   .user ⟨.jmp (.indirect (.reg d.dst)), d.jmpLen⟩]

def next (d : Dispatch) (pc : Val) := pc + BitVec.ofNat 64 d.cmpLen + BitVec.ofNat 64 d.jaLen
def table (d : Dispatch) (pc : Val) := d.next pc + BitVec.ofNat 64 d.leaLen + d.disp
def count (d : Dispatch) := Value.uval d.width d.limit + 1

def valid (d : Dispatch) : Prop :=
  (d.width = .d ∨ d.width = .q) ∧ d.base ≠ d.index ∧ d.dst ≠ d.base

instance (d : Dispatch) : Decidable d.valid := by unfold valid; infer_instance

/-- A 32-bit comparison only bounds the low half of a 64-bit SIB index.
For a 64-bit comparison this condition holds for every input. -/
def fits (d : Dispatch) (c : Cpu) := Value.trunc d.width (c.regs.get d.index) = c.regs.get d.index

def flags (d : Dispatch) (c : Cpu) :=
  Flags.sub d.width (c.getReg d.width d.index) (Value.trunc d.width d.limit) c.flags

theorem above (d : Dispatch) (c : Cpu) (fits : d.fits c) :
    Cc.a.eval (d.flags c) = decide (d.count ≤ (c.regs.get d.index).toNat) := by
  let x := c.regs.get d.index
  let y := Value.trunc d.width d.limit
  have small : x.toNat < 2^d.width.bits := by
    change (c.regs.get d.index).toNat < _
    rw [← fits, Value.trunc, BitVec.toNat_and,
      show d.width.mask.toNat = 2^d.width.bits - 1 by cases d.width <;> decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  change (!decide (Value.uval d.width (Value.trunc d.width x) < Value.uval d.width y) &&
    !Value.isZero d.width (Flags.subResult d.width (Value.trunc d.width x) y)) =
    decide (y.toNat + 1 ≤ x.toNat)
  have hx : Value.trunc d.width x = x := fits
  have hy : Value.trunc d.width y = y := Value.trunc_trunc ..
  rw [hx, Value.uval, Value.uval, hx, hy, Value.isZero, Flags.subResult, Value.trunc_trunc]
  by_cases lt : x.toNat < y.toNat
  · simp [lt, show ¬ y.toNat + 1 ≤ x.toNat by omega]
  have diff : (Value.trunc d.width (x - y)).toNat = x.toNat - y.toNat := by
    rw [Value.trunc, BitVec.toNat_and, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),
      show d.width.mask.toNat = 2^d.width.bits - 1 by cases d.width <;> decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp [lt, ← BitVec.toNat_inj, diff]
  omega

def compare (d : Dispatch) (a : State) :=
  retire a ((a.isa.setFlags (d.flags a.isa)).advance d.cmpLen)

def fall (d : Dispatch) (a : State) :=
  retire (d.compare a) ((d.compare a).isa.setRip (d.next a.isa.rip))

def address (d : Dispatch) (a : State) :=
  let c := (d.fall a).isa
  retire (d.fall a) ((c.setReg .q d.base (d.table a.isa.rip)).advance d.leaLen)

def offset (d : Dispatch) (c : Cpu) :=
  Value.sext .d (c.readMem .d (d.table c.rip + c.regs.get d.index * 4))

def loadOffset (d : Dispatch) (a : State) :=
  let c := (d.address a).isa
  retire (d.address a) ((c.setReg .q d.dst (d.offset a.isa)).advance d.loadLen)

def dest (d : Dispatch) (c : Cpu) := d.offset c + d.table c.rip

def addBase (d : Dispatch) (a : State) :=
  let c := (d.loadOffset a).isa
  let f := Flags.add .q (d.offset a.isa) (d.table a.isa.rip) c.flags
  retire (d.loadOffset a) (((c.setFlags f).setReg .q d.dst (d.dest a.isa)).advance d.addLen)

private theorem load_step (d : Dispatch) (a : State) (i : CpuId)
    (ok : d.valid) (live : a.isa.stopped = false) :
    effect (.user ⟨.movx .sign .q .d d.dst (.mem {base := some d.base, index := some d.index, scale := .s4}), d.loadLen⟩) i (d.address a) = (.tau, d.loadOffset a) := by
  have l : (d.address a).isa.stopped = false := live
  have addr : ({base := some d.base, index := some d.index, scale := .s4} : Ea).addr
      (d.address a).isa ((d.address a).isa.rip + BitVec.ofNat 64 d.loadLen) =
      d.table a.isa.rip + a.isa.regs.get d.index * 4 := by
    simp [Ea.addr, Ea.offset, address, retire, Cpu.advance, Cpu.setReg, ok.2.1]
    rfl
  simp only [effect, step, l, Bool.false_eq_true, ↓reduceIte, Cpu.readOperand, addr]
  rfl

private theorem add_step (d : Dispatch) (a : State) (i : CpuId)
    (ok : d.valid) (live : a.isa.stopped = false) :
    effect (.user ⟨.bin .add .q (.reg d.dst) (.reg d.base), d.addLen⟩) i (d.loadOffset a) =
      (.tau, d.addBase a) := by
  have l : (d.loadOffset a).isa.stopped = false := live
  have x : (d.loadOffset a).isa.getReg .q d.dst = d.offset a.isa := by
    simp [loadOffset, retire, Cpu.advance, Cpu.getReg, Cpu.setReg]
  have b : (d.loadOffset a).isa.getReg .q d.base = d.table a.isa.rip := by
    simp [loadOffset, address, retire, Cpu.advance, Cpu.getReg, Cpu.setReg, ok.2.2]
  simp [effect, step, l, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem,
    x, b, addBase, dest, Flags.addResult, Cpu.advance, Cpu.setRip]

def target (d : Dispatch) (c : Cpu) :=
  if d.count ≤ (c.regs.get d.index).toNat then d.next c.rip + d.fallback else d.dest c

def cost (d : Dispatch) (c : Cpu) : Nat :=
  if d.count ≤ (c.regs.get d.index).toNat then 2 else 6

theorem execute (d : Dispatch) (i : CpuId) (a : State)
    (ok : d.valid) (fits : d.fits a.isa) (live : a.isa.stopped = false)
    (canon : canonical (d.target a.isa) = true) :
    ∃ z, Path (chain a.isa.rip d.ops) i a (List.replicate (d.cost a.isa) .tau) z ∧
      z.isa.rip = d.target a.isa ∧ z.isa.stopped = false ∧ z.isa.mem = a.isa.mem := by
  have cmp : effect (.user ⟨.bin .cmp d.width (.reg d.index) (.imm d.limit), d.cmpLen⟩) i a =
      (.tau, d.compare a) := by
    simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand, compare, flags,
      Cpu.advance, Cpu.setRip]
  have l : (d.compare a).isa.stopped = false := live
  have test : Cc.a.eval (d.compare a).isa.flags = decide (d.count ≤ (a.isa.regs.get d.index).toNat) :=
    d.above a.isa fits
  unfold target cost at *
  split <;> rename_i h <;> simp only [h, ↓reduceIte] at canon
  · let z := retire (d.compare a) ((d.compare a).isa.setRip (d.next a.isa.rip + d.fallback))
    refine ⟨z, .next (.head _) ⟨live, by simp⟩ cmp
      (.next (.tail _ (.head _)) ⟨l, by simp⟩ ?_ (.done _)), rfl, live, rfl⟩
    have nr : (d.compare a).isa.rip + BitVec.ofNat 64 d.jaLen = d.next a.isa.rip := rfl
    simp [effect, step, l, test, h, Cpu.setRipChecked, nr, canon, z, Cpu.setRip]
  · let z := retire (d.addBase a) ((d.addBase a).isa.setRip (d.dest a.isa))
    refine ⟨z, ?_, rfl, live, rfl⟩
    refine .next (.head _) ⟨live, by simp⟩ cmp ?_
    refine .next (.tail _ (.head _)) ⟨l, by simp⟩ (b := d.fall a) ?_ ?_
    · simp [effect, step, l, test, h, fall]; rfl
    refine .next (.tail _ (.tail _ (.head _))) ⟨live, by simp⟩ (b := d.address a) ?_ ?_
    · have lf : (d.fall a).isa.stopped = false := live
      simp [effect, step, lf, address, Ea.offset]; rfl
    refine .next (.tail _ (.tail _ (.tail _ (.head _)))) ⟨live, by simp⟩ (d.load_step a i ok live) ?_
    refine .next (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ⟨live, by simp⟩
      (d.add_step a i ok live) ?_
    refine .next (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ⟨live, by simp⟩
      ?_ (.done _)
    have la : (d.addBase a).isa.stopped = false := live
    have value : (d.addBase a).isa.getReg .q d.dst = d.dest a.isa := by
      simp [addBase, retire, Cpu.advance, Cpu.getReg, Cpu.setReg]
    simp [effect, step, la, Cpu.readOperand, value, Cpu.setRipChecked, canon, z, Cpu.setRip]

end Dispatch
end Solver.Binary.JumpTable
