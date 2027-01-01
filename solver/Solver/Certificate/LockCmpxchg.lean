import Solver.EndToEnd.Instruction

/-! Sequential memory CMPXCHG. The ordinary instruction contract projects
away flags. Keep the comparison and the accumulator result on the very
same step. Decoding, operand allocation and dispatch remain external. -/
namespace Solver.Certificate.LockCmpxchg
open Solver.Core Solver.EndToEnd.Instruction _root_.X86
open Klean.Isa.IsaDischarge (locked x86 x86LockCmpxchg)

private theorem low_eq (sz : Size) (a b : Val) :
    Value.trunc sz a = Value.trunc sz b ↔ a.setWidth sz.bits = b.setWidth sz.bits := by
  simp only [← BitVec.toNat_inj, Value.trunc, BitVec.toNat_and, BitVec.toNat_setWidth,
    show sz.mask.toNat = 2^sz.bits - 1 by cases sz <;> decide, Nat.and_two_pow_sub_one_eq_mod]

theorem sub_zero (sz : Size) (a b : Val) (f : Flags) :
    (Flags.sub sz a b f).zf = (Value.trunc sz a == Value.trunc sz b) := by
  change Value.isZero sz (Flags.subResult sz a b) = _
  rw [Value.isZero, Flags.subResult, Value.trunc_trunc]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have width : sz.bits ≤ 64 := by cases sz <;> decide
  have zero : Value.trunc sz 0 = 0 := by simp [Value.trunc]
  rw [← zero, low_eq, low_eq, show (0 : Val).setWidth sz.bits = 0#(sz.bits) by cases sz <;> rfl,
    BitVec.sub_eq_add_neg,
    BitVec.setWidth_add _ _ width, BitVec.setWidth_neg_of_le width, ← BitVec.sub_eq_add_neg,
    BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

def instr (sz : Size) (base src : GPR) (len : Nat) : Instr :=
  ⟨.cmpxchg sz (locked base) src, len⟩

def matchesOld (sz : Size) (base : GPR) (s : Cpu) : Bool :=
  Value.trunc sz (s.getReg sz .rax) == Value.trunc sz (s.readMem sz (s.regs.get base))

def effect (sz : Size) (base src : GPR) (len : Nat) (s : Cpu) : Cpu :=
  let a := s.regs.get base
  let old := s.readMem sz a
  let t := s.setFlags (Flags.sub sz (s.getReg sz .rax) old s.flags)
  if matchesOld sz base s then (t.writeMem sz a (s.getReg sz src)).advance len
  else (t.setReg sz .rax old).advance len

/-- The accumulator view returns the original memory operand in either branch. -/
theorem result (sz : Size) (base src : GPR) (len : Nat) (s : Cpu) :
    let t := effect sz base src len s
    t.flags.zf = matchesOld sz base s ∧
      t.getReg sz .rax = Value.trunc sz (s.readMem sz (s.regs.get base)) := by
  simp only [effect]
  split <;> rename_i h
  · refine ⟨sub_zero _ _ _ _, ?_⟩
    have eq := beq_iff_eq.mp h
    simpa [Cpu.getReg] using eq
  · refine ⟨sub_zero _ _ _ _, ?_⟩
    simp [Cpu.advance, Cpu.getReg, Cpu.setReg]

def entry (sz : Size) (base src : GPR) (len : Nat) : Entry where
  op := instr sz base src len
  effect s := observe (effect sz base src len s)

def Receipt (sz : Size) (base src : GPR) (len : Nat)
    (selectKey : EnvSpec.Asm.Key → Bool) : Prop :=
  let table := occurrences selectKey (entry sz base src len)
  Verified table ∧
  ∀ {p : Platform} (M : MachineSemantics (Target p)) (dispatch : Dispatch p),
    AllAssumptionsHold (residual M dispatch table) →
    ∀ s l t, M.step s l t → ∀ i k, dispatch s l t = some (i, k) → selectKey k = true →
      let a : Machine.Arch.X86.State := (s.cpus i).arch
      let b : Machine.Arch.X86.State := (t.cpus i).arch
      b.isa = effect sz base src len a.isa ∧ b.isa.flags.zf = matchesOld sz base a.isa ∧
        b.isa.getReg sz .rax = Value.trunc sz (a.isa.readMem sz (a.isa.regs.get base))

theorem replay (sz : Size) (base src : GPR) (len : Nat) (selectKey : EnvSpec.Asm.Key → Bool) :
    Receipt sz base src len selectKey := by
  have ok : x86 [instr sz base src len] (effect sz base src len) := x86LockCmpxchg sz base src len
  refine ⟨Solver.EndToEnd.Instruction.replay ?_ selectKey, ?_⟩
  · intro s
    exact congrArg observe (ok {s with ms := none} rfl).1
  · intro p M dispatch ledger s l t step i k selected hit
    have h := ledger.1 s l t step i k (entry sz base src len) selected
      (by simp [occurrences, hit])
    obtain ⟨⟨_, _, cpu⟩, _⟩ := Solver.Isa.x86_effect k.site ok i _ _ _ h
    dsimp only
    rw [cpu]
    exact ⟨rfl, result _ _ _ _ _⟩

end Solver.Certificate.LockCmpxchg
