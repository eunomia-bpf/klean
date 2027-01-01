import Solver.Binary.Decode
import Solver.EndToEnd.Instruction

/-! A byte TEST reads at a register plus a displacement and leaves the
masked byte in neither operand. The ordinary instruction observation omits
flags, so we also check the condition on the selected retiring CPU. -/
namespace Solver.Certificate.TestByte
open Solver.Core Solver.EndToEnd.Instruction _root_.X86

def op (base : GPR) (disp : Val) (mask : BitVec 8) : Op :=
  .bin .test .b (.mem { base := some base, disp }) (.imm (mask.signExtend 64))

def instr (base : GPR) (disp : Val) (mask : BitVec 8) (len : Nat) : Instr := ⟨op base disp mask, len⟩

def masked (base : GPR) (disp : Val) (mask : BitVec 8) (s : Cpu) : Val :=
  s.readMem .b (s.regs.get base + disp) &&& mask.zeroExtend 64

def effect (base : GPR) (disp : Val) (mask : BitVec 8) (len : Nat) (s : Cpu) : Cpu :=
  let (af, t) := s.undefBit
  (t.setFlags (Flags.logic .b (masked base disp mask s) af s.flags)).advance len

private theorem low (x : Val) (mask : BitVec 8) :
    Value.trunc .b (x &&& Value.trunc .b (mask.signExtend 64)) = x &&& mask.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.trunc, BitVec.getLsbD_and, Size.mask_getLsbD, Size.bits,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases h : i < 8
  · simp [h, hi]
  · simp [h, BitVec.getLsbD_of_ge mask i (Nat.le_of_not_gt h)]

theorem checked (base : GPR) (disp : Val) (mask : BitVec 8) (len : Nat) :
    Klean.Isa.IsaDischarge.x86 [instr base disp mask len] (effect base disp mask len) := by
  apply Klean.Isa.IsaDischarge.x86_one
  intro s live
  refine ⟨?_, live⟩
  simp [instr, op, X86.step, live, Cpu.readOperand, Ea.addr, Ea.offset, wellFormed2,
    Operand.isMem, low, masked, effect, Cpu.advance]
  rfl

/-- Z and NZ are opposite observations of the same flags. -/
def output (nz : Bool) (s : Cpu) : Bool :=
  if nz then Cc.ne.eval s.flags else Cc.e.eval s.flags

theorem condition (base : GPR) (disp : Val) (mask : BitVec 8) (len : Nat) (nz : Bool) (s : Cpu) :
    output nz (effect base disp mask len s) =
      (if nz then masked base disp mask s != 0 else masked base disp mask s == 0) := by
  have trunc : Value.trunc .b (masked base disp mask s) = masked base disp mask s := by
    unfold masked
    rw [← low, Value.trunc_trunc]
  change (if nz then !Value.isZero .b (masked base disp mask s) else Value.isZero .b (masked base disp mask s)) = _
  rw [Value.isZero, trunc]
  rfl

def entry (base : GPR) (disp : Val) (mask : BitVec 8) (len : Nat) : Entry where
  op := instr base disp mask len
  effect s := observe (s.advance len)

/-- Keep the complete decode and ordinary occurrence contract. At the
same selected step, read the condition from the retiring CPU, with no
assumption about the result or the contents of memory. -/
def Receipt (bs : List UInt8) (base : GPR) (disp : Val) (mask : BitVec 8) (nz : Bool)
    (selectKey : EnvSpec.Asm.Key → Bool) : Prop :=
  let e := entry base disp mask bs.length
  let table := occurrences selectKey e
  Solver.Binary.decode bs = some (.user e.op) ∧ Verified table ∧
  ∀ {p : Platform} (M : MachineSemantics (Target p)) (dispatch : Dispatch p),
    AllAssumptionsHold (residual M dispatch table) →
    ∀ s l t, M.step s l t → ∀ i k, dispatch s l t = some (i, k) → selectKey k = true →
      let a : Machine.Arch.X86.State := (s.cpus i).arch
      let b : Machine.Arch.X86.State := (t.cpus i).arch
      output nz b.isa = (if nz then masked base disp mask a.isa != 0 else masked base disp mask a.isa == 0)

theorem replay {bs : List UInt8} {base : GPR} {disp : Val} {mask : BitVec 8}
    (dec : Solver.Binary.decode bs = some (.user (instr base disp mask bs.length)))
    (nz : Bool) (selectKey : EnvSpec.Asm.Key → Bool) : Receipt bs base disp mask nz selectKey := by
  have ok := checked base disp mask bs.length
  refine ⟨dec, Solver.EndToEnd.Instruction.replay ?_ selectKey, ?_⟩
  · intro s
    have h := (ok {s with ms := none} rfl).1
    have data := congrArg observe h
    exact data
  · intro p M dispatch ledger s l t step i k selected hit
    have h := ledger.1 s l t step i k (entry base disp mask bs.length) selected
      (by simp [occurrences, hit])
    obtain ⟨⟨_, _, cpu⟩, _⟩ := Solver.Isa.x86_effect k.site ok i _ _ _ h
    dsimp only
    rw [cpu]
    exact condition _ _ _ _ _ _

end Solver.Certificate.TestByte
