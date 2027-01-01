import Solver.Isa.Jit.Elf
import Solver.Binary.Decode

/-! Long-mode LOCK with a memory destination. Each successful decode consumes
the entire proposed instruction, including SIB, displacement and immediate.
Only the forms with a proved single-address update are accepted. -/
namespace Solver.Machine.Memory.Locked
open _root_.X86 Solver.Isa.Jit.X64

inductive Modify where
  | set | reset | toggle

def Modify.kind : Modify → BitKind
  | .set => .bts | .reset => .btr | .toggle => .btc

def Modify.apply (k : Modify) (sz : Size) (v : Val) (n : Nat) : Val :=
  let mask := BitVec.ofNat 64 1 <<< n
  Value.trunc sz (match k with
    | .set => v ||| mask | .reset => v &&& ~~~mask | .toggle => v ^^^ mask)

inductive Action where
  | bitImm (op : Modify) (bit : BitVec 8)
  | bitReg (op : Modify) (reg : GPR)
  | inc | dec
  | binary (op : Alu) (src : Source)
  | xadd (src : GPR)
  | cmpxchg (src : GPR)

structure Code where
  size : Size
  ea : Ea
  action : Action
  len : Nat

private def arithmetic (field : Nat) : Option Alu :=
  [Alu.add, .or, .adc, .and, .sub, .xor].find? (fun k => k.field == field)

private def parse (opcode rex : Nat) (a : Solver.Binary.Decode.Args) : Option Action := do
  let field := a.digit
  let r := GPR.ofIndex (Fin.ofNat 16 a.r)
  let args := a.rest.map UInt8.ofNat
  if opcode == 0x0fba then
    let [b] := args | none
    let k ← match field with
      | 5 => some Modify.set | 6 => some .reset | 7 => some .toggle | _ => none
    return .bitImm k b.toBitVec
  if opcode == 0x80 || opcode == 0x81 || opcode == 0x83 then
    let k ← arithmetic field
    match args with
    | [b] =>
      guard (opcode != 0x81)
      return .binary k (.short b.toBitVec)
    | [a,b,c,d] =>
      guard (opcode == 0x81)
      return .binary k (.imm (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec))
    | _ => none
  else
    guard args.isEmpty
    match opcode with
    | 0xff => match field with
      | 0 => return .inc
      | 1 => return .dec
      | _ => none
    | 0x0fab => return .bitReg .set r
    | 0x0fb3 => return .bitReg .reset r
    | 0x0fbb => return .bitReg .toggle r
    | 0x0fb1 => return .cmpxchg r
    | 0x0fc1 => return .xadd r
    | _ =>
      guard (opcode < 64 && (opcode % 8 == 1 || (opcode % 8 == 0 && rex != 0)))
      return .binary (← arithmetic (opcode / 8)) (.reg r)

def decode (bs : List UInt8) : Option Code := do
  let 0xf0 :: tail := bs | none
  let (rex, rest) := match tail with
    | b :: more => if b.toNat / 16 == 4 then (b.toNat, more) else (0, tail)
    | [] => (0, [])
  let (opcode, modrm, rest) ← match rest with
    | 0x0f :: b :: m :: more => some (0x0f00 + b.toNat, m.toNat, more)
    | b :: m :: more => some (b.toNat, m.toNat, more)
    | _ => none
  let size := if opcode == 0x80 || (opcode < 64 && opcode % 8 == 0) then Size.b else width (rex.testBit 3)
  let a ← Solver.Binary.Decode.modRM none rex size (modrm :: rest.map UInt8.toNat)
  let .mem ea := a.rm | none
  return ⟨size, { ea with lock := true }, ← parse opcode rex a, bs.length⟩

def Code.instr (c : Code) : Instr :=
  let dst := Operand.mem c.ea
  let op := match c.action with
    | .bitImm k b => Op.bit k.kind c.size dst (.imm (b.setWidth 64))
    | .bitReg k r => Op.bit k.kind c.size dst (.reg r)
    | .inc => Op.un .inc c.size dst
    | .dec => Op.un .dec c.size dst
    | .binary k arg => Op.bin k.kind c.size dst arg.operand
    | .xadd r => Op.xadd c.size dst r
    | .cmpxchg r => Op.cmpxchg c.size dst r
  ⟨op, c.len⟩

def Code.next (c : Code) (s : Cpu) := s.rip + BitVec.ofNat 64 c.len
-- Register bit offsets are signed and can address a different byte.
def Code.addr (c : Code) (s : Cpu) : Val :=
  match c.action with
  | .bitReg _ r => bitStringByte s c.size c.ea r false (c.next s)
  | _ => c.ea.addr s (c.next s)

def Code.access (c : Code) : Size :=
  match c.action with
  | .bitReg .. => .b
  | _ => c.size

def Code.safe (c : Code) (s : Cpu) : Bool :=
  match c.action with
  | .bitReg .. => canonical (c.addr s)
  | _ => true

def Code.old (c : Code) (s : Cpu) := s.readMem c.access (c.addr s)

def Code.result (c : Code) (s : Cpu) : Option Val :=
  let v := c.old s
  match c.action with
  | .bitReg k r => some (k.apply .b v ((s.getReg c.size r).toNat % 8))
  | .bitImm k b => some (k.apply c.size v
      ((s.readOperand c.size (c.next s) (.imm (b.setWidth 64))).toNat % c.size.bits))
  | .inc => some (Flags.addResult c.size v 1)
  | .dec => some (Flags.subResult c.size v 1)
  | .binary k src =>
    some (k.eval c.size v (s.readOperand c.size (c.next s) src.operand) s.flags.cf)
  | .xadd r => some (Flags.addResult c.size v (s.getReg c.size r))
  | .cmpxchg r =>
    if Value.trunc c.size (s.getReg c.size .rax) == Value.trunc c.size v then
      some (s.getReg c.size r) else none

def Code.updated (c : Code) (s : Cpu) : Mem :=
  match c.result s with
  | none => s.mem
  | some v => s.mem.writeSize c.access (c.addr s) v

-- XADD writes the old value into its source register before the ISA store.
def Code.valid (c : Code) : Bool :=
  c.ea.lock && match c.action with
    | .xadd r => decide (c.ea.base ≠ some r ∧ c.ea.index ≠ some r)
    | _ => true

private theorem address_preserved (ea : Ea) (s : Cpu) (n : Val) (r : GPR)
    (b : ea.base ≠ some r) (i : ea.index ≠ some r) (sz : Size) (v : Val) :
    ea.addr (s.setReg sz r v) n = ea.addr s n := by
  have hb : ∀ a, ea.base = some a → r ≠ a := by rintro a h rfl; exact b h
  have hi : ∀ a, ea.index = some a → r ≠ a := by rintro a h rfl; exact i h
  cases h : ea.base <;> cases k : ea.index <;>
    simp_all [Ea.addr, Ea.offset, Cpu.setReg, Cpu.segBase]

private theorem legal (c : Code) : c.instr.op.lockIllegal = false := by
  obtain ⟨sz, ea, op, n⟩ := c
  cases op with
  | bitReg k _ | bitImm k _ => cases k <;> simp [Code.instr, Modify.kind, Op.lockIllegal,
      Op.lockable, Operand.isMem]
  | binary k a => cases k <;> simp [Code.instr, Alu.kind, Op.lockIllegal, Op.lockable, Operand.isMem]
  | _ => simp [Code.instr, Op.lockIllegal, Op.lockable, Operand.isMem]

theorem fault (c : Code) (s : Cpu) (live : s.ms = none) (bad : c.safe s = false) :
    let t := X86.step c.instr s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.rip = s.rip ∧ t.stopped = true := by
  simp only [X86.step, legal, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false]
  obtain ⟨sz, ea, op, n⟩ := c
  cases op <;> simp [Code.safe, Code.addr, Code.next] at bad
  simp [Code.instr, bad, Cpu.halt, live]

set_option maxHeartbeats 500000 in
theorem effect (c : Code) (ok : c.valid = true) (s : Cpu) (live : s.stopped = false)
    (safe : c.safe s = true) :
    let t := X86.step c.instr s
    t.stopped = false ∧ t.rip = c.next s ∧ t.mem = c.updated s := by
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  obtain ⟨sz, ea, op, n⟩ := c
  cases op with
  | bitImm k b =>
    cases k <;> simp [Code.instr, Modify.kind, Cpu.undefBit, Cpu.setFlags, Cpu.writeOperand,
      Cpu.setRip, Cpu.writeMem, Code.next, Code.updated, Code.result, Code.old, Code.addr,
      Code.access, Modify.apply, Cpu.readOperand] <;> exact ⟨live, rfl⟩
  | bitReg k r =>
    simp [Code.safe, Code.addr, Code.next] at safe
    cases k <;> simp [Code.instr, Modify.kind, safe, Cpu.undefBit, Cpu.setFlags,
      Cpu.setRip, Cpu.writeMem, Code.next, Code.updated, Code.result, Code.old, Code.addr,
      Code.access, Modify.apply] <;> exact live
  | inc | dec =>
    exact ⟨live, rfl, rfl⟩
  | binary k arg =>
    cases arg <;> cases k <;>
      exact ⟨live, rfl, rfl⟩
  | cmpxchg r =>
    simp [Code.instr, Code.updated, Code.result, Code.old, Code.addr, Code.access, Code.next,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Operand.isImm]
    split <;> simp_all only <;> exact ⟨live, rfl, rfl⟩
  | xadd r =>
    simp [Code.valid] at ok
    simp only [Code.instr, Bool.false_eq_true, ite_false, Cpu.writeOperand,
      Cpu.readOperand, Operand.isImm, Cpu.setFlags, Code.next, Code.updated, Code.result,
      Code.addr, Code.old, Code.access, Cpu.setRip, Cpu.writeMem]
    rw [address_preserved _ _ _ _ ok.2.1 ok.2.2]
    exact ⟨live, trivial, rfl⟩

def Code.writes (c : Code) (s : Cpu) : Solver.Isa.Jit.Writes :=
  match c.result s with
  | none => []
  | some v => stores (c.addr s) v c.access.bytes

theorem patch (c : Code) (s : Cpu) :
    (c.updated s).read = Solver.Isa.Jit.patch s.mem.read (c.writes s) := by
  unfold Code.updated Code.writes
  cases c.result s with
  | none => rfl
  | some v => exact write_bytes _ _ _ _

end Solver.Machine.Memory.Locked
