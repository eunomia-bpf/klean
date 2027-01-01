import Solver.Machine.Memory.Linked
import Solver.Machine.Memory
import Solver.Isa.Jit.Elf
import Solver.Isa.Jit.Body

/-! Decode complete straight-line x86-64 leaves from a fixed link image.
Instruction fetch is flat. Operand loads use the ISA byte view. No faults
from address translation or asynchronous text replacement are inferred. -/
namespace Solver.Machine.Memory.Leaf
open Solver.Core Solver.Machine Solver.Machine.Arch.X86 Solver.Isa.Jit _root_.X86

inductive Action where
  | landing
  | mov (size : Size) (dst : GPR) (src : Operand)
  | lea (size : Size) (dst : GPR) (addr : Ea)
  | binary (size : Size) (kind : BinKind) (dst : GPR) (src : Operand)
  | store (size : Size) (addr : Ea) (src : GPR)

def Action.op : Action → X86.Op
  | .landing => .endbr64
  | .mov z r src => .mov z (.reg r) src
  | .lea z r ea => .lea z r ea
  | .binary z k r src => .bin k z (.reg r) src
  | .store z ea r => .mov z (.mem ea) (.reg r)

def Action.safe : Action → Bool
  | .landing => true
  | .mov _ r src | .binary _ _ r src => decide (r ≠ .rsp) && !src.locked
  | .lea _ r ea => decide (r ≠ .rsp) && !ea.lock
  | .store .. => false

structure Row where
  action : Action
  size : Nat

def Row.instr (r : Row) : Instr := ⟨r.action.op, r.size⟩

private def immediate (n : Nat) (xs : List UInt8) : Option (Val × List UInt8) := do
  let field := xs.take n
  guard (field.length == n)
  return (BitVec.ofNat 64 (Relocation.number field), xs.drop n)

private def signed (n : Nat) (xs : List UInt8) : Option (Val × List UInt8) := do
  let (v, rest) ← immediate n xs
  return ((v.setWidth (8*n)).signExtend 64, rest)

private def reg (idx : Nat) := GPR.ofIndex (Fin.ofNat 16 idx)

private def operand (rex mode low : Nat) (xs : List UInt8) : Option (Operand × List UInt8) := do
  let base := reg (low + 8 * (rex % 2))
  if mode == 3 then return (.reg base, xs)
  guard (low != 4) -- SIB
  let rel := mode == 0 && low == 5
  let (d, rest) ← signed (if rel || mode == 2 then 4 else mode) xs
  if rel then return (.mem { ripRel := true, disp := d }, rest)
  return (.mem { base := some base, disp := d }, rest)

private def alu (field : Nat) : Option BinKind :=
  [.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp][field]?

private def scalar (rex op : Nat) (xs : List UInt8) : Option (Action × List UInt8) := do
  let z := Continuation.X64.Code.size (rex.testBit 3)
  if 0xb0 ≤ op && op < 0xc0 then
    let short := op < 0xb8
    guard (!(short && rex == 0 && op % 8 ≥ 4)) -- high byte registers
    let (v, rest) ← immediate (if short then 1 else z.bytes) xs
    return (.mov (if short then .b else z) (reg (op % 8 + 8 * (rex % 2))) (.imm v), rest)
  let m :: tail := xs | none
  let field := m.toNat / 8 % 8
  let r := reg (field + 8 * (rex / 4 % 2))
  let (arg, more) ← operand rex (m.toNat / 64) (m.toNat % 8) tail
  if op == 0x8b then return (.mov z r arg, more)
  if op == 0x8d then
    let .mem ea := arg | none
    return (.lea z r ea, more)
  if op < 64 && op % 8 == 3 then return (.binary z (← alu (op / 8)) r arg, more)
  if op == 0x89 then
    if let .mem ea := arg then return (.store z ea r, more)
  let .reg dst false := arg | none
  if op == 0x89 then return (.mov z dst (.reg r), more)
  if op < 64 && op % 8 == 1 then return (.binary z (← alu (op / 8)) dst (.reg r), more)
  if op == 0xc7 && field == 0 then
    let (v, rest) ← signed 4 more
    return (.mov z dst (.imm v), rest)
  guard (op == 0x81 || op == 0x83)
  let (v, rest) ← signed (if op == 0x81 then 4 else 1) more
  return (.binary z (← alu field) dst (.imm v), rest)

def one : List UInt8 → Option (Action × List UInt8)
  | 0xf3 :: 0x0f :: 0x1e :: 0xfa :: rest => some (.landing, rest)
  | b :: tail => do
    if b.toNat / 16 == 4 then
      let op :: rest := tail | none
      scalar b.toNat op.toNat rest
    else scalar 0 b.toNat tail
  | [] => none

/-- The only terminal is a near return consuming the final byte. -/
def body : Nat → List UInt8 → Option (List Row)
  | 0, _ => none
  | _ + 1, [0xc3] => some []
  | n + 1, bs => do
    let (a, rest) ← one bs
    guard (rest.length < bs.length)
    return ⟨a, bs.length - rest.length⟩ :: (← body n rest)

def bytesLeft : List Row → Nat
  | [] => 1
  | r :: rs => r.size + bytesLeft rs

def check (bs : List UInt8) : Bool :=
  match body bs.length bs with
  | none => false
  | some rows => rows.all (·.action.safe) && bytesLeft rows == bs.length &&
    rows.any fun r =>
    match r.action with | .landing => false | _ => true

set_option maxHeartbeats 800000 in
theorem linear (r : Row) (safe : r.action.safe = true) (s : Cpu) (live : s.stopped = false) :
    let t := X86.step r.instr s
    t.stopped = false ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.rip = s.rip + BitVec.ofNat 64 r.size := by
  obtain ⟨a, n⟩ := r
  cases a with
  | store => contradiction
  | landing => simp [Row.instr, Action.op, X86.step, live, Cpu.setRip]; exact live
  | binary z k d src =>
    simp [Action.safe] at safe
    cases k <;> simp [Row.instr, Action.op, X86.step, live, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      safe.1, safe.2] <;> exact live
  | mov z d src | lea z d src =>
    simp [Action.safe] at safe
    simp [Row.instr, Action.op, X86.step, live, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, safe.1, safe.2]
    exact live

end Solver.Machine.Memory.Leaf
