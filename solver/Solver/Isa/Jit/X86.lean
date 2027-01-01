import Solver.Binary.Decode
import Solver.Isa.Jit.Effect
import Solver.Isa.Bytes

/-! Long-mode scalar encodings. Decode by checking a typed witness against
the complete byte string. The selected forms use REX as needed, ModRM
registers or base + disp32 and signed imm8 / imm32 / rel32 fields. -/
namespace Solver.Isa.Jit.X64
open X86 Solver.Core

/-- Fetch can provide lookahead. Select the first exact instruction slice
before applying any effect filter, so a rejected operation cannot be
skipped in favour of a longer candidate. -/
def decodeWindow (bs : List UInt8) : Option (Solver.Binary.Insn × Nat) :=
  (List.range (min 15 bs.length)).findSome? fun j =>
    (Solver.Binary.decode (bs.take (j+1))).map (·, j+1)

theorem decodeWindow_exact {bs : List UInt8} {i : Solver.Binary.Insn} {n : Nat}
    (ok : decodeWindow bs = some (i, n)) :
    0 < n ∧ n ≤ 15 ∧ n ≤ bs.length ∧ Solver.Binary.decode (bs.take n) = some i := by
  obtain ⟨j, mem, hit⟩ := List.exists_of_findSome?_eq_some ok
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hit
  obtain ⟨_, h, rfl, rfl⟩ := hit
  rw [List.mem_range] at mem
  exact ⟨by omega, by omega, by omega, h⟩

inductive Alu where
  | add | adc | or | and | sub | xor
  deriving DecidableEq

def Alu.kind : Alu → BinKind
  | .add => .add | .adc => .adc | .or => .or | .and => .and | .sub => .sub | .xor => .xor

def Alu.field : Alu → Nat
  | .add => 0 | .adc => 2 | .or => 1 | .and => 4 | .sub => 5 | .xor => 6

def Alu.eval (k : Alu) (sz : Size) (a b : Word) (cf : Bool) : Word :=
  Value.trunc sz (match k with
    | .add => a + b | .adc => a + b + Flags.carryVal cf
    | .or => a ||| b | .and => a &&& b | .sub => a - b | .xor => a ^^^ b)

inductive Source where
  | reg (r : GPR)
  | imm (v : BitVec 32)
  | short (v : BitVec 8)

def Source.operand : Source → Operand
  | .reg r => .reg r
  | .imm v => .imm (v.signExtend 64)
  | .short v => .imm (v.signExtend 64)

inductive Code where
  | alu (wide : Bool) (k : Alu) (dst : GPR) (src : Source)
  | mov (load wide : Bool) (r base : GPR) (disp : BitVec 32)
  | branch (cc : Cc) (disp : BitVec 32)
  | jump (disp : BitVec 32)
  | call (disp : BitVec 32)
  | exit

def family : Code → Family
  | .alu true _ _ (.reg _) => .alu64Reg
  | .alu true _ _ _ => .alu64Imm
  | .alu false .. => .alu32
  | .mov true .. => .load
  | .mov false .. => .store
  | .branch .. => .branch | .jump .. => .jump | .call .. => .call | .exit => .exit

private def ccField : Cc → Nat
  | .o => 0 | .no => 1 | .b => 2 | .ae => 3 | .e => 4 | .ne => 5 | .be => 6 | .a => 7
  | .s => 8 | .ns => 9 | .p => 10 | .np => 11 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

private def modRM (wide : Bool) (opcode mode reg : Nat) (rm : GPR) : Bytes :=
  let b := rm.index.val
  let rex := 64 + (if wide then 8 else 0) + 4 * (reg / 8) + b / 8
  (if rex = 64 then [] else [BitVec.ofNat 8 rex]) ++
    [BitVec.ofNat 8 opcode, BitVec.ofNat 8 (mode * 64 + reg % 8 * 8 + b % 8)] ++
    (if mode ≠ 3 ∧ b % 8 = 4 then [0x24] else [])

private def le32 (v : BitVec 32) := Klean.Isa.bytesOfWith (v.setWidth 64) 4

def encode : Code → Bytes
  | .alu w k d (.reg r) => modRM w (8 * k.field + 1) 3 r.index.val d
  | .alu w k d (.short v) => modRM w 0x83 3 k.field d ++ [v]
  | .alu w k d (.imm v) => modRM w 0x81 3 k.field d ++ le32 v
  | .mov load w r b v => modRM w (if load then 0x8b else 0x89) 2 r.index.val b ++ le32 v
  | .branch cc v => [0x0f, BitVec.ofNat 8 (0x80 + ccField cc)] ++ le32 v
  | .jump v => 0xe9 :: le32 v
  | .call v => 0xe8 :: le32 v
  | .exit => [0xc3]

def width (wide : Bool) : Size := if wide then .q else .d

def operation : Code → Op
  | .alu w k d src => .bin k.kind (width w) (.reg d) src.operand
  | .mov load w r b v =>
    let m := Operand.mem { base := some b, disp := v.signExtend 64 }
    if load then .mov (width w) (.reg r) m else .mov (width w) m (.reg r)
  | .branch cc v => .jcc cc (v.signExtend 64)
  | .jump v => .jmp (.rel (v.signExtend 64))
  | .call v => .call (.rel (v.signExtend 64))
  | .exit => .ret

def instr (op : Code) : Instr := ⟨operation op, (encode op).length⟩

def decode (op : Code) (bs : Bytes) : Option Instr :=
  if bs = encode op then some (instr op) else none

def observe (s : Cpu) : Snapshot GPR := ⟨s.rip, s.regs.get, s.mem.read⟩

def stores (a v : Word) : Nat → Writes
  | 0 => []
  | n + 1 => (a, v.setWidth 8) :: stores (a + 1) (v >>> 8) n

theorem write_bytes (m : Mem) (a v : Word) (n : Nat) :
    (m.writeN a v n).read = patch m.read (stores a v n) := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    rw [Mem.writeN, stores, patch, ih]
    congr 1
    funext x
    by_cases h : x = a <;> simp [h]

def effect (op : Code) (s : Cpu) : Delta GPR :=
  let next := s.rip + BitVec.ofNat 64 (encode op).length
  let sp := s.regs.get .rsp
  match op with
  | .alu w k d src =>
    let sz := width w
    let a := s.getReg sz d
    let b := match src with
      | .reg r => s.getReg sz r
      | .imm v => Value.trunc sz (v.signExtend 64)
      | .short v => Value.trunc sz (v.signExtend 64)
    { pc := next, dst := some (d, Value.writeView sz (s.regs.get d) (k.eval sz a b s.flags.cf)) }
  | .mov load w r b v =>
    let a := s.regs.get b + v.signExtend 64
    let sz := width w
    if load then
      { pc := next, dst := some (r, Value.writeView sz (s.regs.get r) (s.readMem sz a)) }
    else { pc := next, writes := stores a (s.getReg sz r) sz.bytes }
  | .branch cc v => { pc := if cc.eval s.flags then next + v.signExtend 64 else next }
  | .jump v => { pc := next + v.signExtend 64 }
  | .call v => ⟨next + v.signExtend 64, some (.rsp, sp - 8), stores (sp - 8) next 8⟩
  | .exit => { pc := s.readMem .q sp, dst := some (.rsp, sp + 8) }

def valid (op : Code) (s : Cpu) : Prop :=
  match op with
  | .branch cc _ => cc.eval s.flags → canonical (effect op s).pc
  | .jump .. | .call .. | .exit => canonical (effect op s).pc
  | _ => True

private theorem reg_write (rs : Regs) (d : GPR) (v : Word) :
    (rs.set d v).get = fun r => if r = d then v else rs.get r := by
  funext r
  by_cases h : r = d <;> simp [h, Ne.symm, Regs.get_set_ne]

/-- A straight-line register operation. Flags and undefined bits are
threaded through the whole state, including across carry dependencies. -/
structure Arithmetic where
  wide : Bool
  kind : Alu
  dst : GPR
  src : Source

namespace Arithmetic
open Klean.Isa.IsaDischarge

def code (a : Arithmetic) := Code.alu a.wide a.kind a.dst a.src

def update (a : Arithmetic) (s : Cpu) : Cpu :=
  let sz := width a.wide
  let x := s.getReg sz a.dst
  let y := s.readOperand sz s.rip a.src.operand
  let v := a.kind.eval sz x y s.flags.cf
  let t := match a.kind with
    | .add => s.setFlags (Flags.add sz x y s.flags)
    | .adc => s.setFlags (Flags.adc sz x y s.flags.cf s.flags)
    | .sub => s.setFlags (Flags.sub sz x y s.flags)
    | _ => s.undefBit.2.setFlags (Flags.logic sz v s.undefBit.1 s.flags)
  (t.setReg sz a.dst v).advance (encode a.code).length

theorem single (a : Arithmetic) : x86 [instr a.code] a.update := by
  apply x86_one
  intro s live
  obtain ⟨w, k, d, src⟩ := a
  cases src <;> cases k <;> refine ⟨?_, live⟩ <;>
    simp only [code, instr, operation, Source.operand, Alu.kind, step, live, Bool.false_eq_true,
      ite_false] <;> rfl

def bytes (ops : List Arithmetic) := ops.flatMap fun a => encode a.code

def run (ops : List Arithmetic) (s : Cpu) := ops.foldl (fun t a => a.update t) s

theorem sequence (ops : List Arithmetic) (bs : Bytes) (h : bytes ops = bs) :
    bytes ops = bs ∧ x86 (ops.map fun a => instr a.code) (run ops) := by
  refine ⟨h, ?_⟩
  clear h
  induction ops with
  | nil => exact emptyMemoryClobber
  | cons a ops ih => exact x86_append (single a) ih

end Arithmetic

theorem step_effect (op : Code) (s : Cpu) (live : s.stopped = false) (ok : valid op s) :
    (step (instr op) s).stopped = false ∧
    observe (step (instr op) s) = (effect op s).apply (observe s) := by
  cases op with
  | alu w k d src =>
    let a : Arithmetic := ⟨w, k, d, src⟩
    have eq : step (instr (.alu w k d src)) s = a.update s := (a.single s live).1
    rw [eq]
    refine ⟨(a.single s live).2, ?_⟩
    cases src <;> cases k <;>
      simp [a, Arithmetic.update, Arithmetic.code, observe, Cpu.advance, Cpu.setReg,
        Cpu.readOperand, Source.operand, Cpu.setFlags, Cpu.undefBit, effect, Delta.apply,
        reg_write, patch]
  | mov load w r b v =>
    cases load <;> simp [instr, operation, step, live, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.readOperand, Ea.addr, Ea.offset, observe, Cpu.setReg, Cpu.setRip,
      Cpu.writeMem, Mem.writeSize, write_bytes, reg_write, Delta.apply, effect, patch] <;> exact live
  | branch cc v =>
    by_cases take : cc.eval s.flags = true
    · have target := ok take
      simp [effect, take] at target
      simp [instr, operation, step, live, take, Cpu.setRipChecked, target, observe, effect,
        Delta.apply, patch]
      exact live
    · simp [instr, operation, step, live, take, Cpu.setRip, observe, effect, Delta.apply, patch]
      exact live
  | jump v | call v | exit =>
    simp only [valid, effect] at ok
    simp [instr, operation, step, live, Cpu.setRipChecked, ok, Cpu.push, Cpu.setReg, Cpu.setRip,
      Cpu.writeMem, Mem.writeSize, write_bytes, reg_write, observe, effect, Delta.apply,
      Value.writeView, Size.bytes, patch] <;> exact live

def fetch (s : Cpu) (n : Nat) : Bytes :=
  (List.range n).map fun j => s.mem.read (s.rip + BitVec.ofNat 64 j)

theorem fetched {op : Code} {s : Cpu} {bs : Bytes}
    (checked : (decode op bs).isSome = true) (bound : fetch s bs.length = bs) :
    decode op (fetch s (instr op).len) = some (instr op) := by
  by_cases eq : bs = encode op
  · subst bs
    simp [instr, bound, decode]
  · simp [decode, eq] at checked

def execute (op : Code) (s : Cpu) : Cpu :=
  match decode op (fetch s (instr op).len) with
  | some i => step i s
  | none => s.halt (.unimplemented "instruction bytes disagree with the selected encoding")

open Solver.Machine.Arch.X86 in
def backend (p : Platform) : Backend (platform p) Code GPR where
  family := family
  check op bs := (decode op bs).isSome
  ready op bs a := fetch a.isa bs.length = bs ∧ valid op a.isa
  live a := a.isa.stopped = false
  observe a := observe a.isa
  execute op a := retire a (execute op a.isa)
  effect op a := effect op a.isa
  correct := by
    intro op bs a checked h live
    have eq := fetched (op := op) (s := a.isa) (bs := bs) checked h.1
    change (execute op a.isa).stopped = false ∧ observe (execute op a.isa) = _
    unfold execute
    rw [eq]
    exact step_effect op a.isa live h.2

end Solver.Isa.Jit.X64
