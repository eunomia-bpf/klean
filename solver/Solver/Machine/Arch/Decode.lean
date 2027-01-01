/-
  Solver.Machine.Arch.Decode — Long-mode decoder from raw bytes to `X86.Instr`,
  restricted to common integer, move and branch forms.

  Every reader carries a proof that appending bytes after a successful read does
  not change its result. A decoded instruction therefore does not depend on the
  bytes that follow it. Encodings outside the selected forms decode to `none`.
  Agreement between this decoder and the processor is a hardware assumption.
-/
import Solver.Isa.X86

namespace Solver.Machine.Arch.Decode
open _root_.X86

structure Reader (α : Type) where
  run : List UInt8 → Option (α × List UInt8)
  ext : ∀ bs x rest tail, run bs = some (x, rest) → run (bs ++ tail) = some (x, rest ++ tail)

namespace Reader
variable {α β : Type}

def pure (x : α) : Reader α where
  run bs := some (x, bs)
  ext := by intro bs y rest tail h; cases h; rfl

def fail : Reader α where
  run _ := none
  ext := by intro _ _ _ _ h; cases h

def bind (p : Reader α) (f : α → Reader β) : Reader β where
  run bs := match p.run bs with
    | none => none
    | some (x, rest) => (f x).run rest
  ext := by
    intro bs y rest tail h
    cases first : p.run bs with
    | none => simp [first] at h
    | some r =>
      obtain ⟨x, mid⟩ := r
      simp only [first] at h
      simp only [p.ext _ _ _ tail first]
      exact (f x).ext _ _ _ tail h

instance : Monad Reader := { pure := pure, bind := bind }

def byte : Reader UInt8 where
  run
    | [] => none
    | b :: rest => some (b, rest)
  ext := by
    intro bs x rest tail h
    cases bs with
    | nil => cases h
    | cons b bs => cases h; rfl

/-- The next byte without consuming it. -/
def peek : Reader UInt8 where
  run
    | [] => none
    | b :: rest => some (b, b :: rest)
  ext := by
    intro bs x rest tail h
    cases bs with
    | nil => cases h
    | cons b bs => cases h; rfl

end Reader

open Reader

/-- Unsigned little-endian field of `n` bytes. -/
def le : Nat → Reader Nat
  | 0 => .pure 0
  | n + 1 => do
    let b ← byte
    let rest ← le n
    return b.toNat + 256 * rest

def imm8 : Reader Val := do
  let v ← le 1
  return (BitVec.ofNat 8 v).signExtend 64

def imm32 : Reader Val := do
  let v ← le 4
  return (BitVec.ofNat 32 v).signExtend 64

structure Prefix where
  seg : Option Seg := none
  data : Bool := false
  rep : Bool := false
  rex : Option Nat := none

def Prefix.bit (p : Prefix) (n : Nat) : Nat := (p.rex.getD 0) / 2 ^ n % 2
def Prefix.wide (p : Prefix) : Bool := p.bit 3 == 1

def Prefix.size (p : Prefix) : Size :=
  if p.wide then .q else if p.data then .w else .d

/-- Legacy prefixes in any order, then at most one REX byte. -/
def prefixes : Nat → Prefix → Reader Prefix
  | 0, _ => fail
  | fuel + 1, p => do
    let b ← peek
    let next (q : Prefix) : Reader Prefix := do
      let _ ← byte
      prefixes fuel q
    if b == 0x66 then next { p with data := true }
    else if b == 0x64 then next { p with seg := some .fs }
    else if b == 0x65 then next { p with seg := some .gs }
    -- CS, SS, DS and ES overrides have a zero base in long mode.
    else if b == 0x2e || b == 0x36 || b == 0x3e || b == 0x26 then next p
    else if b == 0xf3 then next { p with rep := true }
    else if b.toNat / 16 == 4 then do
      let _ ← byte
      return { p with rex := some (b.toNat % 16) }
    else return p

def gpr (n : Nat) : GPR := GPR.ofIndex (Fin.ofNat 16 n)

/-- Without REX, byte registers 4 to 7 name AH, CH, DH and BH. -/
def register (p : Prefix) (sz : Size) (n : Nat) : Operand :=
  if sz == .b && p.rex.isNone && 4 ≤ n && n < 8 then .reg (gpr (n - 4)) true
  else .reg (gpr n)

def scale : Nat → Scale
  | 0 => .s1 | 1 => .s2 | 2 => .s4 | _ => .s8

def displacement (mode : Nat) : Reader Val :=
  if mode == 1 then imm8 else if mode == 2 then imm32 else .pure 0

/-- The ModRM byte with its SIB and displacement: the register field
including REX.R, and the register or memory operand. -/
def modrm (p : Prefix) (sz : Size) : Reader (Nat × Operand) := do
  let m ← byte
  let mode := m.toNat / 64
  let field := m.toNat / 8 % 8 + 8 * p.bit 2
  let low := m.toNat % 8
  if mode == 3 then
    return (field, register p sz (low + 8 * p.bit 0))
  else if low == 4 then do
    let s ← byte
    let index := s.toNat / 8 % 8 + 8 * p.bit 1
    let base := s.toNat % 8
    let none_ := mode == 0 && base == 5
    let disp ← if none_ then imm32 else displacement mode
    return (field, .mem
      { base := if none_ then none else some (gpr (base + 8 * p.bit 0))
        index := if index == 4 then none else some (gpr index)
        scale := scale (s.toNat / 64), disp := disp, seg := p.seg })
  else if mode == 0 && low == 5 then do
    let disp ← imm32
    return (field, .mem { disp := disp, ripRel := true, seg := p.seg })
  else do
    let disp ← displacement mode
    return (field, .mem { base := some (gpr (low + 8 * p.bit 0)), disp := disp, seg := p.seg })

def aluKind : Nat → BinKind
  | 0 => .add | 1 => .or | 2 => .adc | 3 => .sbb
  | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

def condition : Nat → Cc
  | 0 => .o | 1 => .no | 2 => .b | 3 => .ae | 4 => .e | 5 => .ne | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

/-- An immediate of the operand size, at most 32 bits and sign-extended. -/
def immZ (sz : Size) : Reader Val :=
  match sz with
  | .b => imm8
  | .w => do
    let v ← le 2
    return (BitVec.ofNat 16 v).signExtend 64
  | _ => imm32

def shiftKind : Nat → Option ShiftKind
  | 4 => some .shl | 5 => some .shr | 7 => some .sar | _ => none

def shiftOp (sz : Size) (field : Nat) (dst : Operand) (amt : ShiftAmt) : Reader Op :=
  match shiftKind (field % 8) with
  | some k => .pure (.shift k sz dst amt)
  | none => fail

/-- Two-byte opcodes (`0F xx`). -/
def secondary (p : Prefix) : Reader Op := do
  let b ← byte
  let o := b.toNat
  let sz := p.size
  if p.rep && o != 0x1e then fail
  else if p.data && o / 16 == 8 then fail
  else if o == 0x1f then do
    let (_, dst) ← modrm p sz
    return .nop (some dst)
  else if o == 0x1e && p.rep then do
    let m ← byte
    if m == 0xfa then return .endbr64 else fail
  else if o == 0xb6 || o == 0xb7 || o == 0xbe || o == 0xbf then do
    let ssz : Size := if o % 2 == 0 then .b else .w
    let (r, src) ← modrm p ssz
    return .movx (if o < 0xbe then .zero else .sign) sz ssz (gpr r) src
  else if 0x40 ≤ o && o < 0x50 then do
    let (r, src) ← modrm p sz
    return .cmov (condition (o - 0x40)) sz (gpr r) src
  else if 0x80 ≤ o && o < 0x90 then do
    let d ← imm32
    return .jcc (condition (o - 0x80)) d
  else if 0x90 ≤ o && o < 0xa0 then do
    let (_, dst) ← modrm p .b
    return .setcc (condition (o - 0x90)) dst
  else fail

/-- One-byte opcodes and the escape to the two-byte map. -/
def primary (p : Prefix) : Reader Op := do
  let b ← byte
  let o := b.toNat
  -- F3 selects other instructions; only PAUSE and ENDBR64 are accepted with it.
  if p.rep && o != 0x90 && o != 0x0f then fail else
  -- Processors disagree on the displacement width of a branch after 66.
  if p.data && (o / 16 == 7 || o == 0xe9 || o == 0xeb) then fail else
  let sz := p.size
  let bytes : Size := if o % 2 == 0 then .b else sz
  if o == 0x0f then secondary p
  else if o < 0x40 && o % 8 < 6 then do
    let k := aluKind (o / 8)
    if o % 8 < 4 then do
      let (r, rm) ← modrm p bytes
      let reg := register p bytes r
      return if o % 8 < 2 then .bin k bytes rm reg else .bin k bytes reg rm
    else do
      let v ← immZ bytes
      return .bin k bytes (.reg .rax) (.imm v)
  else if 0x58 ≤ o && o < 0x60 then
    return .pop .q (.reg (gpr (o - 0x58 + 8 * p.bit 0)))
  else if o == 0x63 && p.wide then do
    let (r, src) ← modrm p .d
    return .movx .sign .q .d (gpr r) src
  else if 0x70 ≤ o && o < 0x80 then do
    let d ← imm8
    return .jcc (condition (o - 0x70)) d
  else if o == 0x80 || o == 0x81 || o == 0x83 then do
    let width : Size := if o == 0x80 then .b else sz
    let (f, dst) ← modrm p width
    let v ← if o == 0x83 then imm8 else immZ width
    return .bin (aluKind (f % 8)) width dst (.imm v)
  else if o == 0x84 || o == 0x85 then do
    let (r, rm) ← modrm p bytes
    return .bin .test bytes rm (register p bytes r)
  else if 0x88 ≤ o && o < 0x8c then do
    let (r, rm) ← modrm p bytes
    let reg := register p bytes r
    return if o < 0x8a then .mov bytes rm reg else .mov bytes reg rm
  else if o == 0x8d then do
    let (r, src) ← modrm p sz
    match src with
    | .mem ea => return .lea sz (gpr r) ea
    | _ => fail
  else if o == 0x90 && p.bit 0 == 0 then return .nop none
  else if o == 0x98 then
    return .cext (if p.wide then .cdqe else if p.data then .cbw else .cwde)
  else if o == 0xa8 || o == 0xa9 then do
    let v ← immZ bytes
    return .bin .test bytes (.reg .rax) (.imm v)
  else if 0xb0 ≤ o && o < 0xb8 then do
    let v ← imm8
    return .mov .b (register p .b (o - 0xb0 + 8 * p.bit 0)) (.imm v)
  else if 0xb8 ≤ o && o < 0xc0 then do
    let dst := Operand.reg (gpr (o - 0xb8 + 8 * p.bit 0))
    if p.wide then do
      let v ← le 8
      return .mov .q dst (.imm (BitVec.ofNat 64 v))
    else do
      let v ← immZ sz
      return .mov sz dst (.imm v)
  else if o == 0xc0 || o == 0xc1 then do
    let (f, dst) ← modrm p bytes
    let n ← le 1
    shiftOp bytes f dst (.imm8 (BitVec.ofNat 8 n))
  else if 0xd0 ≤ o && o < 0xd4 then do
    let (f, dst) ← modrm p bytes
    shiftOp bytes f dst (if o < 0xd2 then .imm8 1 else .cl)
  else if o == 0xc3 then return .ret
  else if o == 0xc6 || o == 0xc7 then do
    let (f, dst) ← modrm p bytes
    let v ← immZ bytes
    if f % 8 == 0 then return .mov bytes dst (.imm v) else fail
  else if o == 0xc9 then return .leave
  else if o == 0xe9 then do
    let d ← imm32
    return .jmp (.rel d)
  else if o == 0xeb then do
    let d ← imm8
    return .jmp (.rel d)
  else if o == 0xf6 || o == 0xf7 then do
    let (f, dst) ← modrm p bytes
    if f % 8 == 0 then do
      let v ← immZ bytes
      return .bin .test bytes dst (.imm v)
    else if f % 8 == 2 then return .un .not bytes dst
    else if f % 8 == 3 then return .un .neg bytes dst
    else fail
  else if o == 0xfe || o == 0xff then do
    let (f, dst) ← modrm p bytes
    if f % 8 == 0 then return .un .inc bytes dst
    else if f % 8 == 1 then return .un .dec bytes dst
    else fail
  else fail

def instruction : Reader Op := do
  let p ← prefixes 15 {}
  primary p

/-- The instruction at the head of `bs`. Its length is the number of bytes read
and never exceeds the architectural limit of fifteen. -/
def decode (bs : List UInt8) : Option Instr :=
  match instruction.run bs with
  | some (op, rest) =>
    if bs.length - rest.length ≤ 15 then some ⟨op, bs.length - rest.length⟩ else none
  | none => none

/-- Bytes after a decoded instruction do not affect it. -/
theorem decode_append {bs : List UInt8} {i : Instr} (h : decode bs = some i) (tail : List UInt8) :
    decode (bs ++ tail) = some i := by
  unfold decode at h ⊢
  cases read : instruction.run bs with
  | none => simp [read] at h
  | some r =>
    obtain ⟨op, rest⟩ := r
    have len : (bs ++ tail).length - (rest ++ tail).length = bs.length - rest.length := by
      simp only [List.length_append]
      omega
    simp only [read] at h
    simp only [instruction.ext _ _ _ tail read, len]
    exact h

end Solver.Machine.Arch.Decode
