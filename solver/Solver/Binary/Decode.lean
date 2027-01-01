import X86.Semantics

/-! Exact-slice long-mode decoder. A proposed instruction boundary is useful only
if the entire slice parses. No implicit zero padding or ignored suffixes. -/
namespace Solver.Binary
open X86

inductive Insn where
  | user (i : Instr)
  | trap
  deriving Repr, DecidableEq

def Insn.length : Insn → Nat
  | .user i => i.len
  | .trap => 2

namespace Decode

private def reg (n : Nat) : GPR := GPR.ofIndex ⟨n % 16, by omega⟩

private def operand (rex n : Nat) (sz : Size) : Operand :=
  if rex == 0 && sz == .b && n ≥ 4 then .reg (reg (n - 4)) true else .reg (reg n)

/-- Consume exactly n bytes for an immediate or displacement. -/
private def field (n : Nat) (xs : List Nat) (signed := true) : Option Val := do
  guard (xs.length == n)
  let v := xs.foldr (fun b acc => b + 256 * acc) 0
  let z := BitVec.ofNat (8 * n) v
  return if signed then z.signExtend 64 else z.setWidth 64

structure Args where
  digit : Nat
  r : Nat
  rm : Operand
  rest : List Nat

private def modRM (seg : Option Seg) (rex : Nat) (sz : Size) (xs : List Nat) : Option Args := do
  let m :: xs := xs | none
  let md := m / 64
  let digit := m / 8 % 8
  let r := digit + rex / 4 % 2 * 8
  let b := rex % 2 * 8
  let x := rex / 2 % 2 * 8
  let rm := m % 8
  if md == 3 then return ⟨digit, r, operand rex (rm + b) sz, xs⟩
  let (base, idx, scale, tail) ←
    if rm == 4 then do
      let sib :: tail := xs | none
      let i := sib / 8 % 8 + x
      let scale := match sib / 64 with
        | 0 => Scale.s1 | 1 => .s2 | 2 => .s4 | _ => .s8
      pure (sib % 8, if i == 4 then none else some (reg i), scale, tail)
    else pure (rm, none, Scale.s1, xs)
  let noBase := md == 0 && base == 5
  let n := if md == 1 then 1 else if md == 2 || noBase then 4 else 0
  let d ← field n (tail.take n)
  let ea : Ea := if noBase && rm != 4 then {ripRel := true, disp := d, seg := seg}
    else {base := if noBase then none else some (reg (base + b)), index := idx,
          scale := scale, disp := d, seg := seg}
  return ⟨digit, r, .mem ea, tail.drop n⟩

private def condition (n : Nat) : Cc :=
  match n % 16 with
  | 0 => .o | 1 => .no | 2 => .b | 3 => .ae | 4 => .e | 5 => .ne | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

private def binary (digit : Nat) : Option BinKind :=
  match digit with
  | 0 => some .add | 1 => some .or | 2 => some .adc | 3 => some .sbb
  | 4 => some .and | 5 => some .sub
  | 6 => some .xor | 7 => some .cmp | _ => none

private def scalar (seg : Option Seg) (rex opcode : Nat) (sz : Size) (xs : List Nat) : Option Op := do
  let b := rex % 2 * 8
  if 0xb0 ≤ opcode && opcode ≤ 0xbf then
    let width := if opcode < 0xb8 then Size.b else sz
    return .mov width (operand rex (opcode % 8 + b) width) (.imm (← field width.bytes xs false))
  if 0x50 ≤ opcode && opcode ≤ 0x5f then
    guard xs.isEmpty
    let width := if sz == .w then Size.w else .q
    let o := Operand.reg (reg (opcode % 8 + b))
    return if opcode < 0x58 then .push width o else .pop width o
  if opcode == 0x0f then
    let op :: ys := xs | none
    if 0xc8 ≤ op && op ≤ 0xcf then
      guard (ys.isEmpty && sz != .w)
      return .bswap sz (reg (op % 8 + b))
    let set := 0x90 ≤ op && op ≤ 0x9f
    let src := if set || op == 0xb6 || op == 0xbe then Size.b
               else if op == 0xb7 || op == 0xbf then .w else sz
    let a ← modRM seg rex src ys
    guard a.rest.isEmpty
    if set then return .setcc (condition op) a.rm
    if 0x40 ≤ op && op ≤ 0x4f then return .cmov (condition op) sz (reg a.r) a.rm
    match op with
    | 0xb6 | 0xb7 | 0xbe | 0xbf =>
      guard (src.bytes < sz.bytes)
      return .movx (if op < 0xbe then .zero else .sign) sz src (reg a.r) a.rm
    | 0xa3 => return .bit .bt sz a.rm (.reg (reg a.r))
    | 0xaf => return .imulr sz (reg a.r) a.rm none
    | 0x1f => guard (a.digit == 0); return .nop (some a.rm)
    | _ => none
  if opcode < 0x40 && (opcode % 8 == 4 || opcode % 8 == 5) then
    let z := if opcode % 8 == 4 then Size.b else sz
    return .bin (← binary (opcode / 8)) z (.reg .rax) (.imm (← field (min z.bytes 4) xs))
  let byteAlu := opcode < 0x40 && (opcode % 8 == 0 || opcode % 8 == 2)
  let width := if byteAlu || [0x80, 0x88, 0x8a, 0x84, 0xf6].contains opcode then Size.b else sz
  let a ← modRM seg rex width xs
  let r := operand rex a.r width
  let n := min width.bytes 4
  match opcode with
  | 0xc7 => guard (a.digit == 0); return .mov width a.rm (.imm (← field n a.rest))
  | 0x80 | 0x81 | 0x83 =>
    return .bin (← binary a.digit) width a.rm (.imm (← field (if opcode == 0x83 then 1 else n) a.rest))
  | 0xf6 | 0xf7 =>
    if a.digit == 0 then return .bin .test width a.rm (.imm (← field n a.rest))
    guard (a.rest.isEmpty && (a.digit == 2 || a.digit == 3))
    return .un (if a.digit == 2 then .not else .neg) width a.rm
  | 0xc1 | 0xd1 | 0xd3 =>
    if opcode == 0xc1 && a.digit < 2 then
      let [k] := a.rest | none
      return .rot (if a.digit == 0 then .rol else .ror) width a.rm (.imm8 (BitVec.ofNat 8 k))
    let kind ← match a.digit with
      | 4 => some ShiftKind.shl | 5 => some .shr | 7 => some .sar | _ => none
    if opcode == 0xc1 then
      let [k] := a.rest | none
      return .shift kind width a.rm (.imm8 (BitVec.ofNat 8 k))
    guard a.rest.isEmpty
    return .shift kind width a.rm (if opcode == 0xd1 then .imm8 1 else .cl)
  | _ =>
    guard a.rest.isEmpty
    match opcode with
    | 0x63 => guard (width == .q); return .movx .sign .q .d (reg a.r) a.rm
    | 0x88 | 0x89 => return .mov width a.rm r
    | 0x8a | 0x8b => return .mov width r a.rm
    | 0x8d =>
      let .mem ea := a.rm | none
      return .lea width (reg a.r) ea
    | 0x84 | 0x85 => return .bin .test width a.rm r
    | 0x8f =>
      guard (a.digit == 0)
      return .pop (if sz == .w then .w else .q) a.rm
    | 0xff =>
      match a.digit with
      | 0 => return .un .inc width a.rm
      | 1 => return .un .dec width a.rm
      | 2 => guard (sz != .w); return .call (.indirect a.rm)
      | 4 => guard (sz != .w); return .jmp (.indirect a.rm)
      | 6 => return .push (if sz == .w then .w else .q) a.rm
      | _ => none
    | _ =>
      guard (opcode < 0x40 && opcode % 8 < 4)
      let k ← binary (opcode / 8)
      return if opcode % 8 < 2 then .bin k width a.rm r else .bin k width r a.rm

private def parse (xs : List Nat) : Option Op := do
  match xs with
  | [0xf3, 0x0f, 0x1e, 0xfa] => return .endbr64
  | [0xa8, v] => return .bin .test .b (.reg .rax) (.imm (BitVec.ofNat 64 v))
  | [0xf4] => return .hlt
  | [0xc3] => return .ret
  | [0xfc] => return .flagop .cld
  | [0xfd] => return .flagop .std
  | [0x90] | [0x66, 0x90] => return .nop none
  | 0xe9 :: ys => return .jmp (.rel (← field 4 ys))
  | 0xeb :: ys => return .jmp (.rel (← field 1 ys))
  | 0xe8 :: ys => return .call (.rel (← field 4 ys))
  | _ => pure ()
  -- Alignment padding may repeat the operand-size prefix before a CS override.
  let padding := xs.dropWhile (· == 0x66)
  let body := if padding.head? == some 0x2e then padding.drop 1 else padding
  if let 0x0f :: 0x1f :: tail := body then
    let a ← modRM none 0 .d tail
    guard (a.digit == 0 && a.rest.isEmpty)
    return .nop (some a.rm)
  let o :: ys := xs | none
  if 0x70 ≤ o && o ≤ 0x7f then return .jcc (condition o) (← field 1 ys)
  if o == 0x0f then
    let k :: tail := ys | none
    if 0x80 ≤ k && k ≤ 0x8f then return .jcc (condition k) (← field 4 tail)
  -- The legacy operand-size and repeat prefixes can occur in either order.
  let wordFirst := o == 0x66 && ys.head? == some 0xf3
  let rep := o == 0xf3 || wordFirst
  let seg := if o == 0x64 then some Seg.fs else if o == 0x65 then some .gs else none
  let xs := if rep || seg.isSome then ys else xs
  let word := wordFirst || xs.head? == some 0x66
  let h :: tail := (if word then xs.drop 1 else xs) | none
  let rex := if 0x40 ≤ h && h ≤ 0x4f then h else 0
  let op :: args := (if rex == 0 then h :: tail else tail) | none
  let sz := if rex ≥ 0x48 then Size.q else if word then .w else .d
  if [0xa4, 0xa5, 0xaa, 0xab].contains op then
    guard (args.isEmpty && seg.isNone)
    let k := if op < 0xaa then StringOp.movs else .stos
    let width := if op % 2 == 0 then Size.b else sz
    return if rep then .repstrop .rep k width else .strop k width
  guard (!rep && !(word && rex ≥ 0x48))
  scalar seg rex op sz args

end Decode

def decode (bytes : List UInt8) : Option Insn := do
  guard (bytes.length ≤ 15)
  if bytes == [0x0f, 0x05] then return .trap
  return .user ⟨← Decode.parse (bytes.map UInt8.toNat), bytes.length⟩

end Solver.Binary
