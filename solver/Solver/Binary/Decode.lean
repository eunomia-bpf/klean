import Solver.Binary.Floating

/-! Exact-slice long-mode decoder. A proposed instruction boundary is useful only
if the entire slice parses. No implicit zero padding or ignored suffixes. -/
namespace Solver.Binary
open X86

/-- The scalar and SIMD interface has exact ISA effects. The graph also
admits a control projection of x87. Indexing keeps that projection out of
clients that require the full data semantics. -/
inductive Decoded : Bool → Type where
  | user {fp} (i : Instr) : Decoded fp
  | trap {fp} : Decoded fp
  | floating (op : Floating.Instruction) (len : Nat) : Decoded true
  deriving Repr, DecidableEq

abbrev Insn := Decoded false
abbrev GraphInsn := Decoded true

def Decoded.length : GraphInsn → Nat
  | .user i => i.len
  | .trap => 2
  | .floating _ len => len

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

-- The legacy SIMD map reuses exactly the scalar addressing rules. A register
-- in r/m selects the XMM file unless the opcode explicitly names a GPR.
private def xmm (n : Nat) : Option XmmReg := XmmReg.all[n]?

private def vector (xs : List Nat) : Option Op := do
  let h :: tail := xs | none
  let p := if [0x66, 0xf2, 0xf3].contains h then h else 0
  let h :: tail := (if p == 0 then xs else tail) | none
  let rex := if h / 16 == 4 then h else 0
  let 0x0f :: op :: rest := (if rex == 0 then h :: tail else tail) | none
  let a ← modRM none rex .d rest
  guard a.rest.isEmpty
  let r ← xmm a.r
  let source (rr : XmmReg → Op) (mem : Ea → Op) : Option Op := do
    match a.rm with
    | .reg b false => return rr (← xmm b.index.val)
    | .mem ea => return mem ea
    | _ => none
  let wide := rex ≥ 0x48
  let scalar := p == 0xf2 || p == 0xf3
  let dbl := p == 0xf2 || p == 0x66
  let sz := if dbl then Size.q else Size.d
  if p == 0x66 && (op == 0x6e || op == 0x7e) then
    let z := if wide then Size.q else Size.d
    let load := op == 0x6e
    match a.rm with
    | .reg b false => return .vmovg load z r b
    | .mem ea => return if load then .vmovgld z r ea else .vmovgst z ea r
    | _ => none
  if p == 0xf3 && op == 0x7e then return ← source (.vmovq r) (.vmovgld .q r)
  if p == 0x66 && op == 0xd6 then
    return ← source (fun b => .vmovq b r) (fun ea => .vmovgst .q ea r)
  if op == 0x6f || op == 0x7f || op == 0x28 || op == 0x29 || op == 0x10 || op == 0x11 then
    let load := op == 0x6f || op == 0x28 || op == 0x10
    if scalar && (op == 0x10 || op == 0x11) then
      return ← source (fun b => if load then .vmovs sz r b else .vmovs sz b r)
        (fun ea => if load then .vmovsld sz r ea else .vmovsst sz ea r)
    let k ← match op with
      | 0x6f | 0x7f => if p == 0x66 then some VMovKind.dqa else if p == 0xf3 then some .dqu else none
      | _ => if scalar then none else if op == 0x28 || op == 0x29 then
               some (if dbl then .apd else .aps) else some (if dbl then .upd else .ups)
    return ← source (fun b => if load then .vmov k r b else .vmov k b r)
      (fun ea => if load then .vload k r ea else .vstore k ea r)
  if let some k := (match op with
      | 0x58 => some VArithOp.add | 0x59 => some .mul
      | 0x5c => some .sub | 0x5e => some .div | _ => none) then
    if scalar then return ← source (.varith k sz r) (.varithm k sz r)
    return ← source (.vparith k dbl r) (.vparithm k dbl r)
  if scalar then
    match op with
    | 0x51 => source (.vsqrt sz r) (.vsqrtm sz r)
    | 0x5a => if dbl then source (.vcvtsd2ss r) (.vcvtsd2ssm r)
              else source (.vcvtss2sd r) (.vcvtss2sdm r)
    | 0x5d | 0x5f => source (.vminmax (op == 0x5f) sz r) (.vminmaxm (op == 0x5f) sz r)
    | 0x2a =>
      match a.rm with
      | .reg b false => return .vcvtsi2 dbl wide r b
      | .mem ea => return .vcvtsi2m dbl wide r ea
      | _ => none
    | 0x2c => source (.vcvtt2si dbl wide (reg a.r)) (.vcvtt2sim dbl wide (reg a.r))
    | 0x2d => source (.vcvt2si dbl wide (reg a.r)) (.vcvt2sim dbl wide (reg a.r))
    | _ => none
  else
    if op == 0x2e || op == 0x2f then
      return ← source (.vcomis (op == 0x2f) sz r) (.vcomism (op == 0x2f) sz r)
    let k ← match op with
      | 0x54 => some (if dbl then VBinKind.andpd else .andps)
      | 0x55 => some (if dbl then .andnpd else .andnps)
      | 0x56 => some (if dbl then .orpd else .orps)
      | 0x57 => some (if dbl then .xorpd else .xorps)
      | 0xdb => if dbl then some .and else none
      | 0xdf => if dbl then some .andn else none
      | 0xeb => if dbl then some .or else none
      | 0xef => if dbl then some .xor else none
      | _ => none
    source (.vbin k r) (.vbinm k r)

private def condition (n : Nat) : Cc :=
  match n % 16 with
  | 0 => .o | 1 => .no | 2 => .b | 3 => .ae | 4 => .e | 5 => .ne | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

private def binary (digit : Nat) : Option BinKind :=
  match digit with
  | 0 => some .add | 1 => some .or | 2 => some .adc | 3 => some .sbb
  | 4 => some .and | 5 => some .sub
  | 6 => some .xor | 7 => some .cmp | _ => none

private def floating (xs : List Nat) : Option Floating.Instruction := do
  if xs == [0x9b] then return .wait
  let h :: tail := xs | none
  let seg := if h == 0x64 then some Seg.fs else if h == 0x65 then some .gs else none
  let h :: tail := (if seg.isSome then tail else xs) | none
  let rex := if h / 16 == 4 then h else 0
  let op :: m :: rest := (if rex == 0 then h :: tail else tail) | none
  if m ≥ 0xc0 then
    guard rest.isEmpty
    return ← Floating.register? op m
  let a ← modRM seg rex .d (m :: rest)
  let .mem ea := a.rm | none
  guard a.rest.isEmpty
  Floating.memory? op a.digit ea

private def scalar (seg : Option Seg) (rex opcode : Nat) (sz : Size) (xs : List Nat) : Option Op := do
  let b := rex % 2 * 8
  if opcode == 0x98 || opcode == 0x99 then
    guard xs.isEmpty
    if opcode == 0x98 then return .cext (if sz == .q then .cdqe else if sz == .w then .cbw else .cwde)
    return .cext (if sz == .q then .cqo else if sz == .w then .cwd else .cdq)
  if opcode == 0xa8 || opcode == 0xa9 then
    let z := if opcode == 0xa8 then Size.b else sz
    return .bin .test z (.reg .rax) (.imm (← field (min z.bytes 4) xs))
  if opcode == 0x68 || opcode == 0x6a then
    let z := if sz == .w then Size.w else Size.q
    return .push z (.imm (← field (if opcode == 0x6a then 1 else min z.bytes 4) xs))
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
    if [0xa4, 0xa5, 0xac, 0xad].contains op then
      let a ← modRM seg rex sz ys
      let amt ← if op % 2 == 0 then do
          let [v] := a.rest | none
          pure (ShiftAmt.imm8 (BitVec.ofNat 8 v))
        else do
          guard a.rest.isEmpty
          pure ShiftAmt.cl
      return .dshift (if op < 0xac then .shld else .shrd) sz a.rm (reg a.r) amt
    if op == 0xba then
      let a ← modRM seg rex sz ys
      let [v] := a.rest | none
      let kind ← match a.digit with
        | 4 => some BitKind.bt | 5 => some .bts | 6 => some .btr | 7 => some .btc | _ => none
      return .bit kind sz a.rm (.imm (BitVec.ofNat 64 v))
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
    | 0xae =>
      let .mem ea := a.rm | none
      guard (sz != .w && (a.digit == 2 || a.digit == 3))
      return .mxcsr (a.digit == 3) ea
    | 0xa3 => return .bit .bt sz a.rm (.reg (reg a.r))
    | 0xab => return .bit .bts sz a.rm (.reg (reg a.r))
    | 0xb3 => return .bit .btr sz a.rm (.reg (reg a.r))
    | 0xbb => return .bit .btc sz a.rm (.reg (reg a.r))
    | 0xbc | 0xbd => return .bitcnt (if op == 0xbc then .bsf else .bsr) sz (reg a.r) a.rm
    | 0xb1 => return .cmpxchg sz a.rm (reg a.r)
    | 0xc1 =>
      -- The ISA writes the source register before computing the store address.
      if let .mem ea := a.rm then
        guard (ea.base != some (reg a.r) && ea.index != some (reg a.r))
      return .xadd sz a.rm (reg a.r)
    | 0xaf => return .imulr sz (reg a.r) a.rm none
    | 0x1f => guard (a.digit == 0); return .nop (some a.rm)
    | _ => none
  let arith := opcode < 0x40
  let byte := (arith && opcode % 2 == 0) ||
    [0x80, 0x88, 0x8a, 0x84, 0x86, 0xc0, 0xc6, 0xd0, 0xd2, 0xf6, 0xfe].contains opcode
  let width := if byte then Size.b else sz
  if arith && (opcode % 8 == 4 || opcode % 8 == 5) then
    return .bin (← binary (opcode / 8)) width (.reg .rax) (.imm (← field (min width.bytes 4) xs))
  let a ← modRM seg rex width xs
  let r := operand rex a.r width
  let n := min width.bytes 4
  match opcode with
  | 0x69 | 0x6b =>
    let v ← field (if opcode == 0x6b then 1 else n) a.rest
    return .imulr width (reg a.r) a.rm (some v)
  | 0xc6 | 0xc7 => guard (a.digit == 0); return .mov width a.rm (.imm (← field n a.rest))
  | 0x80 | 0x81 | 0x83 =>
    return .bin (← binary a.digit) width a.rm (.imm (← field (if opcode == 0x83 then 1 else n) a.rest))
  | 0xf6 | 0xf7 =>
    if a.digit == 0 then return .bin .test width a.rm (.imm (← field n a.rest))
    guard a.rest.isEmpty
    match a.digit with
    | 2 => return .un .not width a.rm
    | 3 => return .un .neg width a.rm
    | 4 => return .muldiv .mul width a.rm
    | 5 => return .muldiv .imul width a.rm
    | 6 => return .muldiv .div width a.rm
    | 7 => return .muldiv .idiv width a.rm
    | _ => none
  | 0xc0 | 0xc1 | 0xd0 | 0xd1 | 0xd2 | 0xd3 =>
    let amt ← if opcode < 0xd0 then do
        let [k] := a.rest | none
        pure (ShiftAmt.imm8 (BitVec.ofNat 8 k))
      else do
        guard a.rest.isEmpty
        pure (if opcode < 0xd2 then ShiftAmt.imm8 1 else .cl)
    match a.digit with
    | 0 => return .rot .rol width a.rm amt
    | 1 => return .rot .ror width a.rm amt
    | 2 => return .rot .rcl width a.rm amt
    | 3 => return .rot .rcr width a.rm amt
    | 4 => return .shift .shl width a.rm amt
    | 5 => return .shift .shr width a.rm amt
    | 7 => return .shift .sar width a.rm amt
    | _ => none
  | _ =>
    guard a.rest.isEmpty
    match opcode with
    | 0x63 =>
      guard (sz == .q)
      return .movx .sign .q .d (reg a.r) a.rm
    | 0x88 | 0x89 => return .mov width a.rm r
    | 0x8a | 0x8b => return .mov width r a.rm
    | 0x8d =>
      let .mem ea := a.rm | none
      return .lea width (reg a.r) ea
    | 0x84 | 0x85 => return .bin .test width a.rm r
    | 0x86 | 0x87 => return .xchg width a.rm r
    | 0xfe =>
      guard (a.digit < 2)
      return .un (if a.digit == 0 then .inc else .dec) width a.rm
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
      guard (arith && opcode % 8 < 4)
      let k ← binary (opcode / 8)
      return if opcode % 8 < 2 then .bin k width a.rm r else .bin k width r a.rm

/-- Only a memory destination can carry LOCK. Keep it on the operand and
check the ISA's legality predicate before accepting the slice. -/
private def locked (op : Op) : Option Op := do
  guard op.lockable
  match op with
  | .bin k z (.mem e) src => return .bin k z (.mem {e with lock := true}) src
  | .un k z (.mem e) => return .un k z (.mem {e with lock := true})
  | .bit k z (.mem e) src => return .bit k z (.mem {e with lock := true}) src
  | .cmpxchg z (.mem e) src => return .cmpxchg z (.mem {e with lock := true}) src
  | .xadd z (.mem e) src => return .xadd z (.mem {e with lock := true}) src
  | .xchg z (.mem e) src => return .xchg z (.mem {e with lock := true}) src
  | _ => none

private def parse (xs : List Nat) : Option Op := do
  match xs with
  | [0xf3, 0x0f, 0x1e, 0xfa] => return .endbr64
  | [0xf3, 0x90] => return .hintop .pause
  | [0x0f, 0x0b] => return .ud2
  | [0xc9] => return .leave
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
  let lock := o == 0xf0
  let xs := if lock then ys else xs
  let o :: ys := xs | none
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
    guard (args.isEmpty && seg.isNone && !lock)
    let k := if op < 0xaa then StringOp.movs else .stos
    let width := if op % 2 == 0 then Size.b else sz
    return if rep then .repstrop .rep k width else .strop k width
  guard (!rep && !(word && rex ≥ 0x48))
  let u ← scalar seg rex op sz args
  if lock then locked u else return u

end Decode

def decode (bytes : List UInt8) : Option Insn := do
  guard (bytes.length ≤ 15)
  if bytes == [0x0f, 0x05] then return .trap
  let xs := bytes.map UInt8.toNat
  return .user ⟨← Decode.parse xs <|> Decode.vector xs, bytes.length⟩

def decodeGraph (bytes : List UInt8) : Option GraphInsn := do
  match decode bytes with
  | some (.user u) => return .user u
  | some .trap => return .trap
  | none =>
    guard (bytes.length ≤ 15)
    return .floating (← Decode.floating (bytes.map UInt8.toNat)) bytes.length

end Solver.Binary
