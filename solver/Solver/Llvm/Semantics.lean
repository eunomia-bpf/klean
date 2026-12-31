import Solver.Llvm.Memory

/-!
# Executable LLVM SSA semantics over the block memory

Single-threaded, bounded-fuel evaluator for `Klean.Llvm.Fn`: integer
arithmetic with width masking, `icmp`, `select`, integer conversions,
`getelementptr` with composite layout, `load`/`store`, `alloca`, `call`
(resolved through a caller-supplied oracle), `br`/`cbr`/`switch`/`ret`.

A value is either a natural number masked to its declared width or a pointer
(`block`, `offset`) packed into one `Nat` (`ptrOf` / `blockOf` / `ofsOf`).
-/
namespace Klean.Llvm

abbrev Word := Nat

/-- Signed interpretation of a `w`-bit word. -/
def signedOf (w : Nat) (v : Word) : Int :=
  if v < 2 ^ (w - 1) then (v : Int) else (v : Int) - (2 ^ w : Int)

/-- Truncate an integer to a `w`-bit word. -/
def mask (w : Nat) (v : Int) : Word :=
  (v % (2 ^ w : Int)).toNat

def maskU (w : Nat) (v : Word) : Word := v % 2 ^ w

/-- Pack a pointer (block, byte offset) into a word. -/
def ptrOf (b ofs : Nat) : Word := b * 2 ^ 64 + ofs
def blockOf (w : Word) : Nat := w / 2 ^ 64
def ofsOf (w : Word) : Nat := w % 2 ^ 64

/-- Bit width of a type tag; pointers are 64-bit. -/
def Ty.bits : Ty → Nat
  | .i w => w
  | .ptr => 64
  | .void => 0
  | _ => 64

/-- Runtime state. -/
structure Rt where
  mem : Mem
  regs : List (String × Word) := []
  args : List Word := []
  /-- external/call oracle: (callee name, argument words) -> result word -/
  callRet : String → List Word → Option Word := fun _ _ => none
  /-- asm oracle: asm text -> input/output words -/
  asmRet : String → List Word → Option Word := fun _ _ => none
  /-- label of the block we arrived from (for `phi`) -/
  pred : String := ""

def Rt.get (r : Rt) (name : String) : Option Word :=
  (r.regs.find? (fun x => x.1 == name)).map Prod.snd

def Rt.set (r : Rt) (name : String) (v : Word) : Rt :=
  { r with regs := (name, v) :: r.regs.filter (fun x => x.1 != name) }

/-- Evaluate an operand at width `bits`. -/
def evalVal (r : Rt) (bits : Nat) : Val → Option Word
  | .reg n => r.get n
  | .arg i => r.args[i]?
  | .glob _ => some (ptrOf 0 0)
  | .int _ v => some (mask bits v)
  | .null => some 0
  | .undef => some 0
  | .poison => some 0
  | .unit => some 0

/-- Resolve an integer index value: a constant keeps its signed value; a
register is read from the state at the index type's width. -/
def idxVal (r : Rt) (s : GepStep) : Option Int :=
  match s.value with
  | .int _ k => some k
  | .reg n => match r.get n with
      | some v => some (signedOf s.ty.bits v)
      | none => none
  | .null => some 0
  | _ => none

/-- GEP over a composite type: first index scales by `typeSize elem`, later
indices descend into aggregate fields / array elements using the layout.
Null-base with a non-zero offset and out-of-block offsets are UB. -/
def gepOf (m : Mem) (elem : Ty) (base : Word) (r : Rt) (steps : List GepStep) : Option Word :=
  let startOfs := ofsOf base
  let rec loop (i : Nat) (curObj : Ty) (acc : Word) (ss : List GepStep) : Option Word :=
    match ss with
    | [] =>
        let b := blockOf acc
        let o := ofsOf acc
        if b == 0 then if o == startOfs then some acc else none
        else match m.block? b with
          | some blk => if o < blk.bytes.length then some acc else none
          | none => some acc
    | s :: rest =>
        match idxVal r s with
        | none => none
        | some vi =>
            let (stepSize, nextObj) : Nat × Ty :=
              if i == 0 then (typeSize elem, elem)
              else match curObj with
                | .agg fields =>
                    (fieldOffset curObj vi.toNat, (fields[vi.toNat]?).getD elem)
                | .arr _ e => (typeSize e, e)
                | _ => (typeSize curObj, curObj)
            let delta : Int := vi * (stepSize : Int)
            let acc' : Word := ptrOf (blockOf acc) (mask 64 ((ofsOf acc : Int) + delta))
            loop (i + 1) nextObj acc' rest
  loop 0 elem base steps

/-- Simple LLVM intrinsics used by clang lowering of C helpers. -/
def intrinsic (name : String) (args : List Word) : Option Word :=
  match name, args with
  | "llvm.umin.i8", [a, b] => some (maskU 8 (min a b))
  | "llvm.umin.i16", [a, b] => some (maskU 16 (min a b))
  | "llvm.umin.i32", [a, b] => some (maskU 32 (min a b))
  | "llvm.umin.i64", [a, b] => some (maskU 64 (min a b))
  | "llvm.umax.i32", [a, b] => some (maskU 32 (max a b))
  | "llvm.umax.i64", [a, b] => some (maskU 64 (max a b))
  | "llvm.smin.i32", [a, b] => some (mask 32 (min (signedOf 32 a) (signedOf 32 b)))
  | "llvm.smin.i64", [a, b] => some (mask 64 (min (signedOf 64 a) (signedOf 64 b)))
  | "llvm.smax.i32", [a, b] => some (mask 32 (max (signedOf 32 a) (signedOf 32 b)))
  | "llvm.smax.i64", [a, b] => some (mask 64 (max (signedOf 64 a) (signedOf 64 b)))
  | "llvm.ctlz.i32", [a, _] => some (maskU 32 (32 - Nat.log2 (a ||| 1) - 1))
  | "llvm.cttz.i32", [a, _] => some (maskU 32 (if a == 0 then 32 else 0))
  | "llvm.bswap.i32", [a] => some (maskU 32 ((a % 256) * 2^24 + (a / 256 % 256) * 2^16 + (a / 65536 % 256) * 256 + a / 16777216))
  | "llvm.bswap.i64", [a] =>
      some (maskU 64 (((a % 256) * 2^56) + ((a / 256 % 256) * 2^48) + ((a / 65536 % 256) * 2^40) +
        ((a / 16777216 % 256) * 2^32) + ((a / 2^32 % 256) * 2^24) + ((a / 2^40 % 256) * 2^16) +
        ((a / 2^48 % 256) * 256) + (a / 2^56 % 256)))
  | "llvm.fshl.i32", [a, b, c] =>
      let r := c % 32
      if r == 0 then some (maskU 32 a)
      else some (maskU 32 (a * 2^r + b / 2^(32 - r)))
  | "llvm.bitreverse.i32", [a] => some (maskU 32 a)
  | "llvm.ctpop.i32", [a] => some (maskU 32 (a % 2 + (a / 2) % 2 + (a / 4) % 2 + (a / 8) % 2))
  | _, _ => none

/-- Evaluate a width-`m` binary operation with full UB semantics:
`nsw`/`nuw` signed/unsigned overflow, shift amount `≥ m`, `exact`
non-exact shifts, division/remainder by zero and `INT_MIN / -1` all
yield `none` (UB). -/
def evalBinop (op : BinOp) (fl : Flags) (m : Nat) (x y : Word) : Option Word :=
  let x := maskU m x
  let y := maskU m y
  let sx := signedOf m x
  let sy := signedOf m y
  let smin : Int := -(2 ^ (m - 1) : Int)
  let smax : Int := 2 ^ (m - 1) - 1
  match op with
  | .add =>
      if fl.nuw && ¬(x + y < 2 ^ m) then none
      else if fl.nsw && ¬(smin ≤ sx + sy ∧ sx + sy ≤ smax) then none
      else some (maskU m (x + y))
  | .sub =>
      if fl.nuw && ¬(y ≤ x) then none
      else if fl.nsw && ¬(smin ≤ sx - sy ∧ sx - sy ≤ smax) then none
      else some (maskU m (x + 2 ^ m - y))
  | .mul =>
      if fl.nuw && ¬(x * y < 2 ^ m) then none
      else if fl.nsw && ¬(smin ≤ sx * sy ∧ sx * sy ≤ smax) then none
      else some (maskU m (x * y))
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shl =>
      if y ≥ m then none
      else if fl.exact && ¬(x % 2 ^ (m - y) = 0) then none
      else some (maskU m (x * 2 ^ y))
  | .lshr =>
      if y ≥ m then none
      else if fl.exact && ¬(x % 2 ^ y = 0) then none
      else some (x / 2 ^ y)
  | .ashr =>
      if y ≥ m then none
      else if fl.exact && ¬(x % 2 ^ y = 0) then none
      else some (mask m (Int.fdiv sx (2 ^ y : Int)))
  | .udiv =>
      if y == 0 then none else some (x / y)
  | .urem =>
      if y == 0 then none else some (x % y)
  | .sdiv =>
      if sy = 0 then none
      else if sx = smin ∧ sy = -1 then none
      else some (mask m (Int.tdiv sx sy))
  | .srem =>
      if sy = 0 then none
      else if sx = smin ∧ sy = -1 then none
      else some (mask m (sx - Int.tdiv sx sy * sy))

/-- Apply one non-terminator instruction, binding its result register. -/
def applyInstr (r : Rt) (name : Option String) (i : Instr) : Option Rt :=
  let bind (v : Word) : Option Rt := match name with
    | some n => some (r.set n v)
    | none => some r
  match i with
  | .binop op fl w a b =>
      let m := if w == 0 then 32 else w
      match evalVal r m a, evalVal r m b with
      | some x, some y =>
          match evalBinop op fl m x y with
          | some out => bind out
          | none => none
      | _, _ => none
  | .icmp pred w a b =>
      let m := if w == 0 then 32 else w
      match evalVal r m a, evalVal r m b with
      | some x, some y =>
        let x := maskU m x
        let y := maskU m y
        let b : Bool := match pred with
          | .eq => x == y
          | .ne => x != y
          | .ult => x < y
          | .ule => x ≤ y
          | .ugt => x > y
          | .uge => x ≥ y
          | .slt => signedOf m x < signedOf m y
          | .sle => signedOf m x ≤ signedOf m y
          | .sgt => signedOf m x > signedOf m y
          | .sge => signedOf m x ≥ signedOf m y
        bind (if b then 1 else 0)
      | _, _ => none
  | .select c _ t f =>
      match evalVal r 64 c with
      | some cv =>
          match evalVal r 64 (if cv != 0 then t else f) with
          | some v => bind (maskU 64 v)
          | none => none
      | none => none
  | .zext fw tw v =>
      match evalVal r (if fw == 0 then 64 else fw) v with
      | some x => bind (maskU tw x)
      | none => none
  | .sext fw tw v =>
      match evalVal r (if fw == 0 then 64 else fw) v with
      | some x => bind (mask tw (signedOf fw x))
      | none => none
  | .trunc _ to v =>
      match evalVal r 64 v with
      | some x => bind (maskU to x)
      | none => none
  | .gep elem base steps =>
      match evalVal r 64 base with
      | some b =>
          match gepOf r.mem elem b r steps with
          | some off => bind off
          | none => none
      | none => none
  | .load elem ptr _ =>
      match evalVal r 64 ptr with
      | some p =>
          let w := typeSize elem
          match r.mem.loadLE (blockOf p) (ofsOf p) w with
          | some v => bind (maskU 64 v)
          | none => none
      | none => none
  | .store elem ptr value _ =>
      let w := typeSize elem
      match evalVal r 64 ptr, evalVal r 64 value with
      | some p, some v =>
          match r.mem.storeLE (blockOf p) (ofsOf p) w v with
          | some mem => some { r with mem := mem }
          | none => none
      | _, _ => none
  | .alloca elem count =>
      let es := typeSize elem
      let n : Nat := match count with
        | some c => es * (evalVal r 64 c).getD 0
        | none => es
      let n' := if n == 0 then 8 else n
      let (mem, b) := r.mem.alloc n'
      match name with
      | some nm => some { r with mem := mem, regs := (nm, ptrOf b 0) :: r.regs }
      | none => some { r with mem := mem }
  | .call c =>
      let argWs := c.args.map (fun a => (evalVal r 64 a).getD 0)
      let out := match c.callee with
        | .fn n => match intrinsic n argWs with
            | some v => some v
            | none => r.callRet n argWs
        | .asm t _ => r.asmRet t argWs
        | .indirect _ => none
      match out, c.ret with
      | some v, some _ => match name with | some n => some (r.set n v) | none => some r
      | some _, none => some r
      | none, none => some r
      | none, some _ => match name with | some n => some (r.set n 0) | none => some r
  | .freeze v =>
      match evalVal r 64 v with
      | some x => bind x
      | none => none
  | .phi _ inc =>
      let v := match inc.find? (fun x => x.2 == r.pred) with
        | some x => (evalVal r 64 x.1).getD 0
        | none => (inc.head?.map (fun x => (evalVal r 64 x.1).getD 0)).getD 0
      bind v
  | .extractvalue v _ =>
      match evalVal r 64 v with
      | some x => bind x
      | none => none
  | .insertvalue v _ _ => 
      match evalVal r 64 v with
      | some x => bind x
      | none => none
  | .extram _ _ a _ =>
      match evalVal r 64 a with
      | some x => bind x
      | none => none

/-- Execute one basic block (its instructions then its terminator). -/
def runBlock (r : Rt) (blk : Block) : Option (Rt × Term) :=
  let r' := blk.body.foldl (fun acc s =>
    match acc with
    | none => none
    | some st => applyInstr st s.result s.body) (some r)
  match r' with
  | none => none
  | some st => some (st, blk.term)

/-- Hook fired on a `call` instruction: returns an outcome or `none`. -/
abbrev CallHook := String → List Word → Option (Option Word × Bool)

/-- Step one per basic block; `br` follows to the declared target. -/
def runFn (f : Fn) (fuel : Nat) (r : Rt) (label : String := "entry") :
    Option Word :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match f.blocks.find? (fun b => b.label == label) with
      | none => none
      | some blk =>
          match runBlock r blk with
          | none => none
          | some (r', term) =>
              match term with
              | .ret v => v.map (fun x => (evalVal r' 64 x).getD 0)
              | .br t => runFn f fuel' { r' with pred := blk.label } t
              | .cbr c t e =>
                  let cv := (evalVal r' 64 c).getD 0
                  runFn f fuel' { r' with pred := blk.label } (if cv != 0 then t else e)
              | .switch v default cases =>
                  let vv := (evalVal r' 64 v).getD 0
                  let tgt := match cases.find? (fun c => maskU 64 c.value.toNat == vv) with
                    | some c => c.target
                    | none => default
                  runFn f fuel' { r' with pred := blk.label } tgt
              | .unreachable => none
              | .callbr _ t _ =>
                  -- primary return path of a kernel altinstr callbr is the
                  -- fall-through label; the exceptional path is alternate
                  runFn f fuel' { r' with pred := blk.label } t

/-- Evaluate a function from its entry with argument words bound to the
declared parameter registers, and a fresh memory. -/
def runEntry (f : Fn) (fuel : Nat) (args : List Word) (r : Rt := { mem := Mem.empty }) :
    Option Word :=
  let r0 := { r with regs := (f.params.zip args).map (fun ((n, _), v) => (n, v)) }
  runFn f fuel r0 "entry"

end Klean.Llvm
