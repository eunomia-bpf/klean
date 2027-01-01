import Solver.Llvm.Memory

/-!
# Executable LLVM SSA semantics over the block memory

Single-threaded, bounded-fuel evaluator for `Klean.Llvm.Fn`: integer
arithmetic with width masking, `icmp`, `select`, integer conversions,
`getelementptr` with composite layout, `load`/`store`, `alloca`, `call`
(resolved through a caller-supplied oracle), `br`/`cbr`/`switch`/`ret`.

A non-poison scalar is either a natural number masked to its declared width or a pointer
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

/-- Poison is a deferred error. Failure of the enclosing Option is immediate. -/
inductive Scalar where
  | word (v : Word)
  | poison
  deriving Repr, BEq, DecidableEq, Inhabited

def Scalar.concrete : Scalar → Option Word
  | .word x => some x
  | .poison => none

def Scalar.map (f : Word → Word) : Scalar → Scalar
  | .word x => .word (f x)
  | .poison => .poison

def Scalar.freeze (bits choice : Nat) (x : Scalar) : Scalar :=
  .word (x.concrete.getD (maskU bits choice))

theorem freeze_defined (w k : Nat) (x : Scalar) :
    ((x.freeze w k).concrete).isSome := by cases x <;> rfl

/-- Runtime state. -/
structure Rt where
  mem : Mem
  regs : List (String × Scalar) := []
  args : List Word := []
  /-- external/call oracle: (callee name, argument words) -> result word -/
  callRet : String → List Word → Option Word := fun _ _ => none
  /-- asm oracle: asm text -> input/output words -/
  asmRet : String → List Word → Option Word := fun _ _ => none
  /-- label of the block we arrived from (for `phi`) -/
  pred : String := ""
  /-- Shared by the leading phi instructions on this dynamic block visit.
  The first phi saves the incoming register list before writing its result. -/
  phiRegs : Option (List (String × Scalar)) := none
  /-- A replay supplies one arbitrary choice per dynamic freeze. -/
  choices : Nat → Word := fun _ => 0
  cursor : Nat := 0
  /-- Block identities reserved for private storage by the embedding. It
  must establish that these allocations never escape to shared memory,
  another CPU, a device or an external call. No implicit stack exemption. -/
  privateBlocks : List Nat := []

def Rt.arrive (r : Rt) (fromLabel : String) : Rt :=
  { r with pred := fromLabel, phiRegs := none }

def Rt.phiSource (r : Rt) : Rt :=
  { r with regs := r.phiRegs.getD r.regs, phiRegs := none }

def Rt.get (r : Rt) (name : String) : Option Scalar :=
  (r.regs.find? (fun x => x.1 == name)).map Prod.snd

def Rt.set (r : Rt) (name : String) (v : Scalar) : Rt :=
  { r with regs := (name, v) :: r.regs.filter (fun x => x.1 != name) }

def Rt.bindResult (r : Rt) (name : Option String) (v : Scalar) : Rt :=
  match name with
  | some n => r.set n v
  | none => r

/-- Outside freeze the compact replay takes zero as one witness for undef. -/
def evalScalar (r : Rt) (bits : Nat) : Val → Option Scalar
  | .reg n => r.get n
  | .arg i => r.args[i]?.map Scalar.word
  | .int _ v => some (.word (mask bits v))
  | .poison => some .poison
  | .glob _ | .null | .undef | .unit => some (.word 0)

/-- Only for uses that require a concrete word, including control and addresses. -/
def evalVal (r : Rt) (bits : Nat) (v : Val) : Option Word :=
  (evalScalar r bits v).bind Scalar.concrete

/-- Resolve an integer index value: a constant keeps its signed value; a
register is read from the state at the index type's width. -/
def idxVal (r : Rt) (s : GepStep) : Option Int :=
  match s.value with
  | .int _ k => some k
  | .reg _ | .arg _ => match evalVal r s.ty.bits s.value with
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
            -- A field offset is already a displacement, not an element stride.
            let step : Option (Int × Ty) := do
              if i == 0 then return (vi * typeSize elem, elem)
              match curObj with
              | .agg fields =>
                guard (vi ≥ 0)
                return (fieldOffset curObj vi.toNat, ← fields[vi.toNat]?)
              | .arr _ e => return (vi * typeSize e, e)
              | _ => failure
            match step with
            | none => none
            | some (delta, nextObj) =>
              let acc' : Word := ptrOf (blockOf acc) (mask 64 ((ofsOf acc : Int) + delta))
              loop (i + 1) nextObj acc' rest
  loop 0 elem base steps

/-- Scalar bit counts use the overloaded operand width. Vector and
unrecognized calls remain outside this fragment. -/
inductive BitCount where
  | leading | trailing | population

private def scalarName (name : String) : Option (String × Nat) := do
  -- Character lists keep literal call sites reducible in kernel replay.
  let ["llvm", op, ty] := (name.toList.splitOn '.').map String.ofList | none
  let w := (ty.toList.drop 1).foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  guard (w > 0 && ty == "i" ++ toString w)
  return (op, w)

def BitCount.parse (name : String) : Option (BitCount × Nat) := do
  let (op, w) ← scalarName name
  let kind ← match op with
    | "ctlz" => some BitCount.leading
    | "cttz" => some BitCount.trailing
    | "ctpop" => some BitCount.population
    | _ => none
  return (kind, w)

def BitCount.eval (op : BitCount) (w : Nat) (args : List Scalar) : Option Scalar :=
  match op, args with
  | .population, [x] =>
    some (x.map fun v => (List.range w).countP v.testBit)
  | .leading, [x, .word flag] | .trailing, [x, .word flag] => do
    guard (flag ≤ 1)
    let .word v := x | return .poison
    let v := maskU w v
    if v == 0 then return if flag == 1 then .poison else .word w
    return .word (if let .leading := op then w - 1 - v.log2
      else ((List.range w).find? v.testBit).getD w)
  | _, _ => none

theorem BitCount.propagate (w : Nat) (flag : Bool) :
    leading.eval w [.poison, .word flag.toNat] = some .poison ∧
    trailing.eval w [.poison, .word flag.toNat] = some .poison ∧
    population.eval w [.poison] = some .poison := by
  cases flag <;> exact ⟨rfl, rfl, rfl⟩

theorem BitCount.zero_poison (w : Nat) :
    leading.eval w [.word 0, .word 1] = some .poison ∧
    trailing.eval w [.word 0, .word 1] = some .poison := by
  simp [eval, maskU, guard]

/-- Reverse the low n groups of k bits, preserving order within each group.
This covers both bit reversal and byte order conversion. -/
def reverseGroups (k : Nat) (x : Word) : Nat → Word
  | 0 => 0
  | n + 1 => ((x >>> (k * n)) % 2^k) ||| (reverseGroups k x n <<< k)

theorem reverseGroups_bit (k x n j i : Nat) (hi : i < k) :
    (reverseGroups k x n).testBit (k * j + i) =
      (decide (j < n) && x.testBit (k * (n - 1 - j) + i)) := by
  induction n generalizing j with
  | zero => simp [reverseGroups]
  | succ n ih =>
    rw [reverseGroups, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases j with
    | zero => simp [hi, Nat.not_le.mpr hi]
    | succ j =>
      have ge : k * (j + 1) + i ≥ k := by rw [Nat.mul_succ]; omega
      rw [show k * (j + 1) + i - k = k * j + i by rw [Nat.mul_succ]; omega, ih j]
      simp [ge, Nat.not_lt.mpr ge, show n - (j + 1) = n - 1 - j by omega]

theorem reverseGroups_twice (k x n : Nat) (hk : 0 < k) :
    reverseGroups k (reverseGroups k x n) n = maskU (k * n) x := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← Nat.div_add_mod b k, reverseGroups_bit _ _ _ _ _ (Nat.mod_lt b hk),
    reverseGroups_bit _ _ _ _ _ (Nat.mod_lt b hk), maskU, Nat.testBit_mod_two_pow]
  have hm := Nat.mod_lt b hk
  generalize b / k = j
  by_cases h : j < n
  · have lt := Nat.mul_le_mul_left k h
    rw [Nat.mul_succ] at lt
    simp [h, show n - 1 - j < n by omega,
      show n - 1 - (n - 1 - j) = j by omega, show k * j + b % k < k * n by omega]
  · have le := Nat.mul_le_mul_left k (Nat.le_of_not_lt h)
    simp [h, show ¬ k * j + b % k < k * n by omega]

inductive Reversal where
  | bits | bytes

def Reversal.parse (name : String) : Option (Reversal × Nat) := do
  let (op, w) ← scalarName name
  match op with
  | "bitreverse" => return (.bits, w)
  | "bswap" => guard (w % 16 == 0); return (.bytes, w)
  | _ => none

def Reversal.eval (op : Reversal) (w : Nat) (args : List Scalar) : Option Scalar := do
  let [x] := args | none
  return x.map fun v => match op with
    | .bits => reverseGroups 1 v w
    | .bytes => reverseGroups 8 v (w / 8)

theorem Reversal.propagate (op : Reversal) (w : Nat) :
    op.eval w [.poison] = some .poison := rfl

/-- Simple LLVM intrinsics used by clang lowering of C helpers. -/
private def wordIntrinsic (name : String) (args : List Word) : Option Word :=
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
  | "llvm.fshl.i32", [a, b, c] =>
      let r := c % 32
      if r == 0 then some (maskU 32 a)
      else some (maskU 32 (a * 2^r + b / 2^(32 - r)))
  | _, _ => none

def intrinsic (name : String) (args : List Word) : Option Word :=
  match BitCount.parse name with
  | some (op, w) => (op.eval w (args.map Scalar.word)).bind Scalar.concrete
  | none => match Reversal.parse name with
    | some (op, w) => (op.eval w (args.map Scalar.word)).bind Scalar.concrete
    | none => wordIntrinsic name args

def countCall (c : Call) : Option (BitCount × Nat) :=
  match c.callee with
  | .fn n => BitCount.parse n
  | _ => none

def reversalCall (c : Call) : Option (Reversal × Nat) :=
  match c.callee with
  | .fn n => Reversal.parse n
  | _ => none

/-- Concrete projection for arithmetic certificates. Both poison and immediate
failure lack a word. Execution distinguishes them in evalBinary. -/
def evalBinop (op : BinOp) (fl : Flags) (m : Nat) (x y : Word) : Option Word :=
  let lhs := BitVec.ofNat m x
  let rhs := BitVec.ofNat m y
  let x := lhs.toNat
  let y := rhs.toNat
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
  | .and => some (lhs &&& rhs).toNat
  | .or => some (lhs ||| rhs).toNat
  | .xor => some (lhs ^^^ rhs).toNat
  | .shl =>
      if y ≥ m then none
      else if fl.nuw && x * 2 ^ y ≥ 2 ^ m then none
      else if fl.nsw && ¬(smin ≤ sx * 2 ^ y ∧ sx * 2 ^ y ≤ smax) then none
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
      if y == 0 || (fl.exact && x % y != 0) then none else some (x / y)
  | .urem =>
      if y == 0 then none else some (x % y)
  | .sdiv =>
      if sy = 0 then none
      else if sx = smin ∧ sy = -1 then none
      else if fl.exact && sx.tmod sy != 0 then none
      else some (mask m (Int.tdiv sx sy))
  | .srem =>
      if sy = 0 then none
      else if sx = smin ∧ sy = -1 then none
      else some (mask m (sx - Int.tdiv sx sy * sy))

/-- Keep deferred failures inside the scalar even for symbolic operands.
Use only for operations without immediate undefined behavior. -/
def deferred (op : BinOp) (fl : Flags) (m : Nat) : Scalar → Scalar → Scalar
  | .word x, .word y => ((evalBinop op fl m x y).map Scalar.word).getD .poison
  | _, _ => .poison

/-- A poisoned divisor is immediate UB. An inexact division with a valid
divisor produces poison, as do invalid shifts and wrap flag violations. -/
def evalBinary (op : BinOp) (fl : Flags) (m : Nat) (a b : Scalar) : Option Scalar :=
  match op with
  | .udiv | .sdiv | .urem | .srem =>
    match a, b with
    | .word x, .word y =>
      match evalBinop op fl m x y with
      | some v => some (.word v)
      | none => if (evalBinop op {} m x y).isSome then some .poison else none
    | _, _ => if (b.concrete.map (maskU m)).getD 0 == 0 then none else some .poison
  | _ => some (deferred op fl m a b)

theorem overflow_is_poison (op : BinOp) (fl : Flags) (w x y : Nat)
    (arith : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl)
    (h : evalBinop op fl w x y = none) :
    evalBinary op fl w (.word x) (.word y) = some .poison := by
  simp only [evalBinary, deferred, h]
  rcases arith with rfl | rfl | rfl | rfl <;> rfl

/-- Unsigned truncation may discard only zeros. Signed truncation must
preserve the signed value, including the sign bit of the narrow result. -/
def evalTrunc (fw tw : Bits) (fl : Flags) : Scalar → Scalar
  | .poison => .poison
  | .word v =>
    let x := maskU fw v
    let y := maskU tw x
    if (fl.nuw && x != y) || (fl.nsw && signedOf fw x != signedOf tw y)
    then .poison else .word y

theorem trunc_defined_iff (fw tw : Bits) (fl : Flags) (v : Word) :
    let x := maskU fw v
    (evalTrunc fw tw fl (.word v)).concrete = some (maskU tw x) ↔
      (fl.nuw = true → x < 2 ^ tw) ∧
      (fl.nsw = true → signedOf fw x = signedOf tw (maskU tw x)) := by
  intro x
  have eq : x = maskU tw x ↔ x < 2 ^ tw := by
    constructor
    · intro h
      exact h.symm ▸ (show maskU tw x < 2 ^ tw from Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 2)))
    · exact fun h => (Nat.mod_eq_of_lt h).symm
  rw [← eq]
  simp [evalTrunc, x]
  split <;> simp [Scalar.concrete] <;> grind

/-- Apply one non-terminator instruction, binding its result register. -/
def applyInstr (r : Rt) (name : Option String) (i : Instr) : Option Rt := do
  let bind := r.bindResult name
  match i with
  | .binop op fl w a b =>
      let m := if w == 0 then 32 else w
      return bind (← evalBinary op fl m (← evalScalar r m a) (← evalScalar r m b))
  | .icmp pred w a b =>
      let m := if w == 0 then 32 else w
      match ← evalScalar r m a, ← evalScalar r m b with
      | .word x, .word y =>
        let x := maskU m x
        let y := maskU m y
        let test : Bool := match pred with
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
        return bind (.word (if test then 1 else 0))
      | _, _ => return bind .poison
  | .select c ty t f =>
      match ← evalScalar r 1 c with
      | .poison => return bind .poison
      | .word cv =>
        -- Keep the choice inside the word for symbolic conditions. A missing
        -- or poisoned unchosen operand must not affect the selected value.
        match evalScalar r ty.bits t, evalScalar r ty.bits f with
        | some (.word a), some (.word b) => return bind (.word (if cv != 0 then a else b))
        | a, b => return bind (← if cv != 0 then a else b)
  | .zext fw tw v => return bind ((← evalScalar r fw v).map (maskU tw ∘ maskU fw))
  | .sext fw tw v => return bind ((← evalScalar r fw v).map (mask tw ∘ signedOf fw))
  | .trunc fw tw v fl => return bind (evalTrunc fw tw fl (← evalScalar r fw v))
  | .gep elem base steps =>
      let b ← evalScalar r 64 base
      let indices ← steps.mapM fun s => evalScalar r s.ty.bits s.value
      if b == .poison || indices.contains .poison then return bind .poison
      return bind (.word (← gepOf r.mem elem (← b.concrete) r steps))
  | .load elem ptr _ =>
      let p ← evalVal r 64 ptr
      let w := typeSize elem
      let v ← r.mem.loadLE (blockOf p) (ofsOf p) w
      return bind (if r.mem.hasPoison (blockOf p) (ofsOf p) w then .poison
        else .word (maskU elem.bits v))
  | .store elem ptr value _ =>
      let p ← evalVal r 64 ptr
      let v ← evalScalar r elem.bits value
      let mem ← match v with
        | .word x => r.mem.storeLE (blockOf p) (ofsOf p) (typeSize elem) x
        | .poison => r.mem.storeLE (blockOf p) (ofsOf p) (typeSize elem) 0 true
      return { r with mem }
  | .alloca elem count =>
      let n ← match count with
        | some c => evalVal r 64 c
        | none => some 1
      let (mem, b) := r.mem.alloc (typeSize elem * n)
      return { bind (.word (ptrOf b 0)) with mem }
  | .call c =>
      if let some (op, w) := countCall c then
        let args ← c.args.mapM (evalScalar r w)
        return bind (← op.eval w args)
      if let some (op, w) := reversalCall c then
        let args ← c.args.mapM (evalScalar r w)
        return bind (← op.eval w args)
      let args ← c.args.mapM (evalScalar r 64)
      if args.contains .poison then
        match c.callee with
        | .fn n => if n.startsWith "llvm." then return bind .poison
        | _ => pure ()
        failure
      -- The local return oracle supplies words only. Void calls leave
      -- registers unchanged. External side effects require Effect.next.
      if c.ret.isNone then return r
      let ws ← args.mapM Scalar.concrete
      let out ← match c.callee with
        | .fn n => wordIntrinsic n ws <|> r.callRet n ws
        | .asm t _ => r.asmRet t ws
        | .indirect _ => none
      return bind (.word out)
  | .freeze ty v =>
      let x ← if v == .undef then some Scalar.poison else evalScalar r ty.bits v
      return { bind (x.freeze ty.bits (r.choices r.cursor)) with cursor := r.cursor + 1 }
  | .phi ty inc =>
      let (v, _) ← inc.find? (fun x => x.2 == r.pred)
      let src := r.phiSource
      return { bind (← evalScalar src ty.bits v) with phiRegs := some src.regs }
  | .extractvalue v _ => return bind (← evalScalar r 64 v)
  | .insertvalue v x _ | .extram _ _ v x =>
      let a ← evalScalar r 64 v
      let b ← evalScalar r 64 x
      return bind (if b == .poison then .poison else a)

/-- Even if the result shadows a loop-carried operand, subsequent phis
read exactly the same predecessor state, including its poison values. -/
theorem phi_preserves_source {r t : Rt} {name ty inc}
    (h : applyInstr r name (.phi ty inc) = some t) :
    t.phiSource = r.phiSource := by
  simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  cases name <;> rfl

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

inductive Exit where
  | done (result : Scalar)
  | jump (target : String)

/-- Shared terminator logic. Poison in a selected branch condition is immediate UB. -/
def finish (r : Rt) (ret : Ty) (term : Term) : Option Exit := do
  match term with
  | .ret (some v) => return .done (← evalScalar r ret.bits v)
  | .ret none => return .done (.word 0)
  | .br t | .callbr _ t _ => return .jump t
  | .cbr c t e => return .jump (if (← evalVal r 1 c) != 0 then t else e)
  | .switch v d cases =>
      let w ← evalVal r 64 v
      return .jump (((cases.find? fun c => mask 64 c.value == w).map Case.target).getD d)
  | .unreachable => failure

def runFn (f : Fn) (fuel : Nat) (r : Rt) (label : String := "entry") : Option Scalar :=
  match fuel with
  | 0 => none
  | fuel' + 1 => do
      let blk ← f.blocks.find? (fun b => b.label == label)
      let (st, term) ← runBlock r blk
      match ← finish st f.ret term with
      | .done v => return v
      | .jump t => runFn f fuel' (st.arrive blk.label) t

def entryState (f : Fn) (args : List Word) (r : Rt) : Rt :=
  { r.arrive "" with args, regs := (f.params.zip args).map (fun ((n, _), v) => (n, .word v)) }

def runEntryValue (f : Fn) (fuel : Nat) (args : List Word) (r : Rt := { mem := Mem.empty }) :
    Option Scalar :=
  runFn f fuel (entryState f args r) "entry"

/-- Compatibility projection for concrete differential tests. -/
def runEntry (f : Fn) (fuel : Nat) (args : List Word) (r : Rt := { mem := Mem.empty }) :
    Option Word :=
  (runEntryValue f fuel args r).bind Scalar.concrete

end Klean.Llvm
