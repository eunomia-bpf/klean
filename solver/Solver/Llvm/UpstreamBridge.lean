import Solver.Llvm.Poison

/-!
# Scalar correspondence with LeanMLIR

Specification reference: https://github.com/opencompl/lean-mlir
b8c4a771319a044854a4bbb49b8821381ef86ff8 (Apache-2.0).
Original proofs, no upstream source included. The alignment test instantiates
these equalities with the pinned definitions outside the production build.
-/
namespace Klean.Llvm.Upstream

variable {w : Nat}

private theorem signed (x : BitVec w) : signedOf w x.toNat = x.toInt := by
  simp [signedOf, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, ← Nat.not_lt]

private theorem exactShift (x : BitVec w) (k : Nat) :
    (x >>> k) <<< k = x ↔ x.toNat % 2^k = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)]
  have := Nat.mod_add_div x.toNat (2^k)
  rw [Nat.mul_comm] at this
  omega

private theorem unsignedShift (x : BitVec w) (k : Nat) :
    (x <<< k) >>> k = x ↔ x.toNat * 2^k < 2^w := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  constructor
  · intro h
    have le := Nat.div_mul_le_self (x.toNat * 2^k % 2^w) (2^k)
    rw [h] at le
    exact Nat.lt_of_le_of_lt le (Nat.mod_lt _ (Nat.two_pow_pos w))
  · intro h
    rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

private theorem signedShift (x : BitVec w) (k : Nat) (hk : k < w) :
    (x <<< k).sshiftRight k = x ↔
      -(2^(w-1) : Int) ≤ x.toInt * 2^k ∧ x.toInt * 2^k ≤ 2^(w-1) - 1 := by
  let z := x.toInt * 2^k
  have shift : (x <<< k).toInt = z.bmod (2^w) := by
    unfold z
    rw [BitVec.toInt_shiftLeft, Nat.shiftLeft_eq, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 by rfl, BitVec.toInt_eq_toNat_bmod, Int.bmod_mul_bmod]
  have size : ((2^w : Nat) : Int) = 2^(w-1) * 2 := by
    rw [Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl, ← Int.pow_succ, show (w-1).succ = w by omega]
  have dvd : (2^k : Int) ∣ z.bmod (2^w) := by
    have sub : (2^k : Int) ∣ z - z.bmod (2^w) := by
      apply Int.dvd_trans _ Int.dvd_self_sub_bmod
      rw [Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl]
      exact ⟨2^(w-k), by rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]⟩
    have dz : (2^k : Int) ∣ z := ⟨x.toInt, Int.mul_comm ..⟩
    simpa only [show z - (z - z.bmod (2^w)) = z.bmod (2^w) by omega] using Int.dvd_sub dz sub
  rw [← BitVec.toInt_inj, BitVec.toInt_sshiftRight, shift,
    Int.shiftRight_eq_div_pow, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl]
  constructor
  · intro h
    have eq := Int.ediv_mul_cancel dvd
    rw [h] at eq
    have lo := Int.le_bmod (x := z) (Nat.two_pow_pos w)
    have hi := Int.bmod_lt (x := z) (Nat.two_pow_pos w)
    rw [size] at lo hi
    omega
  · intro h
    rw [Int.bmod_eq_of_le (by rw [size]; unfold z; omega) (by rw [size]; unfold z; omega)]
    exact Int.mul_ediv_cancel _ (Int.ne_of_gt (Int.pow_pos (by decide)))

private theorem signedRight (x : BitVec w) (k : Nat) :
    (x.sshiftRight k).toNat = mask w (x.toInt.fdiv (2^k)) := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := x.sshiftRight k)]
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt (Int.pow_pos (by decide)))]
  simp [mask, BitVec.toNat_ofInt]

private theorem signedDiv (x y : BitVec w) :
    (x.sdiv y).toNat = mask w (x.toInt.tdiv y.toInt) := by
  have eq : x.sdiv y = BitVec.ofInt w (x.toInt.tdiv y.toInt) := by
    rw [← BitVec.toInt_inj, BitVec.toInt_sdiv, BitVec.toInt_ofInt]
  simp [eq, mask, BitVec.toNat_ofInt]

private theorem signedRem (x y : BitVec w) :
    (x.srem y).toNat = mask w (x.toInt - x.toInt.tdiv y.toInt * y.toInt) := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := x.srem y)]
  simp [BitVec.toInt_srem, BitVec.toNat_ofInt, mask, Int.tmod_def, Int.mul_comm]

private theorem exactDiv (x y : BitVec w) :
    x.smod y = 0 ↔ x.toInt.tmod y.toInt = 0 := by
  rw [← BitVec.toInt_inj, BitVec.toInt_smod, show (0 : BitVec w).toInt = 0 by simp,
    ← Int.dvd_iff_fmod_eq_zero, Int.dvd_iff_tmod_eq_zero]

private theorem zeroU (x : BitVec w) : x = 0 ↔ x.toNat = 0 := by
  rw [← BitVec.toNat_inj]; simp

private theorem zeroS (x : BitVec w) : x = 0 ↔ x.toInt = 0 := by
  rw [← BitVec.toInt_inj]; simp

private theorem minimum (x : BitVec w) (pos : 0 < w) :
    x = BitVec.intMin w ↔ x.toInt = -(2^(w-1) : Int) := by
  have lt : 2^(w-1) < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [← BitVec.toInt_inj, BitVec.toInt_intMin, Nat.mod_eq_of_lt lt]
  simp

private theorem minusOne (x : BitVec w) (pos : 0 < w) :
    x = -1 ↔ x.toInt = -1 := by
  have h : (-1 : BitVec w) = BitVec.allOnes w := BitVec.neg_one_eq_allOnes
  rw [h, ← BitVec.toInt_inj, BitVec.toInt_allOnes, ite_eq_left pos]

/-- Normal form for the concrete projection of all thirteen operations.
Every test is at operand width, before projecting the result to a word. -/
theorem binary (op : BinOp) (f : Flags) (a b : BitVec w) :
    (evalBinary op f w (.word a.toNat) (.word b.toNat)).bind Scalar.concrete =
    match op with
    | .add => if f.nsw ∧ a.saddOverflow b then none else
        if f.nuw ∧ a.uaddOverflow b then none else some (a + b).toNat
    | .sub => if f.nsw ∧ a.ssubOverflow b then none else
        if f.nuw ∧ a.usubOverflow b then none else some (a - b).toNat
    | .mul => if f.nsw ∧ a.smulOverflow b then none else
        if f.nuw ∧ a.umulOverflow b then none else some (a * b).toNat
    | .and => some (a &&& b).toNat
    | .or => if f.disjoint ∧ a &&& b != 0 then none else some (a ||| b).toNat
    | .xor => some (a ^^^ b).toNat
    | .shl => if f.nsw ∧ (a <<< b.toNat).sshiftRight b.toNat ≠ a then none else
        if f.nuw ∧ (a <<< b.toNat) >>> b.toNat ≠ a then none else
        if b.toNat ≥ w then none else some (a <<< b.toNat).toNat
    | .lshr => if f.exact ∧ (a >>> b.toNat) <<< b.toNat ≠ a then none else
        if b.toNat ≥ w then none else some (a >>> b.toNat).toNat
    | .ashr => if f.exact ∧ (a >>> b.toNat) <<< b.toNat ≠ a then none else
        if b.toNat ≥ w then none else some (a.sshiftRight b.toNat).toNat
    | .udiv => if f.exact ∧ a.umod b ≠ 0 then none else
        if b = 0 then none else some (a / b).toNat
    | .urem => if b = 0 then none else some (a % b).toNat
    | .sdiv => if f.exact ∧ a.smod b ≠ 0 then none else
        if b == 0 || (w != 1 && a == BitVec.intMin w && b == -1) then none
        else some (a.sdiv b).toNat
    | .srem => if b == 0 || (w != 1 && a == BitVec.intMin w && b == -1) then none
        else some (a.srem b).toNat := by
  rw [evalBinary_project]
  have sub : a.toNat + 2^w - b.toNat = 2^w - b.toNat + a.toNat := by
    have := b.isLt
    omega
  cases op
  case add | sub | mul =>
    simp [evalBinop, signed, maskU, sub, BitVec.saddOverflow, BitVec.uaddOverflow,
      BitVec.ssubOverflow, BitVec.usubOverflow, BitVec.smulOverflow, BitVec.umulOverflow,
      BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul] <;> grind
  case and | xor => simp [evalBinop]
  case or => simp only [evalBinop, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, zeroU, BitVec.toNat_and]
  case shl =>
    by_cases h : b.toNat < w
    · simp [evalBinop, maskU, signed, Nat.not_le.mpr h, ne_eq, signedShift a _ h,
        unsignedShift, Nat.shiftLeft_eq] <;> grind
    · simp [evalBinop, Nat.le_of_not_lt h]
  case lshr | ashr =>
    simp [evalBinop, signed, ne_eq, exactShift, signedRight, Nat.shiftRight_eq_div_pow] <;> grind
  case udiv | urem =>
    have rem : a.umod b = 0 ↔ a.toNat % b.toNat = 0 := (zeroU _).trans
      (by rw [show a.umod b = a % b by rfl, BitVec.toNat_umod])
    simp only [evalBinop, BitVec.ofNat_toNat, BitVec.setWidth_eq, ne_eq, rem, zeroU b,
      BitVec.toNat_udiv, BitVec.toNat_umod, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] <;> grind
  case sdiv | srem =>
    by_cases pos : 0 < w
    · simp only [evalBinop, BitVec.ofNat_toNat, BitVec.setWidth_eq, signed, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, zeroS b, minimum a pos, minusOne b pos,
        signedDiv, signedRem, exactDiv] <;> grind
    · have : w = 0 := by omega
      subst w
      have ha : a = 0 := Subsingleton.elim ..
      have hb : b = 0 := Subsingleton.elim ..
      subst a b
      simp [evalBinop, signedOf]

/-- Read a width-indexed optional value as an SSA scalar. -/
def scalar (v : Option (BitVec w)) : Scalar :=
  (v.map (fun x => Scalar.word x.toNat)).getD .poison

theorem refinement (x y : Option (BitVec w)) :
    Poison.Below (scalar x) (scalar y) ↔ x = none ∨ x = y := by
  cases x <;> cases y <;>
    simp [Poison.below_iff_concrete, scalar, Scalar.concrete, BitVec.toNat_inj, eq_comm]

theorem compare (p : IcmpPred) (x y : BitVec w) :
    compareInt p w x.toNat y.toNat =
      match p with
      | .eq => x == y
      | .ne => x != y
      | .ult => x.ult y
      | .ule => x.ule y
      | .ugt => y.ult x
      | .uge => y.ule x
      | .slt => x.slt y
      | .sle => x.sle y
      | .sgt => y.slt x
      | .sge => y.sle x := by
  cases p <;> apply Bool.eq_iff_iff.mpr <;>
    simp [maskU, signed, BitVec.toNat_inj, BitVec.ult_iff_toNat_lt,
      BitVec.ule_iff_toNat_le, BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]

theorem select (r : Rt) (name : Option String) (c a b : Val) (ty : Ty)
    (cond : Option (BitVec 1)) (x y : Scalar)
    (hc : evalScalar r 1 c = some (scalar cond))
    (hx : evalScalar r ty.bits a = some x) (hy : evalScalar r ty.bits b = some y) :
    applyInstr r name (.select c ty a b) =
      some (r.bindResult name (match cond with
        | none => .poison
        | some bit => if bit = 1#1 then x else y)) := by
  cases cond with
  | none => simp [applyInstr, hc, hx, hy, scalar]
  | some bit =>
    have one : maskU 1 bit.toNat ≠ 0 ↔ bit = 1#1 := by
      rw [← BitVec.toNat_inj]
      have small : bit.toNat < 2 := bit.isLt
      simp [maskU]
      omega
    cases x <;> cases y <;> simp [applyInstr, hc, hx, hy, scalar] <;>
      split <;> simp_all

theorem sext (r : Rt) (name : Option String) (a : Val) (tw : Nat)
    (x : Option (BitVec w)) (hx : evalScalar r w a = some (scalar x)) :
    applyInstr r name (.sext w tw a) =
      some (r.bindResult name (scalar (x.map (BitVec.signExtend tw)))) := by
  cases x <;> simp [applyInstr, hx, Scalar.map, scalar, maskU, signed, BitVec.signExtend,
    BitVec.toNat_ofInt, mask]

theorem zext (tw : Nat) (nneg : Bool) (x : BitVec w) :
    evalZext w tw nneg (.word x.toNat) =
      if nneg ∧ x.msb then .poison else .word (x.zeroExtend tw).toNat := by
  cases nneg
  · simp [evalZext, Scalar.map, maskU, BitVec.zeroExtend, BitVec.toNat_setWidth]
  · simpa using nneg_result x tw

theorem trunc (tw : Nat) (h : tw ≤ w) (f : Flags) (x : BitVec w) :
    evalTrunc w tw f (.word x.toNat) =
      if f.nsw ∧ (x.truncate tw).signExtend w ≠ x then .poison else
      if f.nuw ∧ (x.truncate tw).zeroExtend w ≠ x then .poison else
      .word (x.truncate tw).toNat := by
  let y := x.truncate tw
  have s : y.signExtend w = x ↔ y.toInt = x.toInt := by
    rw [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le h]
  have u : y.zeroExtend w = x ↔ y.toNat = x.toNat := by
    rw [← BitVec.toNat_inj, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) h))]
  have narrow : maskU tw x.toNat = y.toNat := (BitVec.toNat_setWidth tw x).symm
  have keep : maskU w x.toNat = x.toNat := Nat.mod_eq_of_lt x.isLt
  simp only [evalTrunc, keep, narrow, signed, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, ne_eq]
  grind

end Klean.Llvm.Upstream
