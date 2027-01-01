import Solver.Llvm.Loop

/-!
Unsigned range analysis for private scalar LLVM functions. A certificate maps
each dynamic block entry, identified by predecessor and label so that phi
selection is exact, to intervals for defined registers. `check` verifies that
the map is closed under every block edge, narrowing the tested register on the
two sides of a conditional branch. `infer` proposes such a map by iteration
with widening; it carries no proof obligation because only `check` is trusted.

An accepted function has no failing block visit for any argument in the given
ranges and any number of loop iterations: no immediate undefined behavior, no
poison in a computed register or return value, and no undefined operand.
Termination is not claimed. Memory, calls, aggregates and `callbr` are
rejected. Rejection is not evidence of a bug.
-/
namespace Klean.Llvm.Range
open Effect

/-- An inclusive range of unsigned words. -/
structure Itv where
  lo : Nat
  hi : Nat
  deriving Repr, Inhabited, BEq, DecidableEq

def Itv.Has (I : Itv) (x : Nat) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def top (w : Nat) : Itv := ⟨0, 2 ^ w - 1⟩

/-- Keep a range that already fits the width. A wider one may wrap. -/
def fit (w : Nat) (I : Itv) : Itv := if I.hi < 2 ^ w then I else top w

def hull (I J : Itv) : Itv := ⟨min I.lo J.lo, max I.hi J.hi⟩

theorem lt_two_pow_of_top {w x : Nat} (h : x ≤ 2 ^ w - 1) : x < 2 ^ w := by
  have := Nat.two_pow_pos w
  omega

theorem top_has {w x : Nat} (h : x < 2 ^ w) : (top w).Has x :=
  ⟨Nat.zero_le _, by show x ≤ 2 ^ w - 1; omega⟩

theorem fit_has {w x : Nat} {I : Itv} (h : I.Has x) : (fit w I).Has (x % 2 ^ w) := by
  unfold fit
  split
  next lt => rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.2 lt)]
  next => exact top_has (Nat.mod_lt _ (Nat.two_pow_pos w))

theorem fit_hi (w : Nat) (I : Itv) : (fit w I).hi < 2 ^ w := by
  unfold fit
  split
  · assumption
  · have := Nat.two_pow_pos w
    show 2 ^ w - 1 < 2 ^ w
    omega

theorem hull_left {I J : Itv} {x : Nat} (h : I.Has x) : (hull I J).Has x :=
  ⟨Nat.le_trans (Nat.min_le_left _ _) h.1, Nat.le_trans h.2 (Nat.le_max_left _ _)⟩

theorem hull_right {I J : Itv} {x : Nat} (h : J.Has x) : (hull I J).Has x :=
  ⟨Nat.le_trans (Nat.min_le_right _ _) h.1, Nat.le_trans h.2 (Nat.le_max_right _ _)⟩

/-! ### Binary operations -/

/-- The result range when both operands fit the width, or `none` when some
pair of operands could trap or produce poison. -/
def binop (op : BinOp) (fl : Flags) (m : Nat) (A B : Itv) : Option Itv :=
  let half := 2 ^ (m - 1)
  match op with
  | .add =>
    if fl.nsw && !decide (A.hi + B.hi < half) then none
    else if A.hi + B.hi < 2 ^ m then some ⟨A.lo + B.lo, A.hi + B.hi⟩
    else if fl.nuw then none else some (top m)
  | .sub =>
    if B.hi ≤ A.lo then
      if fl.nsw && !decide (A.hi < half) then none else some ⟨A.lo - B.hi, A.hi - B.lo⟩
    else if fl.nuw || fl.nsw then none else some (top m)
  | .mul =>
    if fl.nsw && !decide (A.hi < half ∧ B.hi < half ∧ A.hi * B.hi < half) then none
    else if A.hi * B.hi < 2 ^ m then some ⟨A.lo * B.lo, A.hi * B.hi⟩
    else if fl.nuw then none else some (top m)
  | .and => some ⟨0, min A.hi B.hi⟩
  | .or => if fl.disjoint then none else some ⟨max A.lo B.lo, 2 ^ m - 1⟩
  | .xor => some (top m)
  | .shl =>
    if !decide (B.hi < m) then none
    else if fl.nsw && !decide (A.hi * 2 ^ B.hi < half) then none
    else if A.hi * 2 ^ B.hi < 2 ^ m then some ⟨A.lo * 2 ^ B.lo, A.hi * 2 ^ B.hi⟩
    else if fl.nuw then none else some (top m)
  | .lshr =>
    if decide (B.hi < m) && !fl.exact then some ⟨A.lo / 2 ^ B.hi, A.hi / 2 ^ B.lo⟩ else none
  | .ashr => if decide (B.hi < m) && !fl.exact then some (top m) else none
  | .udiv =>
    if decide (0 < B.lo) && !fl.exact then some ⟨A.lo / B.hi, A.hi / B.lo⟩ else none
  | .urem => if 0 < B.lo then some ⟨0, min A.hi (B.hi - 1)⟩ else none
  | .sdiv => if decide (0 < B.lo ∧ B.hi < half) && !fl.exact then some (top m) else none
  | .srem => if 0 < B.lo ∧ B.hi < half then some (top m) else none

theorem signed_small {m x : Nat} (h : x < 2 ^ (m - 1)) : signedOf m x = x := by
  simp [signedOf, h]

theorem nsw_range {m z : Nat} (h : z < 2 ^ (m - 1)) :
    -(2 ^ (m - 1) : Int) ≤ (z : Int) ∧ (z : Int) ≤ 2 ^ (m - 1) - 1 := by
  have cast : ((2 ^ (m - 1) : Nat) : Int) = (2 : Int) ^ (m - 1) := by simp
  omega

theorem mask_lt (w : Nat) (v : Int) : mask w v < 2 ^ w := by
  have cast : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  have pos := Nat.two_pow_pos w
  have lt := Int.emod_lt_of_pos v (b := (2 : Int) ^ w) (by omega)
  have nonneg := Int.emod_nonneg v (b := (2 : Int) ^ w) (by omega)
  unfold mask
  exact (Int.toNat_lt nonneg).mpr (by omega)

theorem binop_sound {op fl m A B I x y} (h : binop op fl m A B = some I)
    (hx : A.Has x) (hy : B.Has y) (ax : A.hi < 2 ^ m) (by' : B.hi < 2 ^ m) :
    ∃ z, evalBinop op fl m x y = some z ∧ I.Has z := by
  have xm : x < 2 ^ m := Nat.lt_of_le_of_lt hx.2 ax
  have ym : y < 2 ^ m := Nat.lt_of_le_of_lt hy.2 by'
  have pos := Nat.two_pow_pos m
  have ex : (BitVec.ofNat m x).toNat = x := by simp [Nat.mod_eq_of_lt xm]
  have ey : (BitVec.ofNat m y).toNat = y := by simp [Nat.mod_eq_of_lt ym]
  obtain ⟨xl, xh⟩ := hx
  obtain ⟨yl, yh⟩ := hy
  cases op
  case add =>
    simp only [binop] at h
    split at h
    · contradiction
    next signed =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
      Decidable.not_not] at signed
    have sgn : fl.nsw = true → -(2 ^ (m - 1) : Int) ≤ signedOf m x + signedOf m y ∧
        signedOf m x + signedOf m y ≤ 2 ^ (m - 1) - 1 := by
      intro ns
      have sum := signed ns
      rw [signed_small (show x < 2 ^ (m - 1) by omega),
        signed_small (show y < 2 ^ (m - 1) by omega), ← Int.natCast_add]
      exact nsw_range (by omega)
    split at h
    next fits =>
      cases h
      have sum : x + y < 2 ^ m := by omega
      refine ⟨x + y, ?_, by constructor <;> simp <;> omega⟩
      simp [evalBinop, ex, ey, maskU, Nat.mod_eq_of_lt sum, sum]
      exact sgn
    next =>
      split at h
      · contradiction
      next nu =>
        cases h
        refine ⟨maskU m (x + y), ?_, top_has (Nat.mod_lt _ pos)⟩
        simp [evalBinop, ex, ey, nu]
        exact sgn
  case sub =>
    simp only [binop] at h
    split at h
    next le =>
      split at h
      · contradiction
      next signed =>
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
          Decidable.not_not] at signed
        have yx : y ≤ x := by omega
        have eq : maskU m (x + 2 ^ m - y) = x - y := by
          rw [maskU, show x + 2 ^ m - y = x - y + 2 ^ m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        refine ⟨x - y, ?_, by constructor <;> simp <;> omega⟩
        have sgn : fl.nsw = true → -(2 ^ (m - 1) : Int) ≤ signedOf m x - signedOf m y ∧
            signedOf m x - signedOf m y ≤ 2 ^ (m - 1) - 1 := by
          intro ns
          have small := signed ns
          rw [signed_small (show x < 2 ^ (m - 1) by omega),
            signed_small (show y < 2 ^ (m - 1) by omega), ← Int.ofNat_sub yx]
          exact nsw_range (by omega)
        simp [evalBinop, ex, ey, eq, yx]
        exact sgn
    next =>
      split at h
      · contradiction
      next flags =>
        cases h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at flags
        refine ⟨maskU m (x + 2 ^ m - y), ?_, top_has (Nat.mod_lt _ pos)⟩
        simp [evalBinop, ex, ey, flags.1, flags.2]
  case mul =>
    simp only [binop] at h
    split at h
    · contradiction
    next rejected =>
    have signed : fl.nsw = true → A.hi < 2 ^ (m - 1) ∧ B.hi < 2 ^ (m - 1) ∧
        A.hi * B.hi < 2 ^ (m - 1) := fun ns => by
      simpa only [ns, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not,
        Decidable.not_not] using rejected
    have le : x * y ≤ A.hi * B.hi := Nat.mul_le_mul xh yh
    have sgn : fl.nsw = true → -(2 ^ (m - 1) : Int) ≤ signedOf m x * signedOf m y ∧
        signedOf m x * signedOf m y ≤ 2 ^ (m - 1) - 1 := by
      intro ns
      obtain ⟨a, b, p⟩ := signed ns
      rw [signed_small (show x < 2 ^ (m - 1) by omega),
        signed_small (show y < 2 ^ (m - 1) by omega), ← Int.natCast_mul]
      exact nsw_range (by omega)
    split at h
    next fits =>
      cases h
      have prod : x * y < 2 ^ m := by omega
      refine ⟨x * y, ?_, ⟨Nat.mul_le_mul xl yl, le⟩⟩
      simp [evalBinop, ex, ey, maskU, Nat.mod_eq_of_lt prod, prod]
      exact sgn
    next =>
      split at h
      · contradiction
      next nu =>
        cases h
        refine ⟨maskU m (x * y), ?_, top_has (Nat.mod_lt _ pos)⟩
        simp [evalBinop, ex, ey, nu]
        exact sgn
  case and =>
    cases h
    refine ⟨x &&& y, ?_, ⟨Nat.zero_le _, ?_⟩⟩
    · simp [evalBinop, BitVec.toNat_and, Nat.mod_eq_of_lt xm, Nat.mod_eq_of_lt ym]
    · exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left xh, Nat.le_trans Nat.and_le_right yh⟩
  case or =>
    simp only [binop] at h
    split at h
    · contradiction
    next dj =>
      cases h
      refine ⟨x ||| y, ?_, ⟨?_, ?_⟩⟩
      · simp [evalBinop, dj, BitVec.toNat_or, Nat.mod_eq_of_lt xm, Nat.mod_eq_of_lt ym]
      · exact Nat.max_le.mpr ⟨Nat.le_trans xl Nat.left_le_or, Nat.le_trans yl Nat.right_le_or⟩
      · have := Nat.or_lt_two_pow xm ym
        show x ||| y ≤ 2 ^ m - 1
        omega
  case xor =>
    cases h
    refine ⟨x ^^^ y, ?_, top_has (Nat.xor_lt_two_pow xm ym)⟩
    simp [evalBinop, BitVec.toNat_xor, Nat.mod_eq_of_lt xm, Nat.mod_eq_of_lt ym]
  case shl =>
    simp only [binop] at h
    split at h
    · contradiction
    next count =>
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at count
    split at h
    · contradiction
    next signed =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
      Decidable.not_not] at signed
    have le : x * 2 ^ y ≤ A.hi * 2 ^ B.hi :=
      Nat.mul_le_mul xh (Nat.pow_le_pow_right (by decide) yh)
    have below : ¬ m ≤ y := by omega
    have sgn : fl.nsw = true → -(2 ^ (m - 1) : Int) ≤ signedOf m x * 2 ^ y ∧
        signedOf m x * 2 ^ y ≤ 2 ^ (m - 1) - 1 := by
      intro ns
      have small := signed ns
      have xs : x ≤ x * 2 ^ y := Nat.le_mul_of_pos_right x (Nat.two_pow_pos y)
      rw [signed_small (show x < 2 ^ (m - 1) by omega),
        show (x : Int) * 2 ^ y = ((x * 2 ^ y : Nat) : Int) by simp]
      exact nsw_range (by omega)
    split at h
    next fits =>
      cases h
      have prod : x * 2 ^ y < 2 ^ m := by omega
      refine ⟨x * 2 ^ y, ?_, ⟨Nat.mul_le_mul xl (Nat.pow_le_pow_right (by decide) yl), le⟩⟩
      simp [evalBinop, ex, ey, maskU, below, Nat.mod_eq_of_lt prod, Nat.not_le.mpr prod]
      exact sgn
    next =>
      split at h
      · contradiction
      next nu =>
        cases h
        refine ⟨maskU m (x * 2 ^ y), ?_, top_has (Nat.mod_lt _ pos)⟩
        simp [evalBinop, ex, ey, nu, below]
        exact sgn
  case lshr =>
    simp only [binop] at h
    split at h
    next ok =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
      have below : ¬ m ≤ y := by omega
      refine ⟨x / 2 ^ y, by simp [evalBinop, ex, ey, below, ok.2], ⟨?_, ?_⟩⟩
      · exact Nat.le_trans (Nat.div_le_div_right xl)
          (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) yh) (Nat.two_pow_pos y))
      · exact Nat.le_trans (Nat.div_le_div_right xh)
          (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) yl) (Nat.two_pow_pos _))
    · contradiction
  case ashr =>
    simp only [binop] at h
    split at h
    next ok =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
      have below : ¬ m ≤ y := by omega
      refine ⟨mask m (Int.fdiv (signedOf m x) (2 ^ y)), ?_, top_has (mask_lt _ _)⟩
      simp [evalBinop, ex, ey, below, ok.2]
    · contradiction
  case udiv =>
    simp only [binop] at h
    split at h
    next ok =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
      have yn : y ≠ 0 := by omega
      refine ⟨x / y, by simp [evalBinop, ex, ey, yn, ok.2], ⟨?_, ?_⟩⟩
      · exact Nat.le_trans (Nat.div_le_div_right xl) (Nat.div_le_div_left yh (by omega))
      · exact Nat.le_trans (Nat.div_le_div_right xh) (Nat.div_le_div_left yl ok.1)
    · contradiction
  case urem =>
    simp only [binop] at h
    split at h
    next ok =>
      cases h
      have yn : y ≠ 0 := by omega
      refine ⟨x % y, by simp [evalBinop, ex, ey, yn], ⟨Nat.zero_le _, Nat.le_min.mpr ?_⟩⟩
      have := Nat.mod_lt x (show 0 < y by omega)
      exact ⟨Nat.le_trans (Nat.mod_le _ _) xh, by omega⟩
    · contradiction
  case sdiv =>
    simp only [binop] at h
    split at h
    next ok =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
      have sy : signedOf m y = y := signed_small (by omega)
      have nz : ¬ (y : Int) = 0 := by omega
      have neg : ¬ (y : Int) = -1 := by omega
      refine ⟨mask m (Int.tdiv (signedOf m x) y), ?_, top_has (mask_lt _ _)⟩
      simp [evalBinop, ex, ey, sy, neg, ok.2, show y ≠ 0 by omega]
    · contradiction
  case srem =>
    simp only [binop] at h
    split at h
    next ok =>
      cases h
      have sy : signedOf m y = y := signed_small (by omega)
      have neg : ¬ (y : Int) = -1 := by omega
      refine ⟨mask m (signedOf m x - Int.tdiv (signedOf m x) y * y), ?_, top_has (mask_lt _ _)⟩
      simp [evalBinop, ex, ey, sy, neg, show y ≠ 0 by omega]
    · contradiction

theorem evalBinary_word {op fl m x y z} (h : evalBinop op fl m x y = some z) :
    evalBinary op fl m (.word x) (.word y) = some (.word z) := by
  cases op <;> simp [evalBinary, deferred, h]

/-! ### Register environments -/

abbrev Env := List (String × Itv)

/-- Every listed register is bound to a defined word in its range. -/
def Holds (E : Env) (r : Rt) : Prop :=
  ∀ n I, E.lookup n = some I → ∃ x, r.get n = some (.word x) ∧ I.Has x

def Env.set (E : Env) (n : String) (I : Itv) : Env := (n, I) :: E.filter (fun p => p.1 != n)

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    rw [List.lookup_cons] at h
    split at h
    next eq =>
      cases h
      rw [eq_of_beq eq]
      exact List.mem_cons_self
    next => exact List.mem_cons_of_mem _ (ih h)

theorem lookup_filter_ne (E : Env) {m n : String} (ne : m ≠ n) :
    (E.filter (fun p => p.1 != n)).lookup m = E.lookup m := by
  induction E with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : k = n
    · have no : (m == n) = false := by simpa using ne
      simp [hk, List.lookup_cons, ih, no]
    · simp [hk, List.lookup_cons, ih]

theorem get_congr {r t : Rt} (h : r.regs = t.regs) (n : String) : r.get n = t.get n := by
  simp [Rt.get, h]

theorem Holds.congr {E : Env} {r t : Rt} (h : Holds E r) (same : t.regs = r.regs) : Holds E t :=
  fun n I found => by rw [get_congr same]; exact h n I found

theorem Holds.cons {E : Env} {r : Rt} {n : String} {I : Itv} {x : Nat}
    (h : Holds E r) (get : r.get n = some (.word x)) (hx : I.Has x) : Holds ((n, I) :: E) r := by
  intro m J found
  rw [List.lookup_cons] at found
  split at found
  next eq =>
    cases found
    rw [eq_of_beq eq]
    exact ⟨x, get, hx⟩
  next => exact h m J found

theorem Holds.set {E : Env} {r : Rt} {n : String} {I : Itv} {x : Nat}
    (h : Holds E r) (hx : I.Has x) : Holds (E.set n I) (r.set n (.word x)) := by
  intro m J found
  rw [Env.set, List.lookup_cons] at found
  split at found
  next eq =>
    cases found
    rw [eq_of_beq eq]
    exact ⟨x, Loop.get_set_self _ _ _, hx⟩
  next ne =>
    have ne : m ≠ n := by simpa using ne
    rw [lookup_filter_ne E ne] at found
    rw [Loop.get_set_ne _ _ ne]
    exact h m J found

/-- Argument words lie in the ranges assumed for them. -/
def Within (ranges : List Itv) (words : List Word) : Prop :=
  ∀ (i : Nat) (I : Itv), ranges[i]? = some I → ∃ x, words[i]? = some x ∧ I.Has x

def operand (E : Env) (args : List Itv) (m : Nat) : Val → Option Itv
  | .reg n => E.lookup n
  | .arg i => args[i]?
  | .int _ v => some ⟨mask m v, mask m v⟩
  | _ => none

theorem operand_sound {E args m v I} {r : Rt} (h : operand E args m v = some I)
    (env : Holds E r) (within : Within args r.args) :
    ∃ x, evalScalar r m v = some (.word x) ∧ I.Has x := by
  cases v <;> simp only [operand] at h <;> try contradiction
  case reg n =>
    obtain ⟨x, get, hx⟩ := env n I h
    exact ⟨x, get, hx⟩
  case arg i =>
    obtain ⟨x, get, hx⟩ := within i I h
    exact ⟨x, by simp [evalScalar, get], hx⟩
  case int b k =>
    cases h
    exact ⟨mask m k, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-! ### Instructions -/

/-- Facts at a program point: the current registers and, once a phi has run,
the snapshot that the remaining phis of the block read. -/
structure AState where
  cur : Env
  snap : Option Env := none

def Sound (a : AState) (r : Rt) : Prop :=
  Holds a.cur r ∧ match a.snap, r.phiRegs with
    | none, none => True
    | some S, some regs => Holds S { r with regs }
    | _, _ => False

def width (w : Nat) : Nat := if w == 0 then 32 else w

/-- The range of an instruction's result, or `none` if it may fail or be
undefined. -/
def value (args : List Itv) (pred : String) (a : AState) : Instr → Option Itv
  | .binop op fl w x y => do
    let A ← operand a.cur args (width w) x
    let B ← operand a.cur args (width w) y
    binop op fl (width w) (fit (width w) A) (fit (width w) B)
  | .icmp _ w x y => do
    let _ ← operand a.cur args (width w) x
    let _ ← operand a.cur args (width w) y
    return ⟨0, 1⟩
  | .select c ty t f => do
    let _ ← operand a.cur args 1 c
    let A ← operand a.cur args ty.bits t
    let B ← operand a.cur args ty.bits f
    return hull A B
  | .zext fw tw v nneg => do
    let A ← operand a.cur args fw v
    guard (!nneg || decide ((fit fw A).hi < 2 ^ (fw - 1)))
    return fit tw (fit fw A)
  | .sext _ tw v => do
    let _ ← operand a.cur args 64 v
    return top tw
  | .trunc fw tw v fl => do
    let A ← operand a.cur args fw v
    guard (!fl.nuw || decide ((fit fw A).hi < 2 ^ tw))
    guard (!fl.nsw || decide ((fit fw A).hi < 2 ^ (fw - 1) ∧ (fit fw A).hi < 2 ^ (tw - 1)))
    return fit tw (fit fw A)
  | .freeze ty v =>
    if v == .undef then some (top ty.bits) else operand a.cur args ty.bits v
  | .phi ty inc => do
    let (v, _) ← inc.find? (fun x => x.2 == pred)
    operand (a.snap.getD a.cur) args ty.bits v
  | _ => none

def isPhi : Instr → Bool
  | .phi .. => true
  | _ => false

def transfer (args : List Itv) (pred : String) (a : AState) (st : Stmt) : Option AState := do
  let I ← value args pred a st.body
  return { cur := match st.result with
              | some n => a.cur.set n I
              | none => a.cur,
           snap := if isPhi st.body then some (a.snap.getD a.cur) else a.snap }

def transfers (args : List Itv) (pred : String) (a : AState) : List Stmt → Option AState
  | [] => some a
  | st :: rest => do transfers args pred (← transfer args pred a st) rest

/-- What a successful instruction does to the registers. -/
def Applied (r t : Rt) (name : Option String) (phi : Bool) (x : Nat) : Prop :=
  t.regs = (r.bindResult name (.word x)).regs ∧
    t.phiRegs = (if phi then some r.phiSource.regs else r.phiRegs) ∧
    t.pred = r.pred ∧ t.args = r.args

theorem applied_bind (r : Rt) (name : Option String) (x : Nat) :
    Applied r (r.bindResult name (.word x)) name false x := by
  cases name <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem flag_le (p : Prop) [Decidable p] : (if p then 1 else 0 : Nat) ≤ 1 := by
  split <;> omega

theorem value_sound {args a i I} {r : Rt} (name : Option String)
    (h : value args r.pred a i = some I) (sound : Sound a r) (within : Within args r.args) :
    ∃ t x, applyInstr r name i = some t ∧ Applied r t name (isPhi i) x ∧ I.Has x := by
  have env := sound.1
  cases i <;> simp only [value] at h <;> try contradiction
  case binop op fl w u v =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, B, hB, hI⟩ := h
    obtain ⟨x, ex, hx⟩ := operand_sound hA env within
    obtain ⟨y, ey, hy⟩ := operand_sound hB env within
    -- The evaluator reduces each operand modulo the width.
    obtain ⟨z, ez, hz⟩ := binop_sound hI (fit_has (w := width w) hx)
      (fit_has (w := width w) hy) (fit_hi _ _) (fit_hi _ _)
    have reduce : evalBinop op fl (width w) x y = some z := by
      have eq : ∀ n : Nat, BitVec.ofNat (width w) n = BitVec.ofNat (width w) (n % 2 ^ width w) :=
        fun n => by apply BitVec.eq_of_toNat_eq; simp
      simpa only [evalBinop, ← eq] using ez
    refine ⟨_, z, ?_, applied_bind r name z, hz⟩
    simp only [width] at ex ey reduce
    simp only [applyInstr, ex, ey, Option.bind_eq_bind, Option.bind_some,
      evalBinary_word reduce, Option.pure_def]
  case icmp pr w u v =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    obtain ⟨x, ex, -⟩ := operand_sound hA env within
    obtain ⟨y, ey, -⟩ := operand_sound hB env within
    simp only [width] at ex ey
    simp only [applyInstr, ex, ey, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine ⟨_, _, rfl, applied_bind r name _, Nat.zero_le _, ?_⟩
    exact flag_le _
  case select c ty u v =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨C, hC, A, hA, B, hB, rfl⟩ := h
    obtain ⟨cv, ec, -⟩ := operand_sound hC env within
    obtain ⟨x, ex, hx⟩ := operand_sound hA env within
    obtain ⟨y, ey, hy⟩ := operand_sound hB env within
    refine ⟨_, if cv != 0 then x else y, ?_, applied_bind r name _, ?_⟩
    · simp [applyInstr, ec, ex, ey]
    · split
      · exact hull_left hx
      · exact hull_right hy
  case zext fw tw v nneg =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, _, sign, rfl⟩ := h
    obtain ⟨x, ex, hx⟩ := operand_sound hA env within
    have low := fit_has (w := fw) hx
    refine ⟨_, maskU tw (maskU fw x), ?_, applied_bind r name _, fit_has low⟩
    cases nneg with
    | false => simp [applyInstr, ex, evalZext, Scalar.map]
    | true =>
      have small : maskU fw x < 2 ^ (fw - 1) := by
        have : (fit fw A).hi < 2 ^ (fw - 1) := by simpa [guard] using sign
        exact Nat.lt_of_le_of_lt low.2 this
      simp [applyInstr, ex, evalZext, small]
  case sext fw tw v =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, rfl⟩ := h
    obtain ⟨x, ex, -⟩ := operand_sound hA env within
    -- A constant is reduced at the source width, not at the checked one.
    have same : ∃ z, evalScalar r fw v = some (.word z) := by
      cases v <;> simp only [operand] at hA <;> try contradiction
      all_goals first | exact ⟨_, rfl⟩ | exact ⟨_, ex⟩
    obtain ⟨z, ez⟩ := same
    refine ⟨_, mask tw (signedOf fw z), ?_, applied_bind r name _, top_has (mask_lt _ _)⟩
    simp [applyInstr, ez, Scalar.map]
  case trunc fw tw v fl =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, _, nuw, _, nsw, rfl⟩ := h
    obtain ⟨x, ex, hx⟩ := operand_sound hA env within
    have low := fit_has (w := fw) hx
    refine ⟨_, maskU tw (maskU fw x), ?_, applied_bind r name _, fit_has low⟩
    have defined : evalTrunc fw tw fl (.word x) = .word (maskU tw (maskU fw x)) := by
      have keepU : fl.nuw = true → maskU fw x = maskU tw (maskU fw x) := by
        intro flag
        have lt : (fit fw A).hi < 2 ^ tw := by simpa [guard, flag] using nuw
        exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt low.2 lt)).symm
      have keepS : fl.nsw = true → signedOf fw (maskU fw x) =
          signedOf tw (maskU tw (maskU fw x)) := by
        intro flag
        have lt : (fit fw A).hi < 2 ^ (fw - 1) ∧ (fit fw A).hi < 2 ^ (tw - 1) := by
          simpa [guard, flag] using nsw
        have f : maskU fw x < 2 ^ (fw - 1) := Nat.lt_of_le_of_lt low.2 lt.1
        have t : maskU fw x < 2 ^ (tw - 1) := Nat.lt_of_le_of_lt low.2 lt.2
        have same : maskU tw (maskU fw x) = maskU fw x :=
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [same, signed_small f, signed_small t]
      simp only [evalTrunc]
      split
      next bad =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at bad
        rcases bad with ⟨flag, ne⟩ | ⟨flag, ne⟩
        · exact absurd (keepU flag) ne
        · exact absurd (keepS flag) ne
      next => rfl
    simp [applyInstr, ex, defined]
  case freeze ty v =>
    split at h
    next undef =>
      cases h
      refine ⟨{ r.bindResult name (.word (maskU ty.bits (r.choices r.cursor))) with
        cursor := r.cursor + 1 }, maskU ty.bits (r.choices r.cursor), ?_, ?_,
        top_has (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
      · simp [applyInstr, undef, Scalar.freeze, Scalar.concrete]
      · cases name <;> exact ⟨rfl, rfl, rfl, rfl⟩
    next defined =>
      obtain ⟨x, ex, hx⟩ := operand_sound h env within
      refine ⟨{ r.bindResult name (.word x) with cursor := r.cursor + 1 }, x, ?_, ?_, hx⟩
      · simp [applyInstr, defined, ex, Scalar.freeze, Scalar.concrete]
      · cases name <;> exact ⟨rfl, rfl, rfl, rfl⟩
  case phi ty inc =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨v, from'⟩, found, hI⟩ := h
    have source : Holds (a.snap.getD a.cur) r.phiSource := by
      have snap := sound.2
      revert snap
      cases hs : a.snap <;> cases hr : r.phiRegs <;> intro snap
      · exact sound.1.congr (by simp [Rt.phiSource, hr])
      · exact snap.elim
      · exact snap.elim
      · exact snap.congr (by simp [Rt.phiSource, hr])
    obtain ⟨x, ex, hx⟩ := operand_sound (r := r.phiSource) hI source within
    refine ⟨{ r.bindResult name (.word x) with phiRegs := some r.phiSource.regs }, x,
      ?_, ?_, hx⟩
    · simp [applyInstr, found, ex]
    · cases name <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem transfer_sound {args a st b} {r : Rt} (h : transfer args r.pred a st = some b)
    (sound : Sound a r) (within : Within args r.args) :
    internal r st.body = true ∧ ∃ t, applyInstr r st.result st.body = some t ∧
      Sound b t ∧ t.pred = r.pred ∧ t.args = r.args := by
  simp only [transfer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨I, hI, rfl⟩ := h
  have kind : internal r st.body = true := by
    cases eq : st.body <;> simp [eq, value] at hI <;> rfl
  obtain ⟨t, x, run, ⟨regs, phis, pred, targs⟩, hx⟩ := value_sound st.result hI sound within
  refine ⟨kind, t, run, ⟨?_, ?_⟩, pred, targs⟩
  · dsimp only
    cases name : st.result with
    | none => exact sound.1.congr (by simpa [name, Rt.bindResult] using regs)
    | some n =>
      exact (sound.1.set hx).congr (by simpa [name, Rt.bindResult] using regs)
  · dsimp only
    rw [phis]
    cases phi : isPhi st.body
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := sound.2
      revert this
      cases a.snap <;> cases r.phiRegs <;> first | exact id | exact fun h => h.congr rfl
    · simp only [↓reduceIte]
      have := sound.2
      revert this
      cases hs : a.snap <;> cases hr : r.phiRegs <;> simp only [Option.getD] <;> intro this
      · exact sound.1.congr (by simp [Rt.phiSource, hr])
      · exact this.elim
      · exact this.elim
      · exact this.congr (by simp [Rt.phiSource, hr])

theorem transfers_sound {args a body b} {r : Rt} (h : transfers args r.pred a body = some b)
    (sound : Sound a r) (within : Within args r.args) :
    ∃ t, runInternal r body = some t ∧ Sound b t ∧ t.pred = r.pred ∧ t.args = r.args := by
  induction body generalizing a r with
  | nil =>
    cases h
    exact ⟨r, rfl, sound, rfl, rfl⟩
  | cons st rest ih =>
    simp only [transfers, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨mid, first, tail⟩ := h
    obtain ⟨kind, u, run, next, pred, uargs⟩ := transfer_sound first sound within
    obtain ⟨t, path, last, tp, ta⟩ := ih (r := u) (pred.symm ▸ tail) next (uargs.symm ▸ within)
    exact ⟨t, by simp [runInternal, kind, run, path, guard], last, tp.trans pred,
      ta.trans uargs⟩

theorem runInternal_append (r : Rt) (xs ys : List Stmt) :
    runInternal r (xs ++ ys) = (runInternal r xs).bind (fun t => runInternal t ys) := by
  induction xs generalizing r with
  | nil => rfl
  | cons st rest ih => simp [runInternal, ih, Option.bind_assoc]

/-! ### Branch narrowing -/

inductive Rel where
  | lt | le | gt | ge | eq | any

/-- The unsigned relation that holds on one side of a comparison. -/
def Rel.of : IcmpPred → Bool → Rel
  | .ult, true | .slt, true | .uge, false | .sge, false => .lt
  | .ule, true | .sle, true | .ugt, false | .sgt, false => .le
  | .ugt, true | .sgt, true | .ule, false | .sle, false => .gt
  | .uge, true | .sge, true | .ult, false | .slt, false => .ge
  | .eq, true | .ne, false => .eq
  | _, _ => .any

def Rel.narrow (X Y : Itv) : Rel → Itv
  | .lt => ⟨X.lo, min X.hi (Y.hi - 1)⟩
  | .le => ⟨X.lo, min X.hi Y.hi⟩
  | .gt => ⟨max X.lo (Y.lo + 1), X.hi⟩
  | .ge => ⟨max X.lo Y.lo, X.hi⟩
  | .eq => ⟨max X.lo Y.lo, min X.hi Y.hi⟩
  | .any => X

def signedPred : IcmpPred → Bool
  | .slt | .sle | .sgt | .sge => true
  | _ => false

def compare (pr : IcmpPred) (m x y : Nat) : Bool :=
  match pr with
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

theorem narrow_has {pr m x y X Y} (hx : X.Has x) (hy : Y.Has y)
    (sign : signedPred pr = true → x < 2 ^ (m - 1) ∧ y < 2 ^ (m - 1)) :
    ((Rel.of pr (compare pr m x y)).narrow X Y).Has x := by
  obtain ⟨xl, xh⟩ := hx
  obtain ⟨yl, yh⟩ := hy
  have signed : signedPred pr = true → signedOf m x = x ∧ signedOf m y = y :=
    fun h => ⟨signed_small (sign h).1, signed_small (sign h).2⟩
  generalize test : compare pr m x y = taken
  cases pr <;> cases taken <;> simp [signedPred] at signed <;>
    simp [compare, signed] at test <;>
    simp only [Rel.of, Rel.narrow, Itv.Has, Nat.le_min, Nat.max_le] <;> omega

/-- The narrowing implied by a comparison that is the last instruction of the
block, for the register it tests. Facts are read before the comparison binds
its result, which must not overwrite either operand. -/
def guardFact (args : List Itv) (before : AState) (last : Stmt) (cond : Val)
    (taken : Bool) : Option (String × Itv) := do
  let .icmp pr w (.reg x) y := last.body | none
  let c ← last.result
  guard (cond == .reg c && x != c && y != .reg c)
  let X ← before.cur.lookup x
  let Y ← operand before.cur args (width w) y
  guard (decide (X.hi < 2 ^ width w) && decide (Y.hi < 2 ^ width w))
  guard (!signedPred pr ||
    decide (X.hi < 2 ^ (width w - 1) ∧ Y.hi < 2 ^ (width w - 1)))
  return (x, (Rel.of pr taken).narrow X Y)

theorem val_beq {u v : Val} (h : (u == v) = true) (reg : ∃ n, v = .reg n) : u = v := by
  obtain ⟨n, rfl⟩ := reg
  cases u <;> simp [BEq.beq, instBEqVal.beq] at h ⊢
  exact h

theorem guardFact_sound {args before last cond taken fact} {r t : Rt} {cv : Nat}
    (h : guardFact args before last cond taken = some fact)
    (sound : Sound before r) (within : Within args r.args)
    (run : applyInstr r last.result last.body = some t)
    (eval : evalVal t 1 cond = some cv) (side : taken = (cv != 0)) :
    ∃ x, t.get fact.1 = some (.word x) ∧ fact.2.Has x := by
  obtain ⟨name, body⟩ := last
  simp only [guardFact] at h
  split at h
  case h_2 => contradiction
  next _ pr w x y =>
    dsimp only at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, _, shape, X, hX, Y, hY, _, fits, _, sign, rfl⟩ := h
    subst name
    have shape : (cond == Val.reg c) = true ∧ x ≠ c ∧ (y == Val.reg c) = false := by
      simpa [guard, and_assoc, bne] using shape
    obtain ⟨isCond, ne, other⟩ := shape
    have hcond : cond = .reg c := val_beq isCond ⟨c, rfl⟩
    have fits : X.hi < 2 ^ width w ∧ Y.hi < 2 ^ width w := by
      simpa [guard] using fits
    have env := sound.1
    obtain ⟨vx, gx, hx⟩ := env x X hX
    obtain ⟨vy, ey, hy⟩ := operand_sound hY env within
    have xm : vx < 2 ^ width w := Nat.lt_of_le_of_lt hx.2 fits.1
    have ym : vy < 2 ^ width w := Nat.lt_of_le_of_lt hy.2 fits.2
    have ex : evalScalar r (width w) (.reg x) = some (.word vx) := gx
    have step : applyInstr r (some c) (.icmp pr w (.reg x) y) =
        some (r.set c (.word (if compare pr (width w) vx vy then 1 else 0))) := by
      simp only [width] at ex ey xm ym ⊢
      simp only [applyInstr, ex, ey, Option.bind_eq_bind, Option.bind_some, maskU,
        Nat.mod_eq_of_lt xm, Nat.mod_eq_of_lt ym, Option.pure_def, Rt.bindResult]
      cases pr <;> rfl
    rw [step] at run
    cases run
    have truth : taken = compare pr (width w) vx vy := by
      rw [hcond] at eval
      simp only [evalVal, evalScalar, Loop.get_set_self, Option.bind_some, Scalar.concrete,
        Option.some.injEq] at eval
      subst cv
      cases test : compare pr (width w) vx vy <;> simpa [test] using side
    refine ⟨vx, by rw [Loop.get_set_ne _ _ ne]; exact gx, ?_⟩
    rw [truth]
    refine narrow_has hx hy fun signed => ?_
    have small : X.hi < 2 ^ (width w - 1) ∧ Y.hi < 2 ^ (width w - 1) := by
      simpa [guard, signed] using sign
    exact ⟨Nat.lt_of_le_of_lt hx.2 small.1, Nat.lt_of_le_of_lt hy.2 small.2⟩

/-! ### Certificates -/

abbrev Cert := List ((String × String) × Env)

def entails (E F : Env) : Bool :=
  F.all fun p => match E.lookup p.1 with
    | some I => decide (p.2.lo ≤ I.lo ∧ I.hi ≤ p.2.hi)
    | none => false

theorem entails_sound {E F r} (h : entails E F = true) (env : Holds E r) : Holds F r := by
  intro n J look
  have ok := List.all_eq_true.mp h (n, J) (mem_of_lookup look)
  dsimp only at ok
  split at ok
  next I found =>
    obtain ⟨x, get, lo, hi⟩ := env n I found
    have sub : J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by simpa using ok
    exact ⟨x, get, Nat.le_trans sub.1 lo, Nat.le_trans hi sub.2⟩
  next => contradiction

/-- The facts before and after the last instruction. -/
def blockStates (args : List Itv) (pred : String) (E : Env) (blk : Block) :
    Option (AState × AState) := do
  let before ← transfers args pred ⟨E, none⟩ blk.body.dropLast
  let after ← transfers args pred before blk.body.getLast?.toList
  return (before, after)

def onEdge (args : List Itv) (before after : AState) (blk : Block) (cond : Val)
    (taken : Bool) : Env :=
  match blk.body.getLast?.bind (guardFact args before · cond taken) with
  | some fact => fact :: after.cur
  | none => after.cur

/-- Outgoing edges with their facts, or `none` for a terminator that may fail. -/
def edges (ret : Ty) (args : List Itv) (before after : AState) (blk : Block) :
    Option (List (String × Env)) :=
  match blk.term with
  | .ret none => some []
  | .ret (some v) => (operand after.cur args ret.bits v).map fun _ => []
  | .br t => some [(t, after.cur)]
  | .cbr c t e => (operand after.cur args 1 c).map fun _ =>
      [(t, onEdge args before after blk c true), (e, onEdge args before after blk c false)]
  | .switch v d cs => (operand after.cur args 64 v).map fun _ =>
      (d, after.cur) :: cs.map fun k => (k.target, after.cur)
  | .callbr .. | .unreachable => none

def checkEntry (f : Fn) (args : List Itv) (cert : Cert) (pred label : String) (E : Env) : Bool :=
  match f.blocks.find? (fun b => b.label == label) with
  | none => false
  | some blk =>
    match blockStates args pred E blk with
    | none => false
    | some (before, after) =>
      match edges f.ret args before after blk with
      | none => false
      | some out => out.all fun e => match cert.lookup (blk.label, e.1) with
          | some F => entails e.2 F
          | none => false

def initial (f : Fn) (args : List Itv) : Env :=
  (f.params.zip args).map fun p => (p.1.1, p.2)

def check (f : Fn) (args : List Itv) (cert : Cert) : Bool :=
  (match cert.lookup ("", "entry") with
    | some E => entails (initial f args) E
    | none => false) &&
  cert.all fun p => checkEntry f args cert p.1.1 p.1.2 p.2

/-- The invariant of a dynamic block entry under an accepted certificate. -/
def Inv (args : List Itv) (cert : Cert) (label : String) (r : Rt) : Prop :=
  ∃ E, cert.lookup (r.pred, label) = some E ∧ Holds E r ∧ Within args r.args ∧
    r.phiRegs = none

/-- An accepted block visit succeeds: it either returns a defined value or
moves to a block satisfying its invariant. -/
theorem visit_sound {f args cert label r} (ok : check f args cert = true)
    (inv : Inv args cert label r) :
    (∃ frame x, Loop.visit f label r = some (.exit frame (.word x))) ∨
      ∃ dest t, Loop.visit f label r = some (.goto dest t) ∧ Inv args cert dest t := by
  obtain ⟨E, found, env, within, fresh⟩ := inv
  have entry : checkEntry f args cert r.pred label E = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (mem_of_lookup found)
  unfold checkEntry at entry
  split at entry
  · contradiction
  next blk hblk =>
  split at entry
  · contradiction
  next before after states =>
  split at entry
  · contradiction
  next out hout =>
  simp only [blockStates, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at states
  obtain ⟨b0, first, a0, second, rfl, rfl⟩ := states
  have start : Sound ⟨E, none⟩ r := ⟨env, by simp [fresh]⟩
  obtain ⟨u, run1, sound1, upred, uargs⟩ := transfers_sound first start within
  obtain ⟨t, run2, sound2, tpred, targs⟩ :=
    transfers_sound (r := u) (upred.symm ▸ second) sound1 (uargs.symm ▸ within)
  have whole : blk.body.dropLast ++ blk.body.getLast?.toList = blk.body := by
    rcases List.eq_nil_or_concat blk.body with h | ⟨init, last, h⟩ <;> simp [h]
  have run : runInternal r blk.body = some t := by
    rw [← whole, runInternal_append, run1]
    exact run2
  have twithin : Within args t.args := by rw [targs, uargs]; exact within
  have label' : blk.label = label := by simpa using List.find?_some hblk
  have step : ∀ dest F, (dest, F) ∈ out → Holds F t →
      Inv args cert dest (t.arrive blk.label) := by
    intro dest F mem holds
    have edge := List.all_eq_true.mp entry _ mem
    dsimp only at edge
    split at edge
    next G look =>
      exact ⟨G, look, (entails_sound edge holds).congr rfl, twithin, rfl⟩
    next => contradiction
  have visit : localTerm blk.term = true → Loop.visit f label r =
      (finish t f.ret blk.term).map fun
        | .done x => .exit ⟨f, { blk with body := [] }, t⟩ x
        | .jump dest => .goto dest (t.arrive blk.label) :=
    fun local' => Loop.visit_body hblk local' run
  -- Every side of a conditional branch satisfies its narrowed facts.
  have narrowed : ∀ c cv, evalVal t 1 c = some cv →
      Holds (onEdge args b0 a0 blk c (cv != 0)) t := by
    intro c cv eval
    unfold onEdge
    split
    next fact h =>
      obtain ⟨last, hlast, hfact⟩ := Option.bind_eq_some_iff.mp h
      have run2' := run2
      have sound1' := sound1
      simp only [hlast, Option.toList, runInternal, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at run2'
      obtain ⟨_, _, v, applied, rfl⟩ := run2'
      obtain ⟨x, get, has⟩ := guardFact_sound hfact sound1' (uargs.symm ▸ within) applied
        eval rfl
      exact sound2.1.cons get has
    next => exact sound2.1
  unfold edges at hout
  split at hout
  next term =>
    refine .inl ⟨⟨f, { blk with body := [] }, t⟩, 0, ?_⟩
    rw [visit (by rw [term]; rfl), term]
    rfl
  next v term =>
    obtain ⟨V, hV, -⟩ := Option.map_eq_some_iff.mp hout
    obtain ⟨x, ex, -⟩ := operand_sound hV sound2.1 twithin
    refine .inl ⟨⟨f, { blk with body := [] }, t⟩, x, ?_⟩
    rw [visit (by rw [term]; rfl), term]
    simp [finish, ex]
  next dest term =>
    cases hout
    refine .inr ⟨dest, t.arrive blk.label, ?_, step dest _ List.mem_cons_self sound2.1⟩
    rw [visit (by rw [term]; rfl), term]
    rfl
  next c yes no term =>
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hout
    obtain ⟨cv, ec, -⟩ := operand_sound hC sound2.1 twithin
    have eval : evalVal t 1 c = some cv := by simp [evalVal, ec, Scalar.concrete]
    refine .inr ⟨if cv != 0 then yes else no, t.arrive blk.label, ?_, ?_⟩
    · rw [visit (by rw [term]; rfl), term]
      simp [finish, eval]
    · have holds := narrowed c cv eval
      cases side : cv != 0 <;> rw [side] at holds
      · exact step no _ (List.mem_cons_of_mem _ List.mem_cons_self) holds
      · exact step yes _ List.mem_cons_self holds
  next v d cs term =>
    obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.mp hout
    obtain ⟨x, ex, -⟩ := operand_sound hV sound2.1 twithin
    refine .inr ⟨((cs.find? fun k => mask 64 k.value == x).map Case.target).getD d,
      t.arrive blk.label, ?_, step _ a0.cur ?_ sound2.1⟩
    · rw [visit (by rw [term]; rfl), term]
      simp [finish, evalVal, ex, Scalar.concrete]
    · cases hit : cs.find? fun k => mask 64 k.value == x with
      | none => exact List.mem_cons_self
      | some k =>
        exact List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨k, List.mem_of_find?_eq_some hit, rfl⟩)
  all_goals contradiction

theorem entry_inv {f args cert} {words : List Word} (ok : check f args cert = true)
    (within : Within args words) (r : Rt) :
    Inv args cert "entry" (entryState f words r) := by
  have first := (Bool.and_eq_true_iff.mp ok).1
  split at first
  next E found =>
    refine ⟨E, found, entails_sound first ?_, within, rfl⟩
    intro n J found
    -- Both lists resolve a parameter name to its first occurrence.
    have lookup : ∀ (ps : List (String × Ty)) (as : List Itv) (ws : List Word),
        Within as ws → ∀ J, ((ps.zip as).map fun p => (p.1.1, p.2)).lookup n = some J →
        ∃ x, (((ps.zip ws).map fun p => (p.1.1, Scalar.word p.2)).find?
          fun q => q.1 == n).map Prod.snd = some (.word x) ∧ J.Has x := by
      intro ps
      induction ps with
      | nil => intro as ws _ J h; simp at h
      | cons p ps ih =>
        intro as ws hw J h
        cases as with
        | nil => simp at h
        | cons A as =>
          obtain ⟨x, hx, has⟩ := hw 0 A rfl
          cases ws with
          | nil => simp at hx
          | cons w ws =>
            have eq : w = x := by simpa using hx
            subst x
            simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons] at h
            by_cases same : n = p.1
            · subst same
              simp at h
              subst J
              exact ⟨w, by simp, has⟩
            · have no : (n == p.1) = false := by simpa using same
              have no' : (p.1 == n) = false := by simpa using Ne.symm same
              rw [no] at h
              obtain ⟨y, hy, hJ⟩ := ih as ws (fun i K hk => by
                simpa using hw (i + 1) K (by simpa using hk)) J h
              exact ⟨y, by simpa [List.find?_cons, no'] using hy, hJ⟩
    exact lookup f.params args words within J found
  next => contradiction

/-! ### Whole executions -/

variable {f : Fn} {args : List Itv} {cert : Cert} {label dest : String} {r t : Rt}

theorem reaches_inv (ok : check f args cert = true) (path : Loop.Reaches f label r dest t)
    (inv : Inv args cert label r) : Inv args cert dest t := by
  have edge : ∀ {a x b y}, Loop.visit f a x = some (.goto b y) → Inv args cert a x →
      Inv args cert b y := by
    intro a x b y h inv
    rcases visit_sound ok inv with ⟨_, _, exit⟩ | ⟨_, _, goto, next⟩
    · simp [exit] at h
    · rw [goto] at h
      cases h
      exact next
  induction path with
  | edge h => exact edge h inv
  | step h _ ih => exact ih (edge h inv)

/-- No block reached from the entry can fail, however many back edges were
taken to get there. -/
theorem never_stuck {words : List Word} (ok : check f args cert = true)
    (within : Within args words) (r : Rt) :
    (Loop.visit f "entry" (entryState f words r)).isSome = true ∧
      ∀ dest t, Loop.Reaches f "entry" (entryState f words r) dest t →
        (Loop.visit f dest t).isSome = true := by
  have live : ∀ label s, Inv args cert label s → (Loop.visit f label s).isSome = true := by
    intro label s inv
    rcases visit_sound ok inv with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> simp [h]
  have first := entry_inv ok within r
  exact ⟨live _ _ first, fun _ _ path => live _ _ (reaches_inv ok path first)⟩

/-- Every completed replay returns a defined value, whatever its budget. -/
theorem returns_defined {words : List Word} {fuel : Nat} {frame : Frame} {v : Scalar}
    (ok : check f args cert = true) (within : Within args words) (r : Rt)
    (run : runLocalFrame f fuel (entryState f words r) = some (frame, v)) :
    ∃ x, v = .word x := by
  refine Loop.partial_sound (post := fun _ v => ∃ x, v = .word x)
    (Inv := Inv args cert) ?_ ?_ (entry_inv ok within r) run
  · intro label s frame v inv h
    rcases visit_sound ok inv with ⟨_, x, exit⟩ | ⟨_, _, goto, _⟩
    · rw [exit] at h
      cases h
      exact ⟨x, rfl⟩
    · simp [goto] at h
  · intro label s dest t inv h
    exact reaches_inv ok (.edge h) inv

open Solver.Core Solver.Machine Effect.Hardware in
/-- One block edge is executable by the hardware machine. -/
theorem edge_steps {p : Platform} {d : DeviceSpec} (b : Binding) (c : CpuId)
    (s : System p d) {blk next : Block}
    (edge : Loop.visit f label r = some (.goto dest t))
    (found : f.blocks.find? (fun k => k.label == label) = some blk)
    (target : f.blocks.find? (fun k => k.label == dest) = some next)
    (pc : (s.cpus c).control = .running ⟨f, blk, r⟩) :
    ∃ n, Steps (Hardware.machine p d b) s (List.replicate n .tau)
      (setControl (p := DMA.platform p d) s c (.running ⟨f, next, t⟩)) := by
  simp only [Loop.visit, found, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff] at edge
  obtain ⟨_, supported, u, run, out, term, result⟩ := edge
  have local' : localTerm blk.term = true := by
    cases h : localTerm blk.term
    · simp [guard, h, failure] at supported
    · rfl
  cases out with
  | done => simp at result
  | jump d' =>
    simp only [Option.pure_def, Option.some.injEq, Loop.Visit.goto.injEq] at result
    obtain ⟨rfl, rfl⟩ := result
    let last : Frame := ⟨f, { blk with body := [] }, u⟩
    let stop := setControl (p := DMA.platform p d) s c (.running last)
    have body : Steps (Hardware.machine p d b) s (List.replicate blk.body.length .tau) stop :=
      internal_steps b s c ⟨f, blk, r⟩ blk.body [] (by simpa [resume] using pc) run
    have stopped : (stop.cpus c).control = .running last := by simp [stop, setControl]
    have ready : Ready (p := p) (d := d) b stop c := by
      simp [Ready, stopped, Hardware.operand, last]
    have jump : Interleave p d b stop .tau
        (setControl (p := DMA.platform p d) stop c
          (.running ⟨f, next, u.arrive blk.label⟩)) :=
      .cpu c ready (.tau _ last _ stopped (by simp [Effect.next, last, local', term, target]))
    have same : setControl (p := DMA.platform p d) stop c
        (.running ⟨f, next, u.arrive blk.label⟩) =
        setControl (p := DMA.platform p d) s c (.running ⟨f, next, u.arrive blk.label⟩) := by
      simp only [stop, setControl]
      congr 1
      funext k
      by_cases h : k = c <;> simp [h]
    refine ⟨blk.body.length + 1, ?_⟩
    rw [List.replicate_succ', ← same]
    exact body.trans (.single jump)

/-! ### Proposing a certificate

Nothing below is trusted: `certify` accepts only what `check` accepts. -/

/-- Constants of the function and width limits, where widening may stop. -/
def thresholds (f : Fn) (args : List Itv) : List Nat :=
  let constant : Val → List Nat
    | .int _ v => [v.toNat - 1, v.toNat, v.toNat + 1]
    | _ => []
  let constants := f.blocks.flatMap fun b => b.body.flatMap fun st =>
    match st.body with
    | .icmp _ _ x y => constant x ++ constant y
    | .binop _ _ _ x y => constant x ++ constant y
    | _ => []
  -- A strict loop test bounds the counter one below its limit.
  constants ++ (args.flatMap fun I => [I.hi - 1, I.hi]) ++
    [1, 7, 8, 15, 16, 31, 32, 63, 64].flatMap fun k => [2 ^ (k - 1) - 1, 2 ^ k - 1]

def dedup (E : Env) : Env :=
  (E.map Prod.fst).eraseDups.filterMap fun n => (E.lookup n).map (n, ·)

/-- Join the facts of two predecessors. After `widen`, a growing bound jumps
to the next threshold so that counting loops stabilize. -/
def join (stops : List Nat) (widen : Bool) (old new : Env) : Env :=
  old.filterMap fun (n, I) => (new.lookup n).map fun J =>
    let lo := if J.lo < I.lo then (if widen then 0 else J.lo) else I.lo
    let hi := if I.hi < J.hi then
        (if widen then
          (stops.filter (J.hi ≤ ·)).foldl min (2 ^ 64 - 1) |> max J.hi
        else J.hi)
      else I.hi
    (n, ⟨lo, hi⟩)

def successors (f : Fn) (args : List Itv) (pred label : String) (E : Env) :
    List ((String × String) × Env) :=
  match f.blocks.find? (fun b => b.label == label) with
  | none => []
  | some blk =>
    match blockStates args pred E blk with
    | none => []
    | some (before, after) =>
      match edges f.ret args before after blk with
      | none => []
      | some out => out.map fun e => ((blk.label, e.1), dedup e.2)

def absorb (stops : List Nat) (widen : Bool) (cert : Cert)
    (edge : (String × String) × Env) : Cert :=
  match cert.lookup edge.1 with
  | none => cert ++ [edge]
  | some old => cert.map fun p =>
      if p.1 == edge.1 then (p.1, join stops widen old edge.2) else p

def iterate (f : Fn) (args : List Itv) (stops : List Nat) : Nat → Nat → Cert → Cert
  | 0, _, cert => cert
  | fuel + 1, round, cert =>
    let next := (cert.flatMap fun p => successors f args p.1.1 p.1.2 p.2).foldl
      (absorb stops (decide (3 ≤ round))) cert
    if next == cert then cert else iterate f args stops fuel (round + 1) next

def infer (f : Fn) (args : List Itv) (rounds : Nat := 64) : Cert :=
  iterate f args (thresholds f args) rounds 0 [(("", "entry"), dedup (initial f args))]

def certify (f : Fn) (args : List Itv) : Bool := check f args (infer f args)

/-- No assumption on the arguments beyond their declared widths. -/
def anyArgs (f : Fn) : List Itv := f.params.map fun p => top p.2.bits

/-- The automatic analysis is sound for every argument in range. -/
theorem certify_sound {words : List Word} (ok : certify f args = true)
    (within : Within args words) (r : Rt) :
    ((Loop.visit f "entry" (entryState f words r)).isSome = true ∧
      ∀ dest t, Loop.Reaches f "entry" (entryState f words r) dest t →
        (Loop.visit f dest t).isSome = true) ∧
    ∀ fuel frame v, runLocalFrame f fuel (entryState f words r) = some (frame, v) →
      ∃ x, v = .word x :=
  ⟨never_stuck ok within r, fun _ _ _ run => returns_defined ok within r run⟩

end Klean.Llvm.Range
