import Solver.CallGraph.SccSummary
import Solver.Llvm.Address
import Solver.EndToEnd.SSA
import Solver.EndToEnd.Dispatch
import Solver.EndToEnd.DefinedStores
import Solver.EndToEnd.ReadOnly
import Solver.EndToEnd.AccessOrder

/-! Sparse forward replay for selectors and memory effects on the emitted SSA machine.
A missing edge is bottom. A missing register can be absent or poison.
Arguments are arbitrary words, even when their declared widths are narrow. -/
namespace Klean.Llvm.Reduced
open Solver.Core Solver.Machine Solver.EndToEnd Effect

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq

def Span.has (s : Span) (x : Word) : Prop := s.lo ≤ x ∧ x ≤ s.hi

def Span.meet (a b : Span) : Span := ⟨max a.lo b.lo, min a.hi b.hi⟩

/-- A mask specifies required and possible one bits. Signed ranges are
interpreted at their own width. Addresses use the evaluator's packed base
and byte displacement, without assuming allocation or access rights. -/
inductive Constraint where
  | bits (must may : Word)
  | signed (width : Nat) (lo hi : Int)
  | addr (base : Nat) (offset : Span)

def Constraint.has (x : Word) : Constraint → Prop
  | .bits must may => x &&& must = must ∧ x &&& may = x
  | .signed w l h => x < 2^w ∧ l ≤ signedOf w x ∧ signedOf w x ≤ h
  | .addr b o => blockOf x = b ∧ o.has (ofsOf x)

def Constraint.bounds : Constraint → Span
  | .bits must may => ⟨must, may⟩
  | .signed w l h =>
    let modulus := (2^w : Nat)
    if l ≥ 0 then ⟨l.toNat, h.toNat⟩
    else if h < 0 then ⟨(modulus + l).toNat, (modulus + h).toNat⟩
    else ⟨0, modulus - 1⟩
  | .addr b o => ⟨ptrOf b o.lo, ptrOf b o.hi⟩

theorem Constraint.bounds_sound {x : Word} {c : Constraint} (h : c.has x) :
    c.bounds.has x := by
  cases c with
  | bits a b =>
    exact ⟨h.1 ▸ (Nat.and_le_left (n := x) (m := a)),
      h.2 ▸ (Nat.and_le_right (n := x) (m := b))⟩
  | addr b o =>
    simp only [has, blockOf, ofsOf, Span.has] at h
    simp only [bounds, ptrOf, Span.has, ← h.1, Nat.mul_comm _ (2^64)]
    have := Nat.mod_add_div x (2^64)
    simp only [Word] at *; omega
  | signed w l u =>
    simp only [has, signedOf, show (2^w : Int) = ↑(2^w : Nat) by simp] at h
    simp only [bounds, Span.has]
    split at h <;> split <;> try split
    all_goals simp only [Word] at * <;> omega

structure Product where
  unsigned : Span
  constraints : List Constraint

def Product.has (a : Product) (x : Word) :=
  a.unsigned.has x ∧ ∀ c ∈ a.constraints, c.has x

/-- Exchange facts without dropping the original masks or provenance. -/
def reduce (a : Product) : Product :=
  { a with unsigned := a.constraints.foldl (fun s c => s.meet c.bounds) a.unsigned }

theorem reduce_exact (a : Product) (x : Word) : (reduce a).has x ↔ a.has x := by
  have intersect (cs : List Constraint) (s : Span) (ok : ∀ c ∈ cs, c.has x) :
      (cs.foldl (fun s c => s.meet c.bounds) s).has x ↔ s.has x := by
    induction cs generalizing s with
    | nil => rfl
    | cons c cs ih =>
      rw [List.foldl_cons, ih _ (fun k hk => ok k (by simp [hk]))]
      have h := Constraint.bounds_sound (ok c (by simp))
      simp only [Span.has, Span.meet] at *
      simp only [Nat.max_le, Nat.le_min, h.1, h.2, and_true]
  exact ⟨fun h => ⟨(intersect _ _ h.2).mp h.1, h.2⟩,
    fun h => ⟨(intersect _ _ h.2).mpr h.1, h.2⟩⟩

/-- Top among defined words has no finite upper bound. -/
abbrev Bound := Option Span
abbrev Value := Option Bound
abbrev Env := List (String × Bound)

def fit (x : Word) : Bound → Prop
  | none => True
  | some s => s.has x

def satisfies (actual : Option Scalar) : Value → Prop
  | none => True
  | some b => ∃ x, actual = some (.word x) ∧ fit x b

def lookup (e : Env) (n : String) : Value :=
  ((e.find? fun p => p.1 == n).map Prod.snd)

def Holds (r : Rt) (e : Env) := ∀ n, satisfies (r.get n) (lookup e n)

def exactWord (x : Word) : Value := some (some ⟨x, x⟩)

def read (e : Env) (w : Nat) : Val → Value
  | .reg n => lookup e n
  | .int _ i => exactWord (mask w i)
  | .null => some (some (reduce ⟨⟨0, 2^64-1⟩, [.addr 0 ⟨0,0⟩]⟩).unsigned)
  | .glob _ => some none
  | _ => none

variable {r t : Rt} {e : Env} {v : Val} {w x y : Nat}

theorem read_sound (h : Holds r e) (w : Nat) (v : Val) :
    satisfies (evalScalar r w v) (read e w v) := by
  cases v <;> first | exact h _ | trivial | exact ⟨_, rfl, trivial⟩ | exact ⟨_, rfl, Nat.le_refl _, Nat.le_refl _⟩

def clip (w : Nat) (b : Bound) : Span :=
  match b with
  | some s => if s.hi < 2^w then s else ⟨0, 2^w-1⟩
  | none => ⟨0, 2^w-1⟩

theorem clip_sound {b : Bound} (h : fit x b) (m : Nat) :
    (clip m b).has (maskU m x) := by
  have := Nat.mod_lt x (Nat.pow_pos (n := m) (by decide : 0 < 2))
  unfold maskU
  cases b with
  | none => simp only [clip, Span.has]; exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt this⟩
  | some s =>
    simp only [fit, Span.has] at h
    simp only [clip]
    split
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.2 (by assumption))]
      exact h
    · simp only [Span.has]; exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt this⟩

/-- A single sign half gives an ordered signed interval. -/
def signedSpan (m : Nat) (s : Span) : Int × Int :=
  if s.hi < 2^(m-1) then (s.lo, s.hi)
  else if 2^(m-1) ≤ s.lo then (signedOf m s.lo, signedOf m s.hi)
  else (-(2^m : Int), (2^m : Int))

theorem signedSpan_sound {s : Span} (h : s.has x) (lt : x < 2^w) :
    (signedSpan w s).1 ≤ signedOf w x ∧ signedOf w x ≤ (signedSpan w s).2 := by
  simp only [Span.has, Word] at h
  simp only [signedSpan, signedOf, Word, show (2^w : Int) = ↑(2^w : Nat) by simp]
  repeat' first | split | omega

def checkedAdd (fl : Flags) (m : Nat) (a b : Span) : Bool :=
  let p := signedSpan m a
  let q := signedSpan m b
  decide (a.hi + b.hi < 2^m) && (!fl.nsw ||
    decide (-(2^(m-1) : Int) ≤ p.1 + q.1 ∧ p.2 + q.2 < 2^(m-1)))

def shiftOK (op : BinOp) (fl : Flags) (m : Nat) (b : Span) : Bool :=
  decide (b.hi < m) && match op with
    | .shl => !fl.nsw && !fl.nuw
    | .lshr | .ashr => !fl.exact
    | _ => false

/-- Endpoint tests are performed on the masked operands. A signed quotient
or remainder must also exclude the minimum divided by minus one. -/
def rangeOK (op : BinOp) (fl : Flags) (m : Nat) (a b : Span) : Bool :=
  let p := signedSpan m a
  let q := signedSpan m b
  let sign : Nat := 2^(m-1)
  match op with
  | .udiv | .urem => decide (0 < b.lo) && (op == .urem || !fl.exact)
  | .sdiv | .srem =>
    (op == .srem || !fl.exact) && decide ((0 < q.1 ∨ q.2 < 0) ∧
      (q.2 < -1 ∨ -1 < q.1 ∨ -(sign : Int) < p.1))
  | .sub => (!fl.nuw || decide (b.hi ≤ a.lo)) && (!fl.nsw ||
    decide (-(sign : Int) ≤ p.1 - q.2 ∧ p.2 - q.1 < sign))
  | .add => !fl.nuw && decide (-(sign : Int) ≤ p.1 + q.1 ∧ p.2 + q.2 < sign)
  | .mul => decide (a.hi * b.hi < 2^m) && (!fl.nsw ||
    decide (a.hi < sign ∧ b.hi < sign ∧ a.hi * b.hi < sign))
  | .shl => decide (b.hi < m) && decide (a.hi * 2^b.hi < 2^m) &&
    (!fl.nsw || decide (a.hi < sign ∧ a.hi * 2^b.hi < sign))
  | _ => false

theorem range_sound {op : BinOp} {fl : Flags} {a b : Span}
    (hx : a.has (maskU w x)) (hy : b.has (maskU w y))
    (ok : rangeOK op fl w a b = true) : evalBinop op fl w x y ≠ none := by
  have sx := signedSpan_sound hx (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have sy := signedSpan_sound hy (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  simp only [Span.has, maskU, Word] at hx hy sx sy
  cases op <;> simp [rangeOK] at ok
  case udiv =>
    have nz : y % 2^w ≠ 0 := by omega
    simp [evalBinop, nz, ok.2.resolve_left (by decide)]
  case urem =>
    have nz : y % 2^w ≠ 0 := by omega
    simp [evalBinop, nz]
  case sdiv =>
    have nz : signedOf w (y % 2^w) ≠ 0 := by omega
    have no : ¬(signedOf w (x % 2^w) = -(2^(w-1) : Int) ∧
        signedOf w (y % 2^w) = -1) := by omega
    simp [evalBinop, nz, no, ok.1.resolve_left (by decide)]
  case srem =>
    have nz : signedOf w (y % 2^w) ≠ 0 := by omega
    have no : ¬(signedOf w (x % 2^w) = -(2^(w-1) : Int) ∧
        signedOf w (y % 2^w) = -1) := by omega
    simp [evalBinop, nz, no]
  case add =>
    simp [evalBinop, ok.1]
    omega
  case sub =>
    cases sw : fl.nsw <;> cases uw : fl.nuw <;> simp [sw, uw, evalBinop] at ok ⊢ <;> omega
  case mul =>
    have upper := Nat.mul_le_mul hx.2 hy.2
    have fit := Nat.lt_of_le_of_lt upper ok.1
    cases sw : fl.nsw
    · simp [evalBinop, sw, fit]
    have bounds := ok.2.resolve_left (by simp [sw])
    have ax := Nat.lt_of_le_of_lt hx.2 bounds.1
    have by' := Nat.lt_of_le_of_lt hy.2 bounds.2.1
    have lim := Nat.lt_of_le_of_lt upper bounds.2.2
    have hi := Int.ofNat_lt.mpr lim
    have low := Int.natCast_nonneg ((x % 2^w) * (y % 2^w))
    simp at low hi
    simp [evalBinop, sw, fit, signedOf, ax, by']
    omega
  case shl =>
    have small := Nat.lt_of_le_of_lt hy.2 ok.1.1
    have upper := Nat.mul_le_mul hx.2 (Nat.pow_le_pow_right (by decide : 0 < 2) hy.2)
    have fit := Nat.lt_of_le_of_lt upper ok.1.2
    cases sw : fl.nsw
    · simp [evalBinop, sw, Nat.not_le_of_lt fit, Nat.not_le_of_lt small]
    have bounds := ok.2.resolve_left (by simp [sw])
    have ax := Nat.lt_of_le_of_lt hx.2 bounds.1
    have lim := Nat.lt_of_le_of_lt upper bounds.2
    have hi := Int.ofNat_lt.mpr lim
    have low := Int.natCast_nonneg ((x % 2^w) * 2^(y % 2^w))
    simp at low hi
    simp [evalBinop, sw, Nat.not_le_of_lt fit, Nat.not_le_of_lt small, signedOf, ax]
    omega

/-- Above the highest differing bit the whole interval shares a prefix.
Below it an interior value can set bits absent from both endpoints. -/
def Span.mayOnes (s : Span) : Nat :=
  if s.lo = s.hi then s.lo
  else s.lo ||| (2 ^ ((s.lo ^^^ s.hi).log2 + 1) - 1)

theorem Span.mayOnes_sound {s : Span} (hx : s.has x) : x &&& s.mayOnes = x := by
  unfold mayOnes
  split
  · rename_i eq
    have same : x = s.lo := Nat.le_antisymm (Nat.le_trans hx.2 (Nat.le_of_eq eq.symm)) hx.1
    simp [same]
  let k := (s.lo ^^^ s.hi).log2 + 1
  change x &&& (s.lo ||| (2^k - 1)) = x
  have ends : s.hi >>> k = s.lo >>> k := by
    have h := Nat.shiftRight_eq_zero (s.lo ^^^ s.hi) k Nat.lt_log2_self
    rw [Nat.shiftRight_xor_distrib] at h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using
      congrArg (fun z => s.lo >>> k ^^^ z) h
  have shared : x >>> k = s.lo >>> k := by
    simp only [Nat.shiftRight_eq_div_pow] at ends ⊢
    exact Nat.le_antisymm (Nat.le_trans (Nat.div_le_div_right hx.2) (Nat.le_of_eq ends))
      (Nat.div_le_div_right hx.1)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < k
  · simp [low]
  · have bit := congrArg (fun n : Nat => n.testBit (i - k)) shared
    simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le (Nat.le_of_not_lt low)] at bit
    simp [bit, low]

theorem Span.disjoint {a b : Span} (hx : a.has x) (hy : b.has y)
    (h : a.mayOnes &&& b.mayOnes = 0) : x &&& y = 0 := by
  rw [← mayOnes_sound hx, ← mayOnes_sound hy, Nat.and_comm y, Nat.and_assoc,
    ← Nat.and_assoc a.mayOnes, h]
  simp

def binary (op : BinOp) (fl : Flags) (m : Nat) (a b : Span) : Value :=
  if op == .and && b.lo == b.hi then
    some (some (reduce ⟨⟨0, a.hi⟩, [.bits 0 b.hi]⟩).unsigned)
  else if op == .add && checkedAdd fl m a b then
    some (some ⟨a.lo + b.lo, a.hi + b.hi⟩)
  else if op == .or && decide (a.mayOnes &&& b.mayOnes = 0 ∧ a.hi + b.hi < 2^m) then
    some (some ⟨a.lo + b.lo, a.hi + b.hi⟩)
  else if opSafeWide op fl m || shiftOK op fl m b || rangeOK op fl m a b then some none
  else none

private theorem shift_sound {op : BinOp} {fl : Flags} {b : Span}
    (hy : b.has (maskU w y)) (ok : shiftOK op fl w b = true) (x : Nat) :
    evalBinop op fl w x y ≠ none := by
  have lt : y % 2^w < w :=
    Nat.lt_of_le_of_lt hy.2 (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)
  cases op <;> simp [shiftOK] at ok
  all_goals simp [evalBinop, Nat.not_le_of_lt lt, ok]

theorem binary_sound (op : BinOp) (fl : Flags) (w x y : Nat) {a b : Span}
    (hx : a.has (maskU w x)) (hy : b.has (maskU w y)) :
    satisfies (evalBinary op fl w (.word x) (.word y)) (binary op fl w a b) := by
  unfold binary
  split
  · rename_i ok
    have eq : op = .and := by
      have h := (Bool.and_eq_true_iff.mp ok).1
      cases op <;> first | rfl | contradiction
    subst op
    have same : b.lo = b.hi := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
    have ey : maskU w y = b.hi := Nat.le_antisymm hy.2 (same ▸ hy.1)
    refine ⟨maskU w x &&& maskU w y, by simp [evalBinary, deferred, evalBinop, maskU], ?_⟩
    apply ((reduce_exact _ _).mpr ?_).1
    refine ⟨⟨Nat.zero_le _, Nat.le_trans Nat.and_le_left hx.2⟩, ?_⟩
    simp [Constraint.has, ey, Nat.and_assoc]
  split
  · rename_i ok
    have eq : op = .add := by
      have h := (Bool.and_eq_true_iff.mp ok).1
      cases op <;> first | rfl | contradiction
    subst op
    have chk := (Bool.and_eq_true_iff.mp ok).2
    simp only [checkedAdd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at chk
    have lt := Nat.lt_of_le_of_lt (Nat.add_le_add hx.2 hy.2) chk.1
    have sx := signedSpan_sound hx (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    have sy := signedSpan_sound hy (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    have safe : fl.nsw = true → -(2^(w-1) : Int) ≤ signedOf w (maskU w x) +
        signedOf w (maskU w y) ∧ signedOf w (maskU w x) + signedOf w (maskU w y) ≤
        (2^(w-1) : Int) - 1 := by
      intro hs
      have := chk.2.resolve_left (by simp [hs])
      omega
    refine ⟨maskU w x + maskU w y, ?_, Nat.add_le_add hx.1 hy.1, Nat.add_le_add hx.2 hy.2⟩
    unfold maskU at lt safe ⊢
    cases hs : fl.nsw <;> simp [evalBinary, deferred, evalBinop, lt, hs, maskU,
      Nat.mod_eq_of_lt lt, safe]
  split
  · rename_i ok
    have eq : op = .or := by
      have h := (Bool.and_eq_true_iff.mp ok).1
      cases op <;> first | rfl | contradiction
    subst op
    have chk := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    have disj := Span.disjoint hx hy chk.1
    have lt := Nat.lt_of_le_of_lt (Nat.add_le_add hx.2 hy.2) chk.2
    have sum := BitVec.add_eq_or_of_and_eq_zero (BitVec.ofNat w x) (BitVec.ofNat w y)
      (BitVec.eq_of_toNat_eq (by simpa [maskU] using disj))
    refine ⟨maskU w x + maskU w y, ?_, Nat.add_le_add hx.1 hy.1, Nat.add_le_add hx.2 hy.2⟩
    unfold maskU at disj lt ⊢
    simp [evalBinary, deferred, evalBinop, disj, ← sum, Nat.mod_eq_of_lt lt]
  split
  · rename_i ok
    have good : evalBinop op fl w x y ≠ none := by
      rcases Bool.or_eq_true_iff.mp ok with old | range
      · rcases Bool.or_eq_true_iff.mp old with wide | shift
        · exact evalBinop_ne_none_of_opSafeWide _ _ _ _ _ wide
        · exact shift_sound hy shift x
      · exact range_sound hx hy range
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp good
    exact ⟨z, by cases op <;> simp [evalBinary, deferred, hz], trivial⟩
  · trivial

def put (e : Env) (n : String) (v : Value) : Env :=
  let rest := e.filter (·.1 != n)
  match v with
  | none => rest
  | some b => (n, b) :: rest

theorem lookup_put (e : Env) (m n : String) (v : Value) :
    lookup (put e n v) m = if m = n then v else lookup e m := by
  by_cases eq : m = n
  · subst m
    cases v <;> simp [put, lookup, List.find?_filter]
  · have same : (fun a : String × Bound => decide ((a.1 != n) = true ∧ (a.1 == m) = true)) =
        (fun a => a.1 == m) := by
      funext a
      by_cases h : a.1 = m <;> simp [h, eq]
    cases v <;> simp only [put, lookup, List.find?_filter, List.find?_cons, same, beq_eq_false_iff_ne.mpr (Ne.symm eq), ite_eq_right eq] <;> rfl

theorem other {n m : String} (v : Scalar) (ne : m ≠ n) :
    (r.set n v).get m = r.get m := by
  have eq : (fun a : String × Scalar => decide ((a.1 != n) = true ∧ (a.1 == m) = true)) =
      (fun a => a.1 == m) := by
    funext a
    by_cases h : a.1 = m <;> simp [h, ne]
  simp only [Rt.set, Rt.get, List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm ne), List.find?_filter, eq]

structure State where
  regs : Env
  source : Option (String × Env)

def Snapshot (r : Rt) : Option (String × Env) → Prop
  | none => True
  | some (p, src) => r.pred = p ∧ Holds r.phiSource src

def Valid (r : Rt) (a : State) := Holds r a.regs ∧ Snapshot r a.source

def width (w : Nat) := if w == 0 then 32 else w

/-- Preserve the common allocation identity across arbitrary GEP paths.
Offset wrapping may require the entire displacement interval. -/
def address : Bound → Bound
  | none => none
  | some s =>
    let b := blockOf s.lo
    if b == blockOf s.hi then
      let offsets : Span := ⟨0, 2^64-1⟩
      some (reduce ⟨⟨0, ptrOf b offsets.hi⟩, [.addr b offsets]⟩).unsigned
    else none

theorem address_sound {b : Bound} (h : fit x b) (base : blockOf y = blockOf x) :
    fit y (address b) := by
  cases b with
  | none => trivial
  | some s =>
    simp only [address]
    split <;> try trivial
    rename_i same
    have eq : blockOf y = blockOf s.lo := by
      rw [base]
      exact Nat.le_antisymm (Nat.le_trans (Nat.div_le_div_right h.2)
        (Nat.le_of_eq (beq_iff_eq.mp same).symm)) (Nat.div_le_div_right h.1)
    have ht : (Constraint.addr (blockOf s.lo) ⟨0, 2^64-1⟩).has y :=
      ⟨eq, Nat.zero_le _, Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))⟩
    apply ((reduce_exact _ _).mpr ?_).1
    exact ⟨⟨Nat.zero_le _, (Constraint.bounds_sound ht).2⟩, by simp [ht]⟩

/-- Transfer a nonnegative signed interval through sign extension. Wider
runtime words are deliberately left unbounded, since sext reads them raw. -/
def signExtend (fw tw : Nat) : Bound → Bound
  | none => none
  | some s =>
    if s.hi < 2^(fw-1) ∧ s.hi < 2^(tw-1) then
      some (reduce ⟨⟨0, 2^tw-1⟩, [.signed tw s.lo s.hi]⟩).unsigned
    else none

theorem signExtend_sound {b : Bound} (h : fit x b) (fw tw : Nat) :
    fit (mask tw (signedOf fw x)) (signExtend fw tw b) := by
  cases b with
  | none => trivial
  | some s =>
    simp only [signExtend]
    split <;> try trivial
    rename_i ok
    have src := Nat.lt_of_le_of_lt h.2 ok.1
    have dst := Nat.lt_of_le_of_lt h.2 ok.2
    have lt : x < 2^tw := Nat.lt_of_lt_of_le dst (Nat.pow_le_pow_right (by decide) (by omega))
    rw [signedOf, ite_eq_left src, Address.mask_of_lt lt]
    apply ((reduce_exact _ _).mpr ?_).1
    refine ⟨⟨Nat.zero_le _, Nat.le_sub_one_of_lt lt⟩, ?_⟩
    simp [Constraint.has, lt, signedOf, dst, h.1, h.2]

def totalScalar : ScalarOp → Bool
  | .count .population | .reverse _ | .limit .. | .funnelShift _ => true
  | _ => false

def scalarValue (e : Env) (c : Call) : Value := do
  let (op, w) ← scalarCall c
  guard (totalScalar op && c.args.all fun v => (read e w v).isSome)
  some none

/-- Join alternatives as full words. In particular, a pointer in a register
can carry a block above the low 64 bits. -/
def joinValues : Value → Value → Value
  | some (some a), some (some b) => some (some ⟨min a.lo b.lo, max a.hi b.hi⟩)
  | some _, some _ => some none
  | _, _ => none

private theorem joinValues_sound {x y : Option Scalar} {a b : Value}
    (hx : satisfies x a) (hy : satisfies y b) :
    satisfies x (joinValues a b) ∧ satisfies y (joinValues a b) := by
  match a, b with
  | none, _ | some none, none | some (some _), none => exact ⟨trivial, trivial⟩
  | some a, some b =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl, hv⟩ := hy
    cases a <;> cases b <;> try exact ⟨⟨u, rfl, trivial⟩, ⟨v, rfl, trivial⟩⟩
    exact ⟨⟨u, rfl, Nat.le_trans (Nat.min_le_left ..) hu.1,
                    Nat.le_trans hu.2 (Nat.le_max_left ..)⟩,
           ⟨v, rfl, Nat.le_trans (Nat.min_le_right ..) hv.1,
                    Nat.le_trans hv.2 (Nat.le_max_right ..)⟩⟩

/-- A proven choice only requires its selected operand to be defined.
An unknown *defined* condition must cover both alternatives. -/
def selectValue (cond : Bound) (a b : Value) : Value :=
  match cond with
  | some s => if s.hi = 0 then b else if 0 < s.lo then a else joinValues a b
  | none => joinValues a b

theorem selectValue_sound {cond : Bound} {z : Word} {x y : Option Scalar} {a b : Value}
    (hc : fit z cond) (hx : satisfies x a) (hy : satisfies y b) :
    satisfies (if z != 0 then x else y) (selectValue cond a b) := by
  have both : satisfies (if z != 0 then x else y) (joinValues a b) := by
    split
    · exact (joinValues_sound hx hy).1
    · exact (joinValues_sound hx hy).2
  cases cond with
  | none => exact both
  | some s =>
    simp only [fit, Span.has, Word] at hc
    simp only [selectValue]
    by_cases zero : s.hi = 0
    · simpa [zero, show z = 0 from Nat.eq_zero_of_le_zero (zero ▸ hc.2)] using hy
    by_cases pos : 0 < s.lo
    · simpa [zero, pos, show z ≠ 0 from Nat.ne_of_gt (Nat.lt_of_lt_of_le pos hc.1)] using hx
    simpa [zero, pos] using both

/-- Equality uses the whole packed pointer. Identity is also useful for
unbounded parameters. Overlapping ranges never establish aliasing. -/
def aliasFact (u v : Val) (a b : Bound) : Option Bool :=
  match u, v with
  | .reg x, .reg y => if x == y then some true else separated a b
  | _, _ => separated a b
where
  separated : Bound → Bound → Option Bool
    | some s, some t => if s.hi < t.lo || t.hi < s.lo then some false else none
    | _, _ => none

private theorem alias_sound {u v : Val} {a b : Bound}
    (hu : evalScalar r w u = some (.word x)) (hv : evalScalar r w v = some (.word y))
    (ha : fit x a) (hb : fit y b) (eq : aliasFact u v a b = some bit) :
    (x == y) = bit := by
  have sep (h : aliasFact.separated a b = some bit) : (x == y) = bit := by
    cases a <;> cases b <;> simp only [aliasFact.separated, reduceCtorEq] at h
    split at h <;> try contradiction
    cases h
    simp [fit, Span.has, Word] at ha hb ⊢
    rename_i disjoint
    simp at disjoint
    omega
  unfold aliasFact at eq
  split at eq
  · split at eq
    · rename_i same
      simp only [beq_iff_eq] at same
      subst_vars
      rw [hu] at hv
      cases hv
      cases eq
      simp
    · exact sep eq
  · exact sep eq

def comparison (ty : IcmpType) (pred : IcmpPred) (u v : Val) (a b : Bound) : Span :=
  match ty, pred, aliasFact u v a b with
  | .ptr, .eq, some bit => if bit then ⟨1,1⟩ else ⟨0,0⟩
  | .ptr, .ne, some bit => if bit then ⟨0,0⟩ else ⟨1,1⟩
  | _, _, _ => ⟨0,1⟩

theorem comparison_sound {u v : Val} {a b : Bound} (ty : IcmpType) (pred : IcmpPred)
    (hu : evalScalar r w u = some (.word x)) (hv : evalScalar r w v = some (.word y))
    (ha : fit x a) (hb : fit y b) :
    (comparison ty pred u v a b).has (if compareWords r.ptrOrder pred ty x y then 1 else 0) := by
  unfold comparison
  split
  · rename_i bit eq
    have e := alias_sound hu hv ha hb eq
    cases bit <;> simp [comparePtr, Span.has, e]
  · rename_i bit eq
    have e := alias_sound hu hv ha hb eq
    cases bit <;> simp [comparePtr, Span.has, bne, e]
  · split <;> simp [Span.has]

def inferValue (a : State) : Instr → Value
  | .call c => scalarValue a.regs c
  | .phi ty inc => do
    let (p, src) ← a.source
    let (v, _) ← inc.find? (·.2 == p)
    read src ty.bits v
  | .binop op fl w x y => do
    let m := width w
    let u ← read a.regs m x
    let v ← read a.regs m y
    binary op fl m (clip m u) (clip m v)
  | .icmp pred ty x y => do
    let m : Nat := if ty == 0 then 32 else ty
    let u ← read a.regs m x
    let v ← read a.regs m y
    some (some (comparison ty pred x y u v))
  | .select c ty x y => do
    let cond ← read a.regs 1 c
    selectValue cond (read a.regs ty.bits x) (read a.regs ty.bits y)
  | .zext fw tw v nneg => do
    let b ← read a.regs fw v
    let s := clip fw b
    guard (!nneg || s.hi < 2^(fw-1))
    some (some (clip tw (some s)))
  | .trunc fw tw v fl => do
    guard (!fl.nsw && !fl.nuw)
    let b ← read a.regs fw v
    some (some (clip tw (some (clip fw b))))
  | .sext fw tw v => (read a.regs fw v).map (signExtend fw tw)
  | .freeze ty v => some ((read a.regs ty.bits v).getD none)
  | .alloca .. => some none
  | .gep _ base steps =>
    if (read a.regs 64 base).isSome &&
        steps.all (fun s => (read a.regs s.ty.bits s.value).isSome)
    then (read a.regs 64 base).map address else none
  | _ => none

def advance (a : State) (st : Stmt) : State :=
  let regs := match st.result with
    | none => a.regs
    | some n => put a.regs n (inferValue a st.body)
  ⟨regs, match st.body with | .phi .. => a.source | _ => none⟩

variable {a : State} {n : String} {i : Instr}

private theorem operand {b : Bound} (h : Holds r e) (eq : read e w v = some b) :
    ∃ x, evalScalar r w v = some (.word x) ∧ fit x b := by
  have k := read_sound h w v
  rw [eq] at k
  exact k

private theorem indices {ss : List GepStep} {xs : List Scalar} (h : Holds r e)
    (ok : ss.all (fun s => (read e s.ty.bits s.value).isSome) = true)
    (run : ss.mapM (fun s => evalScalar r s.ty.bits s.value) = some xs) :
    xs.contains .poison = false := by
  induction ss generalizing xs with
  | nil => simp at run; subst xs; rfl
  | cons s ss ih =>
    rw [List.all_cons] at ok
    obtain ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨x, hx, _⟩ := operand h eq
    simp [List.mapM_cons, hx, Option.bind_eq_some_iff] at run
    obtain ⟨ys, hy, rfl⟩ := run
    simpa [List.contains_cons, show (Scalar.poison == Scalar.word x) = false from rfl, show (Scalar.word x == Scalar.poison) = false from rfl] using ih rest hy

private theorem scalarArgs (h : Holds r e) (vs : List Val)
    (ok : vs.all (fun v => (read e w v).isSome) = true) :
    ∃ xs : List Word, vs.mapM (evalScalar r w) = some (xs.map Scalar.word) := by
  induction vs with
  | nil => exact ⟨[], rfl⟩
  | cons v vs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Option.isSome_iff_exists] at ok
    obtain ⟨⟨_, eq⟩, rest⟩ := ok
    obtain ⟨x, hx, _⟩ := operand h eq
    obtain ⟨xs, hs⟩ := ih rest
    exact ⟨x :: xs, by simp [List.mapM_cons, hx, hs]⟩

private theorem scalarResult {op : ScalarOp} {xs : List Word} {v : Scalar}
    (known : totalScalar op = true) (run : op.eval w (xs.map Scalar.word) = some v) :
    ∃ x, v = .word x := by
  cases op with
  | count k =>
    cases k <;> try contradiction
    match xs with
    | [x] => cases run; exact ⟨_, rfl⟩
    | [] | _ :: _ :: _ => contradiction
  | reverse k =>
    match xs with
    | [x] => cases run; exact ⟨_, rfl⟩
    | [] | _ :: _ :: _ => contradiction
  | limit =>
    match xs with
    | [x,y] => cases run; exact ⟨_, rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => contradiction
  | funnelShift =>
    match xs with
    | [x,y,z] => cases run; exact ⟨_, rfl⟩
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => contradiction
  | abs => contradiction

private theorem result (h : Valid r a) (run : applyInstr r (some n) i = some t) :
    satisfies (t.get n) (inferValue a i) := by
  cases fact : inferValue a i with
  | none => trivial
  | some b =>
    have bind (z : Word) (hz : fit z b) : satisfies
        ((r.bindResult (some n) (.word z)).get n) (some b) :=
      ⟨z, by simp [Rt.bindResult, Rt.set, Rt.get], hz⟩
    cases i <;> simp only [inferValue, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at fact
    case call c =>
      simp [scalarValue, guard, failure, Option.bind_eq_some_iff] at fact
      obtain ⟨op, w, parsed, ⟨known, inputs⟩, rfl⟩ := fact
      obtain ⟨xs, hx⟩ := scalarArgs (w := w) h.1 c.args (by simpa [Option.isSome_iff_ne_none] using inputs)
      simp [applyInstr, parsed, hx, Option.bind_eq_some_iff] at run
      obtain ⟨v, hv, rfl⟩ := run
      obtain ⟨x, rfl⟩ := scalarResult known hv
      exact bind x trivial
    case phi ty inc =>
      obtain ⟨⟨p, src⟩, hp, ⟨v, l⟩, hv, eq⟩ := fact
      have hs := h.2
      rw [hp] at hs
      obtain ⟨z, hz, fitz⟩ := operand hs.2 eq
      simp [applyInstr, hs.1, hv, hz] at run
      subst t
      exact bind z fitz
    case binop op fl w x y =>
      obtain ⟨u, hu, v, hv, eq⟩ := fact
      obtain ⟨xx, hx, fx⟩ := operand h.1 hu
      obtain ⟨yy, hy, fy⟩ := operand h.1 hv
      have ok := binary_sound op fl (width w) xx yy (clip_sound fx _) (clip_sound fy _)
      rw [eq] at ok
      obtain ⟨z, hz, fitz⟩ := ok
      unfold width at hx hy hz
      simp only [applyInstr, hx, hy, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at run
      subst t
      exact bind z fitz
    case icmp pred ty x y =>
      obtain ⟨_, hu, _, hv, rfl⟩ := fact
      obtain ⟨_, hx, fx⟩ := operand h.1 hu
      obtain ⟨_, hy, fy⟩ := operand h.1 hv
      simp only [applyInstr, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at run
      subst t
      exact bind _ (comparison_sound ty pred hx hy fx fy)
    case select c ty x y =>
      obtain ⟨_, hc, eq⟩ := fact
      obtain ⟨z, he, hz⟩ := operand h.1 hc
      have ok := selectValue_sound hz (read_sound h.1 ty.bits x) (read_sound h.1 ty.bits y)
      rw [eq] at ok
      obtain ⟨u, chosen, hu⟩ := ok
      suffices t = r.bindResult (some n) (.word u) by rw [this]; exact bind u hu
      split at chosen
      · rename_i nonzero
        simp at nonzero
        match hy : evalScalar r ty.bits y with
        | none | some .poison | some (.word _) =>
          simpa [applyInstr, he, chosen, hy, nonzero] using run.symm
      · rename_i zero
        simp at zero
        match hx : evalScalar r ty.bits x with
        | none | some .poison | some (.word _) =>
          simpa [applyInstr, he, chosen, hx, zero] using run.symm
    case sext =>
      simp only [Option.map_eq_some_iff] at fact
      obtain ⟨_, hu, rfl⟩ := fact
      obtain ⟨_, hx, fx⟩ := operand h.1 hu
      simp [applyInstr, hx, Scalar.map] at run
      subst t
      exact bind _ (signExtend_sound fx _ _)
    case trunc fw tw v fl =>
      simp [guard, failure] at fact
      obtain ⟨⟨sw, uw⟩, u, hu, rfl⟩ := fact
      obtain ⟨x, hx, fx⟩ := operand h.1 hu
      simp [applyInstr, hx, evalTrunc, sw, uw] at run
      subst t
      exact bind _ (clip_sound (b := some _) (clip_sound fx _) _)
    case zext fw tw v nneg =>
      simp [guard, failure] at fact
      obtain ⟨u, hu, ok, rfl⟩ := fact
      obtain ⟨x, hx, fx⟩ := operand h.1 hu
      have positive : nneg = true → maskU fw x < 2^(fw-1) :=
        fun on => Nat.lt_of_le_of_lt (clip_sound fx _).2 (ok on)
      cases on : nneg <;> simp [applyInstr, hx, evalZext, on, Scalar.map, positive] at run
      all_goals subst t; exact bind _ (clip_sound (b := some _) (clip_sound fx _) _)
    case freeze ty v =>
      subst b
      by_cases eq : (v == Val.undef) = true
      · have uv : v = .undef := by cases v <;> first | rfl | contradiction
        subst v
        simp [applyInstr, eq] at run
        subst t
        exact bind _ trivial
      · simp [applyInstr, eq, Option.bind_eq_some_iff] at run
        obtain ⟨x, hx, rfl⟩ := run
        apply bind
        cases known : read a.regs ty.bits v with
        | none => trivial
        | some b =>
          obtain ⟨u, hu, fitu⟩ := operand h.1 known
          rw [hx] at hu
          cases hu
          exact fitu
    case alloca ty count =>
      subst b
      cases count <;> simp [applyInstr, Option.bind_eq_some_iff] at run
      · subst t; exact bind _ trivial
      · obtain ⟨_, _, rfl⟩ := run; exact bind _ trivial
    case gep elem base steps =>
      split at fact <;> try contradiction
      rename_i ok
      obtain ⟨u, eq, rfl⟩ := Option.map_eq_some_iff.mp fact
      obtain ⟨x, hx, fx⟩ := operand h.1 eq
      simp only [applyInstr, hx, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at run
      obtain ⟨xs, hxs, run⟩ := run
      have good := indices h.1 (Bool.and_eq_true_iff.mp ok).2 hxs
      simp [good, Scalar.concrete] at run
      cases he : gepOf r.mem elem x r steps <;> rw [he] at run <;> cases run
      exact bind _ (address_sound fx (Address.provenance he))

private theorem keep {name : Option String} {m : String}
    (ok : ∀ c, i ≠ .call c) (run : applyInstr r name i = some t)
    (ne : name ≠ some m) : t.get m = r.get m := by
  have bind (v : Scalar) : (r.bindResult name v).get m = r.get m := by
    cases name with
    | none => rfl
    | some n => exact other v (fun e => ne (congrArg some e.symm))
  cases i
  case call c => exact False.elim (ok c rfl)
  all_goals
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    repeat' first
      | (subst t; first | rfl | exact bind _)
      | obtain ⟨_, _, run⟩ := run
      | split at run
      | simp only [Option.some.injEq, Option.bind_eq_some_iff] at run
    all_goals exact bind _

variable {st : Stmt}

private theorem update (h : Valid r a)
    (same : ∀ m, st.result ≠ some m → t.get m = r.get m)
    (write : ∀ n, st.result = some n → satisfies (t.get n) (inferValue a st.body)) :
    Holds t (advance a st).regs := by
  intro m
  cases eq : st.result with
  | none =>
    rw [same m (by simp [eq])]
    simpa only [advance, eq] using h.1 m
  | some n =>
    simp only [advance, eq, lookup_put]
    split
    · subst m; exact write n eq
    · rw [same m (by simp_all only [ne_eq, Option.some.injEq]; grind)]
      exact h.1 m

private theorem advance_sound (h : Valid r a)
    (localStep : internal r st.body = true)
    (run : applyInstr r st.result st.body = some t) : Valid t (advance a st) := by
  have unchanged (m : String) (ne : st.result ≠ some m) : t.get m = r.get m := by
    by_cases known : ∀ c, st.body ≠ .call c
    · exact keep known run ne
    · obtain ⟨c, eq⟩ := Classical.not_forall.mp known
      have eq := Classical.not_not.mp eq
      rw [eq] at run localStep
      obtain ⟨⟨op, w⟩, parse⟩ := Option.isSome_iff_exists.mp localStep
      simp [applyInstr, parse, Option.bind_eq_some_iff] at run
      obtain ⟨_, _, _, _, rfl⟩ := run
      cases name : st.result with
      | none => rfl
      | some n => exact other _ (by grind)
  refine ⟨update h unchanged ?_, ?_⟩
  · intro m hm
    rw [hm] at run
    exact result h run
  · cases eq : st.body <;> simp only [advance, eq, Snapshot] <;> try trivial
    rw [eq] at run
    have hp := phi_preserves_source run
    have hs := h.2
    cases src : a.source with
    | none => trivial
    | some pair =>
      rw [src] at hs
      have pred := congrArg Rt.pred hp
      exact ⟨pred.trans hs.1, hp.symm ▸ hs.2⟩

/-- A comparison is available only through the immediately following
terminator. A later write (even to a different name) forgets it. -/
structure Test where
  flag : String
  reg : String
  bound : Span

def testOf (a : State) (st : Stmt) : Option Test := do
  let .icmp .ult (.int w) (.reg n) (.int _ k) := st.body | none
  let some flag := st.result | none
  let some (some s) := lookup a.regs n | none
  let m := width w
  guard (flag != n && s.hi < 2^m)
  return ⟨flag, n, ⟨s.lo, min s.hi (mask m k - 1)⟩⟩

def Implies (r : Rt) : Option Test → Prop
  | none => True
  | some g => ∀ z, evalVal r 1 (.reg g.flag) = some z → z ≠ 0 →
    satisfies (r.get g.reg) (some (some g.bound))

theorem test_sound (h : Valid r a) (run : applyInstr r st.result st.body = some t) :
    Implies t (testOf a st) := by
  unfold testOf
  split <;> try trivial
  rename_i w n bits k hi
  split <;> try trivial
  rename_i flag hf
  split <;> try trivial
  rename_i s hs
  by_cases ok : (flag != n && s.hi < 2^(width w)) = true
  · simp only [ok, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
    have hr := h.1 n
    rw [hs] at hr
    obtain ⟨x, hx, fx⟩ := hr
    have ex : maskU (width w) x = x := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fx.2 ok.2)
    rw [hf, hi] at run
    have scalarWidth : (if (IcmpType.int w == 0) then 32 else (IcmpType.int w).bits) = width w := rfl
    simp only [applyInstr, compareWords, compareInt, scalarWidth, evalScalar, hx, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq, ← width.eq_def, ex] at run
    subst t
    intro z hz nz
    simp only [Rt.bindResult, other _ ok.1.symm]
    refine ⟨x, hx, fx.1, Nat.le_min.mpr ⟨fx.2, ?_⟩⟩
    have lt : x < maskU (width w) (mask (width w) k) := by
      apply Classical.byContradiction
      intro bad
      simp [evalVal, evalScalar, Rt.get, Rt.set, Rt.bindResult, bad, Scalar.concrete] at hz
      exact nz hz.symm
    exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le lt (Nat.mod_le _ _))
  · simp only [ok, guard]; trivial

def refineTrue (e : Env) (g : Option Test) (c : Val) : Env :=
  match g, c with
  | some g, .reg n => if g.flag == n then put e g.reg (some (some g.bound)) else e
  | _, _ => e

theorem refine_sound {g : Option Test} (h : Holds r e) (hg : Implies r g)
    (hv : evalVal r 1 v = some x) (nz : x ≠ 0) : Holds r (refineTrue e g v) := by
  unfold refineTrue
  split <;> try exact h
  split <;> try exact h
  rename_i g n eq
  have same := beq_iff_eq.mp eq
  subst n
  intro m
  rw [lookup_put]
  split
  · subst m; exact hg x hv nz
  · exact h m

def covers (src : Value) (dst : Bound) : Bool :=
  match src, dst with
  | some _, none => true
  | some (some s), some d => decide (d.lo ≤ s.lo ∧ s.hi ≤ d.hi)
  | _, _ => false

def subset (src dst : Env) := dst.all fun p => covers (lookup src p.1) p.2

theorem subset_sound {dst : Env} (h : Holds r e) (ok : subset e dst = true) :
    Holds r dst := by
  intro m
  unfold lookup
  cases found : dst.find? (·.1 == m) with
  | none => trivial
  | some p =>
    have eq : p.1 = m := by simpa using (List.find?_some (p := fun a : String × Bound => a.1 == m) found)
    have sub := List.all_eq_true.mp ok p (List.mem_of_find?_eq_some found)
    subst m
    have hs := h p.1
    cases src : lookup e p.1 with
    | none => simp [src, covers] at sub
    | some b =>
      rw [src] at hs
      obtain ⟨z, hz, fz⟩ := hs
      refine ⟨z, hz, ?_⟩
      cases b <;> cases hd : p.2 <;>
        simp [src, hd, covers, fit, Span.has, Word] at sub fz ⊢ <;> omega

structure Cut where
  pred : String
  label : String
  regs : Env

abbrev Cert := List Cut

def edge (cs : Cert) (p l : String) (e : Env) : Bool :=
  cs.any fun d => d.pred == p && d.label == l && subset e d.regs

/-- The proof carries every body it uses. Names only index this table. -/
structure Row where
  fn : Fn
  cuts : Cert
  rank : Nat
  post : Value
  selectors : Bool

abbrev Table := List Row

def target (table : Table) (name : String) : Option Row :=
  table.find? (·.fn.name == name)

/-- Only effects of the current invocation are constrained. A callee used
for its return range need not satisfy the caller's store policy. -/
structure Policy where
  definedStores : Bool := false
  readOnly : Bool := false
  ordered : Option (List String) := none

/-- A missing result fact imposes no requirement, even on poison.
A call crosses two widths: the response word and the destination type. -/
structure Plan where
  cuts : Cert
  table : Table := []
  rank : Nat := 0
  post : Value := none
  bits : Nat := 0
  uniform : Option Env := none
  selectors : Bool := true
  policy : Policy := {}

def Row.plan (row : Row) (table : Table) (policy : Policy := {}) : Plan :=
  -- An empty list requests the parameter invariant at every block.
  let shared := if row.cuts.isEmpty then some (row.fn.params.map fun p => (p.1, none)) else none
  ⟨row.cuts, table, row.rank, row.post, row.fn.ret.bits, shared, row.selectors, policy⟩

def summary (cs : Plan) (name : String) : Value := do
  let row ← target cs.table name
  if row.rank ≤ cs.rank then row.post else none

def callValue (cs : Plan) (c : Call) : Value := do
  let .fn name := c.callee | none
  let ty ← c.ret
  let b ← summary cs name
  some (some (clip ty.bits (some (clip 64 b))))

def transfer (cs : Plan) (a : State) (st : Stmt) : State :=
  match st.body, st.result with
  | .call c, some n =>
    if (scalarCall c).isSome then advance a st
    else ⟨put a.regs n (callValue cs c), none⟩
  | _, _ => advance a st

def returns (cs : Plan) (e : Env) (v : Option Val) : Bool :=
  match cs.post with
  | none => true
  | some b => covers (match v with
    | some x => read e cs.bits x
    | none => exactWord 0) b

/-- A single invariant for every block avoids quadratic edge searches
on large switches. It deliberately retains no predecessor-specific facts. -/
def arrives (cs : Plan) (p l : String) (e : Env) : Bool :=
  match cs.uniform with
  | some shared => subset e shared
  | none => edge cs.cuts p l e

/-- Raw register selectors can be wider than one bit. Test the full
word, as in finish. Absence of a value fact keeps both edges live. -/
def feasible (e : Env) (v : Val) (taken : Bool) : Bool :=
  match read e 1 v with
  | some (some s) => if taken then s.hi != 0 else s.lo == 0
  | _ => true

private theorem feasible_sound (h : Holds r e) (run : evalVal r 1 v = some x) :
    feasible e v (x != 0) = true := by
  unfold feasible
  split
  · rename_i s eq
    obtain ⟨y, hy, lo, hi⟩ := operand h eq
    simp [evalVal, hy, Scalar.concrete] at run
    subst y
    split <;> simp [Word] at * <;> omega
  · rfl

/-- For a callee we may only need the result of a successful return.
All feasible successors must preserve its invariant. Only a row checking
all of its own selectors can be used as a dispatch root. -/
def exitOK (cs : Plan) (p : String) (e : Env) (g : Option Test) (term : Term) : Bool :=
  match term with
  | .cbr c yes no => (!cs.selectors || (read e 1 c).isSome) &&
    (!feasible e c true || arrives cs p yes (refineTrue e g c)) &&
    (!feasible e c false || arrives cs p no e)
  | .switch v .. => (!cs.selectors || (read e 64 v).isSome) && (SSA.targets term).all fun l => arrives cs p l e
  | .br l => arrives cs p l e
  | .ret v => returns cs e v
  | .unreachable => true
  | _ => false

def active (cs : Plan) (p l : String) : Bool :=
  cs.uniform.isSome || cs.cuts.any (fun d => d.pred == p && d.label == l)

def nonLoad (st : Stmt) : Bool :=
  match st.body with
  | .load .. => false
  | _ => true

/-- A suffix in the write phase cannot load and must stay in that phase
at every successor covered by the incoming-edge certificate. -/
def quiet (cs : Plan) (marked : List String) (p : String) (term : Term)
    (body : List Stmt) : Bool :=
  body.all nonLoad && (SSA.targets term).all fun l => !active cs p l || marked.contains l

def phaseOK (fn : Fn) (cs : Plan) : Bool :=
  match cs.policy.ordered with
  | none => true
  | some marked => fn.blocks.all fun b =>
    !marked.contains b.label || quiet cs marked b.label b.term b.body

def storeOK (cs : Plan) (p : String) (term : Term) (e : Env) (rest : List Stmt) : Instr → Bool
  | .store ty _ v _ => !cs.policy.readOnly &&
    (!cs.policy.definedStores || (read e ty.bits v).isSome) &&
    cs.policy.ordered.all (fun marked => quiet cs marked p term rest)
  | _ => true

def replay (cs : Plan) (p : String) (term : Term) (a : State) (g : Option Test) :
    List Stmt → Bool
  | [] => exitOK cs p a.regs g term
  | st :: rest => storeOK cs p term a.regs rest st.body &&
    replay cs p term (transfer cs a st) (testOf a st) rest

def start (d : Cut) : State := ⟨d.regs, some (d.pred, d.regs)⟩

def checkPlan (fn : Fn) (cs : Plan) : Bool :=
  phaseOK fn cs && arrives cs "" "entry" (fn.params.map fun p => (p.1, none)) &&
  match cs.uniform with
  | some shared => fn.blocks.all fun b =>
    replay cs b.label b.term ⟨shared, none⟩ none b.body
  | none => cs.cuts.all fun d =>
    match fn.blocks.find? (·.label == d.label) with
    | none => false
    | some b => replay cs b.label b.term (start d) none b.body

variable {fn : Fn} {cs : Plan} {f : Frame} {g : Option Test}

def check (fn : Fn) (cs : Cert) := checkPlan fn { cuts := cs }

def Inv (fn : Fn) (cs : Plan) : Control → Prop
  | .running f => f.fn = fn ∧ ∃ a g, Valid f.rt a ∧ Implies f.rt g ∧
    replay cs f.block.label f.block.term a g f.block.body = true
  | .halted v => satisfies (some v) cs.post
  | .faulted _ => True

private theorem enterCut {p l : String} {b : Block}
    (ok : checkPlan fn cs = true) (go : arrives cs p l e = true)
    (found : fn.blocks.find? (·.label == l) = some b)
    (h : Holds r e) (hp : r.pred = p) (src : r.phiRegs = none) :
    Inv fn cs (.running ⟨fn, b, r⟩) := by
  have blocks := (Bool.and_eq_true_iff.mp ok).2
  unfold arrives at go
  cases uniform : cs.uniform <;> rw [uniform] at go blocks
  case some shared =>
    exact ⟨rfl, ⟨shared, none⟩, none, ⟨subset_sound h go, trivial⟩, trivial,
      List.all_eq_true.mp blocks b (List.mem_of_find?_eq_some found)⟩
  obtain ⟨d, mem, hit⟩ := List.any_eq_true.mp go
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  have regs := subset_sound h hit.2
  have prev : r.phiSource = r := by cases r; simp_all [Rt.phiSource]
  have body := List.all_eq_true.mp blocks d mem
  rw [hit.1.2, found] at body
  exact ⟨rfl, start d, none, ⟨regs, hp.trans hit.1.1.symm, prev.symm ▸ regs⟩, trivial, body⟩

private theorem init_sound {u : Control} (ok : checkPlan fn cs = true)
    (entry : Dispatch.entry fn u) : Inv fn cs u := by
  obtain ⟨args, r, len, run⟩ := entry
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at run
  obtain ⟨b, found, rfl⟩ := run
  apply enterCut ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 found _ rfl rfl
  intro m
  simp only [lookup, entryState, Rt.get]
  generalize fn.params = ps at *
  induction ps generalizing args with
  | nil => trivial
  | cons p ps ih =>
    cases args with
    | nil => simp at len
    | cons x args =>
      by_cases eq : p.1 = m
      · simp [eq, satisfies, fit]
      · simpa [eq] using ih args (by simpa using len)

private theorem jumpDest {l : String} (h : Holds f.rt e) (hg : Implies f.rt g)
    (out : exitOK cs f.block.label e g f.block.term = true)
    (run : finish f.rt f.fn.ret f.block.term = some (.jump l)) :
    ∃ dst, arrives cs f.block.label l dst = true ∧ Holds f.rt dst := by
  have target := SSA.jump run
  cases eq : f.block.term <;> rw [eq] at target out run <;>
    simp only [exitOK, Bool.and_eq_true, Bool.false_eq_true] at out
  case ret => contradiction
  case unreachable => contradiction
  case br =>
    simp [SSA.targets] at target
    exact ⟨e, target.symm ▸ out, h⟩
  case switch => exact ⟨e, List.all_eq_true.mp out.2 l target, h⟩
  case cbr =>
    simp [finish, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, rfl⟩ := run
    have live := feasible_sound h hx
    split
    · rename_i zero
      simp only [zero, bne_self_eq_false] at live
      exact ⟨e, by simpa [live] using out.2, h⟩
    · rename_i nz
      rw [bne_iff_ne.mpr nz] at live
      exact ⟨_, by simpa [live] using out.1.2, refine_sound h hg hx nz⟩

private theorem jump_sound {l : String} {b : Block}
    (ok : checkPlan fn cs = true) (same : f.fn = fn) (h : Holds f.rt e) (hg : Implies f.rt g)
    (out : exitOK cs f.block.label e g f.block.term = true)
    (run : finish f.rt f.fn.ret f.block.term = some (.jump l))
    (found : f.fn.blocks.find? (·.label == l) = some b) :
    Inv fn cs (.running ⟨f.fn, b, f.rt.arrive f.block.label⟩) := by
  rw [same] at found ⊢
  obtain ⟨_, go, holds⟩ := jumpDest h hg out run
  exact enterCut ok go found (r := f.rt.arrive f.block.label) holds rfl rfl

def replyFits (cs : Plan) : EffectRequest → EffectResponse → Prop
  | .call n, .word v => ∀ b, summary cs n = some b →
    ∃ x : Word, v = x.toUInt64 ∧ fit x b
  | .call n, .poison => summary cs n = none
  | _, _ => True

private def After (cs : Plan) (P : Control → Prop) : Outcome → Prop
  | .ret v => satisfies (some v) cs.post
  | .tau y => P y
  | .vis req k => ∀ a, replyFits cs req a → P (k a)

private theorem return_sound {v : Scalar} (bits : cs.bits = f.fn.ret.bits)
    (h : Holds f.rt e) (ok : exitOK cs f.block.label e g f.block.term = true)
    (run : finish f.rt f.fn.ret f.block.term = some (.done v)) :
    satisfies (some v) cs.post := by
  cases post : cs.post with
  | none => trivial
  | some b =>
    cases term : f.block.term <;> rw [term] at run ok
    all_goals simp [finish, Option.bind_eq_some_iff, failure] at run
    case ret val =>
      simp only [exitOK, returns, post, bits] at ok
      cases val with
      | none =>
        simp at run
        subst v
        cases b <;> simp [exactWord, covers, satisfies, fit, Span.has] at ok ⊢
        exact ok
      | some x =>
        simp at run
        cases src : read e f.fn.ret.bits x with
        | none => simp [src, covers] at ok
        | some d =>
          obtain ⟨y, hy, fy⟩ := operand h src
          rw [hy] at run
          cases run
          refine ⟨y, rfl, ?_⟩
          cases b <;> cases d <;> simp [src, covers, fit, Span.has, Word] at ok fy ⊢ <;> omega

private theorem next_sound (resolve : Resolve) (ok : checkPlan fn cs = true)
    (bits : cs.bits = fn.ret.bits ∨ cs.post = none)
    (inv : Inv fn cs (.running f)) : After cs (Inv fn cs) (next resolve f) := by
  obtain ⟨same, a, g, h, hg, checkBody⟩ := inv
  have failed (why) : After cs (Inv fn cs) (fault why) := fun _ _ => trivial
  unfold next
  cases body : f.block.body with
  | nil =>
    rw [body, replay] at checkBody
    dsimp only
    split
    · exact failed _
    cases move : finish f.rt f.fn.ret f.block.term with
    | none => exact failed _
    | some e =>
      cases e with
      | done =>
        rcases bits with eq | eq
        · exact return_sound (same.symm ▸ eq) h.1 checkBody move
        · simp [After, eq, satisfies]
      | jump dest =>
        dsimp only
        cases found : f.fn.blocks.find? (·.label == dest) with
        | none => exact failed _
        | some b => exact jump_sound ok same h.1 hg checkBody move found
  | cons st rest =>
    rw [body, replay] at checkBody
    have tail := (Bool.and_eq_true_iff.mp checkBody).2
    dsimp only
    split
    · rename_i inside
      cases step : applyInstr f.rt st.result st.body with
      | none => exact failed _
      | some t =>
        have agree : transfer cs a st = advance a st := by
          unfold transfer
          split
          · rename_i c n eq _
            rw [eq] at inside
            exact ite_eq_left inside
          · rfl
        rw [agree] at tail
        exact ⟨same, advance a st, testOf a st, advance_sound h inside step,
          test_sound h step, tail⟩
    · rename_i outside
      obtain ⟨name, i⟩ := st
      cases i <;> simp only [internal, not_true_eq_false] at outside
      case call c =>
        dsimp only
        have anyResult (v : Scalar) (hv : satisfies (some v) (callValue cs c)) :
            Inv fn cs (resume f rest (f.rt.bindResult name v)) := by
          refine ⟨same, transfer cs a ⟨name, .call c⟩, none, ⟨?_, ?_⟩, trivial, tail⟩
          · cases name with
            | none => exact h.1
            | some n =>
              intro m
              simp only [transfer, outside, Bool.false_eq_true, ↓reduceIte, lookup_put, Rt.bindResult]
              split
              · subst m; simpa [Rt.get, Rt.set] using hv
              · rename_i ne; rw [other _ ne]; exact h.1 m
          · cases name <;> simp [transfer, outside, advance, Snapshot]
        have unitResult (noRet : c.ret = none) : Inv fn cs (resume f rest f.rt) := by
          refine ⟨same, transfer cs a ⟨name, .call c⟩, none, ⟨?_, ?_⟩, trivial, tail⟩
          · cases name with
            | none => exact h.1
            | some n =>
              intro m
              simp only [transfer, outside, Bool.false_eq_true, ↓reduceIte, lookup_put]
              split
              · cases eq : c.callee <;> simp [callValue, eq, noRet, satisfies]
              · exact h.1 m
          · cases name <;> simp [transfer, outside, advance, Snapshot]
        cases target : c.callee <;> try exact failed _
        rename_i n
        intro res fits
        cases res with
        | faulted => trivial
        | unit =>
          cases ret : c.ret
          · exact unitResult ret
          · trivial
        | poison =>
          cases ret : c.ret
          · trivial
          · apply anyResult
            change summary cs n = none at fits
            simp [callValue, ret, target, fits, satisfies]
        | word v =>
          cases ret : c.ret
          · trivial
          · apply anyResult
            cases fact : summary cs n with
            | none => simp [callValue, ret, target, fact, satisfies]
            | some b =>
              obtain ⟨x, rfl, hx⟩ := fits b fact
              simp only [callValue, ret, target, fact, Option.bind_eq_bind, Option.bind_some]
              exact ⟨_, rfl, clip_sound (b := some _) (clip_sound hx 64) _⟩
      case load ty ptr al =>
        dsimp only
        cases ac : access resolve f.rt ty ptr with
        | none => exact failed _
        | some pair =>
          have resumeLoad (v : Scalar) :
              Inv fn cs (resume f rest (f.rt.bindResult name v)) := by
            refine ⟨same, advance a ⟨name, .load ty ptr al⟩, none,
              ⟨update h ?_ (fun _ _ => trivial), trivial⟩, trivial, tail⟩
            intro m ne
            cases name with
            | none => rfl
            | some n => exact other _ (fun eq => ne (congrArg some eq.symm))
          intro res _
          cases res <;> first | exact resumeLoad _ | trivial
      case store ty ptr v al =>
        have resumeStore : Inv fn cs (resume f rest f.rt) :=
          ⟨same, advance a ⟨name, .store ty ptr v al⟩, none,
            ⟨update h (fun _ _ => rfl) (fun _ _ => trivial), trivial⟩, trivial, tail⟩
        dsimp only
        cases ac : access resolve f.rt ty ptr <;> cases val : evalScalar f.rt ty.bits v <;>
          try exact failed _
        rename_i pair x
        cases x <;> intro res _ <;> cases res <;> first | exact resumeStore | trivial

variable {p : Platform} {d : DeviceSpec} {b : Hardware.Binding} {c : CpuId}

private theorem hardwareReply {s t : Hardware.System p d} {req res l}
    (handled : Hardware.Handle p d b s c req res l t) : replyFits cs req res := by
  cases handled <;> try trivial
  unfold Hardware.request
  split <;> trivial

private theorem selectedPreserve (ok : checkPlan fn cs = true) (bits : cs.bits = fn.ret.bits ∨ cs.post = none)
    {s u : Hardware.System p d} {l : Label}
    (h : Inv fn cs (s.cpus c).control) (run : SSA.selected b c s l u) :
    Inv fn cs (u.cpus c).control := by
  cases run with
  | ret f v pc move =>
    rw [pc] at h
    have out := next_sound (Hardware.resolve (p := p) (d := d) b s c) ok bits h
    rw [move] at out
    simpa [setControl, Inv, After] using out
  | tau f y pc move =>
    rw [pc] at h
    have out := next_sound (Hardware.resolve (p := p) (d := d) b s c) ok bits h
    rw [move] at out
    simpa [setControl, After] using out
  | vis t f req cont res l pc move handled =>
    rw [pc] at h
    have out := next_sound (Hardware.resolve (p := p) (d := d) b s c) ok bits h
    rw [move] at out
    simpa [setControl] using out res (hardwareReply handled)

theorem preserve (ok : checkPlan fn cs = true) (bits : cs.bits = fn.ret.bits ∨ cs.post = none)
    {s u : Hardware.System p d} {l : Label}
    (h : Inv fn cs (s.cpus c).control) (step : (Hardware.machine p d b).step s l u) :
    Inv fn cs (u.cpus c).control := by
  rcases SSA.frame step c with eq | run
  · rw [eq]; exact h
  exact selectedPreserve ok bits h run

private theorem safe (required : cs.selectors = true) {u : Control} (h : Inv fn cs u) : Dispatch.safe u := by
  cases u with
  | running f =>
    obtain ⟨_, a, _, valid, _, body⟩ := h
    intro empty
    rw [empty, replay] at body
    have word {v : Val} {w : Nat} (known : (read a.regs w v).isSome = true) :
        ∃ x, evalVal f.rt w v = some x := by
      obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp known
      obtain ⟨x, hx, _⟩ := operand valid.1 eq
      exact ⟨x, by simp [evalVal, hx, Scalar.concrete]⟩
    cases eq : f.block.term <;> try trivial
    all_goals rw [eq] at body; simp only [exitOK, required, Bool.not_true, Bool.false_or, Bool.and_eq_true] at body
    · exact word body.1.1
    · exact word body.1
  | _ => trivial

/- Each component projects the concrete transition relation. Alone it may
forget everything. In the product, one common witness must simultaneously
cover the program point, the registers and the predecessor snapshot. -/
abbrev Witness := State × Option Test

def component {P : Platform} (M : MachineSemantics P) (holds : Witness → MachineState P → Prop) :
    View M :=
  let rep := fun (w : Option Witness) s => ∀ a, w = some a → holds a s
  { AbsState := Option Witness
    represents := rep
    transfer := fun a l b => ∃ s t, rep a s ∧ M.step s l t ∧ rep b t
    sim := by
      intro a s l u ha step
      have top : rep none u := fun _ eq => nomatch eq
      exact ⟨none, ⟨s, u, ha, step, top⟩, top⟩ }

def product (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (fn : Fn) (cs : Plan) : View (Hardware.machine p d b) :=
  View.product
    (component _ fun w s => match (s.cpus c).control with
      | .running f => f.fn = fn ∧ replay cs f.block.label f.block.term w.1 w.2 f.block.body = true
      | _ => True)
    (component _ fun w s => match (s.cpus c).control with
      | .running f => Valid f.rt w.1 ∧ Implies f.rt w.2
      | .halted v => satisfies (some v) cs.post
      | .faulted _ => True)

theorem represented (s : Hardware.System p d) :
    Inv fn cs (s.cpus c).control ↔
    ∃ w : Witness, (product p d b c fn cs).represents (some w, some w) s := by
  simp only [product, View.product, component, Option.some.injEq, forall_eq']
  cases (s.cpus c).control with
  | running f =>
    constructor
    · rintro ⟨same, a, g, hv, hg, out⟩
      exact ⟨(a, g), ⟨same, out⟩, hv, hg⟩
    · rintro ⟨⟨a, g⟩, ⟨same, out⟩, hv, hg⟩
      exact ⟨same, a, g, hv, hg, out⟩
  | _ => exact ⟨fun h => ⟨(⟨[], none⟩, none), trivial, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- Restrict the product to the diagonal and rule out forgetting on a
checked step. Each transition has witnesses on the actual hardware step. -/
def checkedView (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (ok : checkPlan fn cs = true) (bits : cs.bits = fn.ret.bits ∨ cs.post = none) : View (Hardware.machine p d b) :=
  let v := product p d b c fn cs
  { AbsState := Witness
    represents := fun w => v.represents (some w, some w)
    transfer := fun x l y => v.transfer (some x, some x) l (some y, some y)
    sim := by
      intro a s l u rep step
      have h := (represented (b := b) (fn := fn) (cs := cs) (c := c) s).mpr ⟨a, rep⟩
      obtain ⟨w, hw⟩ := (represented (b := b) u).mp (preserve ok bits h step)
      exact ⟨w, ⟨⟨s, u, rep.1, step, hw.1⟩, ⟨s, u, rep.2, step, hw.2⟩⟩, hw⟩ }

private theorem verifiedPlan (ok : checkPlan fn cs = true)
    (bits : cs.bits = fn.ret.bits ∨ cs.post = none) (required : cs.selectors = true) :
    Dispatch.Verified fn false := by
  intro p d b c init entry _
  refine ⟨entry, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  obtain ⟨a, ha⟩ := (represented (b := b) init).mp (init_sound ok entry)
  refine (checkedView p d b c ok bits).sound_reachable (a₀ := a) (Inv := fun _ => True)
    ha trivial (fun _ _ _ _ _ => trivial) ?_
  intro w s _ hs
  exact safe required ((represented (fn := fn) (cs := cs) (b := b) (c := c) s).mpr ⟨w, hs⟩)

theorem verified {cs : Cert} (ok : check fn cs = true) : Dispatch.Verified fn false :=
  verifiedPlan (cs := { cuts := cs }) ok (.inr rfl) rfl

/-- A call returns the actual emitted body's result through the 64-bit
effect interface. Each invocation starts with arbitrary word parameters.
Neither the rank nor any proposed bound occurs in these transition rules. -/
def response : Scalar → EffectResponse
  | .word x => .word x.toUInt64
  | .poison => .poison

def external (table : Table) : EffectRequest → Prop
  | .call n => target table n = none
  | _ => True

/-- Also check the suffix after arbitrary results for scalar placeholders
and unbound assembly/indirect calls. This avoids relying on a placeholder's
concrete value or the absence of a handler for an indirect target. -/
def arbitraryResult : Instr → Bool
  | .extram .. => true
  | .call c => match c.callee with
    | .fn _ => false
    | _ => true
  | _ => false

private theorem arbitrary_sound {rest : List Stmt} (v : Scalar)
    (inv : Inv fn cs (.running f)) (body : f.block.body = st :: rest)
    (arbitrary : arbitraryResult st.body = true) :
    Inv fn cs (resume f rest (f.rt.bindResult st.result v)) := by
  obtain ⟨same, a, g, h, _, tail⟩ := inv
  rw [body, replay, Bool.and_eq_true] at tail
  replace tail := tail.2
  have empty : inferValue a st.body = none ∧ transfer cs a st = advance a st ∧
      (advance a st).source = none ∧ testOf a st = none := by
    obtain ⟨name, i⟩ := st
    cases i <;> simp only [arbitraryResult, Bool.false_eq_true] at arbitrary
    case extram => cases name <;> exact ⟨rfl, rfl, rfl, rfl⟩
    case call c =>
      cases c with
      | mk callee args ret isTail =>
        cases callee <;> cases name <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl⟩
  rw [empty.2.1, empty.2.2.2] at tail
  refine ⟨same, advance a st, none, ⟨update h ?_ ?_, ?_⟩, trivial, tail⟩
  · intro m ne
    cases name : st.result with
    | none => rfl
    | some n => exact other _ (by grind)
  · intro n _
    rw [empty.1]
    trivial
  · rw [empty.2.2.1]
    trivial

inductive Prefix (table : Table) : Fn → Nat → Control → Prop where
  | start {fn : Fn} {f : Frame} : Dispatch.entry fn (.running f) → Prefix table fn 0 (.running f)
  | arbitrary {fn : Fn} {n : Nat} {f : Frame} {st : Stmt} {rest : List Stmt} (v : Scalar) :
      Prefix table fn n (.running f) → f.block.body = st :: rest →
      arbitraryResult st.body = true →
      Prefix table fn (n+1) (resume f rest (f.rt.bindResult st.result v))
  | tau {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve} {u : Control} : Prefix table fn n (.running f) →
      next resolve f = .tau u → Prefix table fn (n+1) u
  | ret {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve} {v : Scalar} : Prefix table fn n (.running f) →
      next resolve f = .ret v → Prefix table fn (n+1) (.halted v)
  | vis {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve}
      {req : EffectRequest} {k : EffectResponse → Control} (res : EffectResponse) :
      Prefix table fn n (.running f) →
      next resolve f = .vis req k → external table req → Prefix table fn (n+1) (k res)
  | call {fn : Fn} {n : Nat} {f : Frame} {resolve : Resolve}
      {name : String} {k : EffectResponse → Control} {row : Row} {m : Nat} {v : Scalar} :
      Prefix table fn n (.running f) →
      next resolve f = .vis (.call name) k → target table name = some row →
      Prefix table row.fn m (.halted v) → Prefix table fn (n+m+1) (k (response v))

def checkWith (policies : Row → Policy) (table : Table) : Bool :=
  table.all fun row => checkPlan row.fn (row.plan table (policies row))

def checkTable (table : Table) : Bool := checkWith (fun _ => {}) table

variable {table : Table}

private theorem externalFits {policy : Policy} {req : EffectRequest} {row : Row}
    (free : external table req) (res : EffectResponse) :
    replyFits (row.plan table policy) req res := by
  cases req <;> cases res <;> try trivial
  all_goals simp only [external] at free; simp [replyFits, summary, Row.plan, free]

private theorem callFits {policy : Policy} {row callee : Row} {name : String} {v : Scalar}
    (found : target table name = some callee)
    (result : callee.rank ≤ row.rank → satisfies (some v) callee.post) :
    replyFits (row.plan table policy) (.call name) (response v) := by
  by_cases le : callee.rank ≤ row.rank
  · have h := result le
    cases p : callee.post with
    | none => cases v <;> simp [response, replyFits, summary, Row.plan, found, le, p]
    | some b =>
      rw [p] at h
      obtain ⟨x, eq, fitx⟩ := h
      cases eq
      simp [response, replyFits, summary, Row.plan, found, le, p]
      exact ⟨x, rfl, fitx⟩
  · cases v <;> simp [response, replyFits, summary, Row.plan, found, le]

theorem prefixesWith {policies : Row → Policy} (ok : checkWith policies table = true) :
    ∀ row n, row ∈ table → ∀ u, Prefix table row.fn n u → Inv row.fn (row.plan table (policies row)) u := by
  apply Solver.CallGraph.bottomUp Row.rank
  intro row n prior shorter mem u run
  have checked := List.all_eq_true.mp ok row mem
  have progress {m f} (lt : m < n) (path : Prefix table row.fn m (.running f)) (resolve) :=
    next_sound resolve checked (.inl rfl) (shorter row rfl m lt mem _ path)
  cases run with
  | start entry => exact init_sound checked entry
  | arbitrary v path body arbitrary =>
    exact arbitrary_sound v (shorter row rfl _ (Nat.lt_succ_self _) mem _ path) body arbitrary
  | @ret _ m f resolve v path step =>
    have out := progress (by omega) path resolve
    rw [step] at out
    exact out
  | @tau _ m f resolve y path step =>
    have out := progress (by omega) path resolve
    rw [step] at out
    exact out
  | @vis _ m f resolve req k res path step free =>
    have out := progress (by omega) path resolve
    rw [step] at out
    exact out res (externalFits free res)
  | @call _ m f resolve name k callee j v path step found child =>
    have out := progress (by omega) path resolve
    rw [step] at out
    have result : callee.rank ≤ row.rank → satisfies (some v) callee.post := by
      have inside := List.mem_of_find?_eq_some found
      intro le
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact (prior callee lt j inside _ child)
      · exact (shorter callee eq j (by omega) inside _ child)
    exact out _ (callFits found result)

theorem prefixes (ok : checkTable table = true) :
    ∀ row n, row ∈ table → ∀ u, Prefix table row.fn n u → Inv row.fn (row.plan table) u :=
  prefixesWith (policies := fun _ => {}) ok

/-- Same selector contract on the hardware machine, plus a second proof
covering returning calls on the supplied SSA bodies and arbitrary replies
for every other external effect. -/
def Certified (fn : Fn) (table : Table) : Prop :=
  Dispatch.Verified fn false ∧ ∀ n u, Prefix table fn n u → Dispatch.safe u

theorem compose {root : Row} {rest : Table}
    (checked : (root.selectors && checkTable (root :: rest)) = true) :
    Certified root.fn (root :: rest) := by
  obtain ⟨required, ok⟩ := Bool.and_eq_true_iff.mp checked
  have mem : root ∈ root :: rest := List.mem_cons_self
  exact ⟨verifiedPlan (List.all_eq_true.mp ok root mem) (.inl rfl) required,
    fun n u run => safe (cs := root.plan (root :: rest)) required (prefixes ok root n mem u run)⟩

/-- The phase is a property of the remaining instruction suffix. Hardware
transitions on other CPUs can interleave without changing this projection. -/
def Late (cs : Plan) : Control → Prop
  | .running f => ∀ marked, cs.policy.ordered = some marked →
    quiet cs marked f.block.label f.block.term f.block.body = true
  | _ => True

private theorem jumpLate {l : String} {b : Block}
    (ok : checkPlan fn cs = true) (same : f.fn = fn)
    (h : Holds f.rt e) (hg : Implies f.rt g)
    (out : exitOK cs f.block.label e g f.block.term = true)
    (run : finish f.rt f.fn.ret f.block.term = some (.jump l))
    (found : f.fn.blocks.find? (·.label == l) = some b)
    (late : Late cs (.running f)) :
    Late cs (.running ⟨f.fn, b, f.rt.arrive f.block.label⟩) := by
  intro marked mode
  obtain ⟨_, go, _⟩ := jumpDest h hg out run
  have live : active cs f.block.label l = true := by
    unfold active
    unfold arrives at go
    cases shared : cs.uniform <;> rw [shared] at go
    · obtain ⟨cut, mem, hit⟩ := List.any_eq_true.mp go
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
        ⟨cut, mem, (Bool.and_eq_true_iff.mp hit).1⟩))
    · simp
  have label := List.find?_some found
  simp only [beq_iff_eq] at label
  have nextMark := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (late marked mode)).2 l (SSA.jump run)
  have blocks := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  unfold phaseOK at blocks
  rw [mode, ← same] at blocks
  simpa [label, show l ∈ marked by simpa [live] using nextMark] using
    List.all_eq_true.mp blocks b (List.mem_of_find?_eq_some found)

def Allows (pol : Policy) : EffectRequest → Prop
  | .storePoison .. => pol.readOnly = false ∧ pol.definedStores = false
  | .store .. => pol.readOnly = false
  | _ => True

/-- At a visible write every continuation enters the write phase.
Callee returns and internal steps preserve it. A read cannot start in it. -/
def Phases (cs : Plan) (x : Control) : Outcome → Prop
  | .ret _ => True
  | .tau y => Late cs x → Late cs y
  | .vis req k => Allows cs.policy req ∧ match req with
    | .store .. | .storePoison .. => ∀ res, Late cs (k res)
    | .load .. => cs.policy.ordered.isSome = true → ¬Late cs x
    | _ => ∀ res, Late cs x → Late cs (k res)

private theorem effectsNext (resolve : Resolve) (ok : checkPlan fn cs = true)
    (inv : Inv fn cs (.running f)) : Phases cs (.running f) (next resolve f) := by
  obtain ⟨same, a, g, h, hg, checked⟩ := inv
  have fail (why) : Phases cs (.running f) (fault why) := ⟨trivial, fun _ _ => trivial⟩
  unfold next
  cases body : f.block.body with
  | nil =>
    rw [body, replay] at checked
    dsimp only
    split
    · exact fail _
    split
    · exact fail _
    · trivial
    split
    · exact fail _
    exact jumpLate ok same h.1 hg checked (by assumption) (by assumption)
  | cons st rest =>
    rw [body, replay, Bool.and_eq_true] at checked
    have tail (t : Rt) (late : Late cs (.running f)) : Late cs (resume f rest t) := by
      intro marked mode
      have q := late marked mode
      simp only [body, quiet, List.all_cons, Bool.and_eq_true] at q
      exact Bool.and_eq_true_iff.mpr ⟨q.1.2, q.2⟩
    dsimp only
    split
    · split
      · exact tail _
      · exact fail _
    obtain ⟨name, i⟩ := st
    cases i <;> try exact fail _
    case call c outside =>
      dsimp only
      split
      · refine ⟨trivial, ?_⟩
        intro res
        cases res <;> cases c.ret <;> first | exact tail _ | exact fun _ => trivial
      · exact fail _
    case load =>
      dsimp only
      split
      · refine ⟨trivial, ?_⟩
        intro enabled late
        obtain ⟨marked, mode⟩ := Option.isSome_iff_exists.mp enabled
        have bad := late marked mode
        simp [quiet, body, nonLoad] at bad
      · exact fail _
    case store ty ptr v al outside =>
      have allowed := checked.1
      simp only [storeOK, Bool.and_eq_true, Bool.not_eq_true'] at allowed
      have done : Late cs (resume f rest f.rt) := by
        intro marked mode
        simpa [mode] using allowed.2
      dsimp only
      split
      · exact ⟨allowed.1.1, fun res => by cases res <;> first | exact done | trivial⟩
      · have off : cs.policy.definedStores = false := by
          cases defn : cs.policy.definedStores with
          | false => rfl
          | true =>
            have value := allowed.1.2
            simp [defn] at value
            obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp value
            obtain ⟨_, hx, _⟩ := operand h.1 eq
            simp_all
        exact ⟨⟨allowed.1.1, off⟩, fun res => by cases res <;> first | exact done | trivial⟩
      · exact fail _

variable {s t : Hardware.System p d} {l : Label}

private def Transition (cs : Plan) (x : Control) (l : Label) (y : Control) : Prop :=
  (cs.policy.ordered.isSome = true → Late cs x → AccessOrder.reads l = false ∧ Late cs y) ∧
  (AccessOrder.writes l = true → Late cs y)

private theorem selectedEffects (ok : checkPlan fn cs = true)
    (h : Inv fn cs (s.cpus c).control) (step : SSA.selected b c s l t) :
    Transition cs (s.cpus c).control l (t.cpus c).control ∧
    (cs.policy.readOnly = true → t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ ReadOnly.readLabel l) ∧
    (cs.policy.definedStores = true → ∀ a, t.memorySys.poison a = true → s.memorySys.poison a = true) := by
  cases step with
  | ret => simp [Transition, Late, setControl, ReadOnly.readLabel, AccessOrder.reads, AccessOrder.writes]
  | tau f x pc move =>
    rw [pc] at h ⊢
    have effect := effectsNext (Hardware.resolve (p := p) (d := d) b s c) ok h
    rw [move] at effect
    exact ⟨⟨fun _ late => ⟨rfl, by simpa [setControl] using effect late⟩, by simp [AccessOrder.writes]⟩,
      fun _ => ⟨rfl, rfl, trivial⟩, fun _ _ => id⟩
  | vis u f req k res label pc move handled =>
    rw [pc] at h ⊢
    have effect := effectsNext (Hardware.resolve (p := p) (d := d) b s c) ok h
    rw [move] at effect
    simp only [setControl, ↓reduceIte]
    cases handled with
    | read =>
      exact ⟨⟨fun on late => (effect.2 on late).elim, by simp [AccessOrder.writes]⟩,
        fun _ => ⟨rfl, rfl, trivial⟩, fun _ _ => id⟩
    | write =>
      refine ⟨⟨fun _ _ => ⟨rfl, effect.2 _⟩, fun _ => effect.2 _⟩,
        fun ro => (Bool.noConfusion (effect.1.symm.trans ro)), ?_⟩
      intro _ a
      simp only [DMA.store, DMA.mark]
      split <;> simp
    | writePoison | ioPoison =>
      exact ⟨⟨fun _ _ => ⟨rfl, effect.2 _⟩, fun _ => effect.2 _⟩,
        fun ro => Bool.noConfusion (effect.1.1.symm.trans ro),
        fun defn => Bool.noConfusion (effect.1.2.symm.trans defn)⟩
    | fault =>
      exact ⟨⟨fun _ late => ⟨rfl, effect.2 _ late⟩, by simp [AccessOrder.writes]⟩,
        fun _ => ⟨rfl, rfl, trivial⟩, fun _ _ => id⟩
    | io =>
      rename_i dev a bank queue space route issue
      simp only [Bus.Access.event, space]
      cases w : a.write <;> simp only [Hardware.request, w, Bool.false_eq_true, ↓reduceIte] at effect ⊢
      · exact ⟨⟨fun on late => (effect.2 on late).elim, by simp [AccessOrder.writes]⟩,
          fun _ => by simp [ReadOnly.readLabel], fun _ _ => id⟩
      · exact ⟨⟨fun _ _ => ⟨rfl, effect.2 _⟩, fun _ => effect.2 _⟩,
          fun ro => Bool.noConfusion (effect.1.symm.trans ro), fun _ _ => id⟩

def LocalPost (cs : Plan) (x : Control) : Prop :=
  (cs.selectors = true → Dispatch.safe x) ∧
  (cs.policy.definedStores = true → DefinedStores.NoPoison x) ∧
  (∀ v, x = .halted v → satisfies (some v) cs.post) ∧
  ∀ f, x = .running f → ∀ resolve, Phases cs x (next resolve f)

private theorem observe (ok : checkPlan fn cs = true) {x : Control} (h : Inv fn cs x) :
    LocalPost cs x := by
  refine ⟨fun on => safe on h, ?_, ?_, ?_⟩
  · intro on
    cases x with
    | running f =>
      intro resolve addr w k bad
      have effect := effectsNext resolve ok h
      rw [bad] at effect
      exact Bool.noConfusion (effect.1.2.symm.trans on)
    | _ => trivial
  · rintro v rfl
    exact h
  · rintro f rfl resolve
    exact effectsNext resolve ok h

/-- The substitution supplies an arbitrary CPU, runtime and argument
vector. The only entry premise is the emitted body's word ABI. -/
structure Input where
  cpu : CpuId
  args : List Word
  rt : Rt

def interface (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (fn : Fn) (cs : Plan) :
    Solver.CallGraph.Summary (DMA.platform (platform p) d) Input where
  rely _ _ := True
  contract x _ := {
    pre s := fn.params.length = x.args.length ∧ enter fn x.args x.rt = some (s.cpus x.cpu).control
    post s := LocalPost cs (s.cpus x.cpu).control ∧
      (cs.policy.readOnly = true → (ReadOnly.contract p d b x.cpu).post s) ∧
      (cs.policy.ordered.isSome = true → (AccessOrder.contract p d b x.cpu fn).post s)
    rely _ _ := True
    guarantee s t := cs.policy.definedStores = true →
      (DefinedStores.contract p d b x.cpu fn).guarantee s t
    traceSafe _ := True }

private theorem orderPost (ok : checkPlan fn cs = true)
    (bits : cs.bits = fn.ret.bits ∨ cs.post = none)
    (inv : Inv fn cs (s.cpus c).control) (on : cs.policy.ordered.isSome = true) :
    (AccessOrder.contract p d b c fn).post s := by
  intro label t step write u path l' z read
  have late := (selectedEffects ok inv step).1.2 write
  have after := Reachable.invariant_induction (M := Hardware.machine p d b) (init := t)
    (Inv := fun s => Inv fn cs (s.cpus c).control ∧ Late cs (s.cpus c).control)
    ⟨selectedPreserve ok bits inv step, late⟩
    (by
      intro y event v h edge
      refine ⟨preserve ok bits h.1 edge, ?_⟩
      rcases SSA.frame edge c with same | cpu
      · rw [same]; exact h.2
      exact ((selectedEffects ok h.1 cpu).1.1 on h.2).2) u path
  exact ((selectedEffects ok after.1 read).1.1 on after.2).1

theorem interface_valid (ok : checkPlan fn cs = true) (bits : cs.bits = fn.ret.bits ∨ cs.post = none) :
    (interface p d b fn cs).Valid (Hardware.machine p d b) := by
  intro x init pre _
  have initial : Inv fn cs (init.cpus x.cpu).control :=
    init_sound ok ⟨x.args, x.rt, pre⟩
  have inv := Reachable.invariant_induction (M := Hardware.machine p d b) (init := init)
    (Inv := fun s => Inv fn cs (s.cpus x.cpu).control) initial
    (fun _ _ _ h step => preserve ok bits h step)
  refine ⟨pre, ?_, ?_, fun _ _ _ => trivial⟩
  · intro a _ z reached _ on label step
    exact (selectedEffects ok (inv a reached) (b := b) step).2.2 on
  intro a reached
  refine ⟨observe ok (inv a reached), ?_, ?_⟩
  · intro on label t step
    exact (selectedEffects ok (inv a reached) (b := b) step).2.1 on
  exact orderPost ok bits (inv a reached)

/-- Original per-invocation memory contracts permit any argument count.
The empty entry environment assumes nothing about missing registers. -/
def localPlan (cuts : Cert) (pol : Policy) : Plan :=
  { cuts, selectors := false, policy := pol }

def checkLocal (fn : Fn) (cuts : Cert) (pol : Policy) : Bool :=
  edge cuts "" "entry" [] && checkPlan fn (localPlan cuts pol)

private theorem localReach {cuts : Cert} {pol : Policy}
    (ok : checkLocal fn cuts pol = true) (start : DefinedStores.Entry fn (s.cpus c).control)
    (path : Reachable (Hardware.machine p d b) s t) :
    Inv fn (localPlan cuts pol) (t.cpus c).control := by
  obtain ⟨go, checked⟩ := Bool.and_eq_true_iff.mp ok
  refine Reachable.invariant_induction (M := Hardware.machine p d b) (init := s)
    (Inv := fun u => Inv fn (localPlan cuts pol) (u.cpus c).control) ?_
    (fun _ _ _ inv step => preserve checked (.inr rfl) inv step) t path
  obtain ⟨args, r, run⟩ := start
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at run
  obtain ⟨a, found, pc⟩ := run
  rw [← pc]
  exact enterCut checked (e := []) go found (fun _ => trivial) rfl rfl

/-- Project both original contracts from one policy check. Neither
projection requires an ABI length premise or a defined-load guarantee. -/
theorem localContracts {cuts : Cert} {pol : Policy} (ok : checkLocal fn cuts pol = true) :
    (pol.definedStores = true → DefinedStores.Verified fn ⟨[], false⟩) ∧
    (pol.ordered.isSome = true → AccessOrder.Verified fn) := by
  have checked := (Bool.and_eq_true_iff.mp ok).2
  constructor
  · intro on p d b c s start _
    refine ⟨start, ?_, ?_, fun _ _ _ => trivial⟩
    · intro a _ z path _ label step
      exact (selectedEffects checked (localReach ok start path) (b := b) step).2.2 on
    · intro a path
      exact (observe checked (localReach ok start path)).2.1 on
  · intro on p d b c s start
    refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
    intro a path
    exact orderPost checked (.inr rfl) (localReach ok start path) on

/-- A policy attaches to the root body. A name collision only adds
obligations, and does not supply any fact about an unchecked body. -/
def policies (root : Row) (pol : Policy) (row : Row) : Policy :=
  if row.fn.name == root.fn.name then pol else {}

def checkEffects (root : Row) (rest : Table) (pol : Policy) : Bool :=
  checkWith (policies root pol) (root :: rest)

def EffectsCertified (root : Row) (rest : Table) (pol : Policy) : Prop :=
  let cs := root.plan (root :: rest) pol
  (∀ p d b, (interface p d b root.fn cs).Valid (Hardware.machine p d b)) ∧
  ∀ n u, Prefix (root :: rest) root.fn n u → LocalPost cs u

theorem certifyEffects {root : Row} {rest : Table} {pol : Policy}
    (checked : checkEffects root rest pol = true) : EffectsCertified root rest pol := by
  have mem : root ∈ root :: rest := List.mem_cons_self
  have ok : checkPlan root.fn (root.plan (root :: rest) pol) = true := by
    simpa [policies] using List.all_eq_true.mp checked root mem
  refine ⟨fun _ _ _ => interface_valid ok (.inl rfl), ?_⟩
  intro n u run
  apply observe ok
  simpa [policies] using prefixesWith (policies := policies root pol) checked root n mem u run

/-- A binary consumer must supply both simulations, the entry binding
and reflection of its own observation through the two state relations. -/
theorem EffectsCertified.linked {root : Row} {rest : Table} {pol : Policy}
    (cert : EffectsCertified root rest pol)
    {P Q : Platform} {binary : MachineSemantics P} {graph : MachineSemantics Q}
    {a z : Label → Option Label} (lift : ForwardSim binary graph a)
    (bind : ForwardSim graph (Hardware.machine p d b) z)
    {start mid init} (first : lift.rel start mid) (second : bind.rel mid init)
    (x : Input)
    (entry : ((interface p d b root.fn (root.plan (root :: rest) pol)).contract x init).pre init)
    {goal : MachineState P → Prop}
    (reflect : ∀ u v w, lift.rel u v → bind.rel v w →
      ((interface p d b root.fn (root.plan (root :: rest) pol)).contract x init).post w → goal u) :
    ∀ u, Reachable binary start u → goal u :=
  Solver.CallGraph.compose lift bind (cert.1 p d b x init entry trivial) first second reflect

end Klean.Llvm.Reduced
