import Solver.Llvm.Address
import Solver.EndToEnd.SSA
import Solver.EndToEnd.Dispatch

/-! Sparse forward replay for defined selectors on the emitted SSA machine.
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
  | .glob _ => exactWord 0
  | _ => none

variable {r t : Rt} {e : Env} {v : Val} {w x y : Nat}

theorem read_sound (h : Holds r e) (w : Nat) (v : Val) :
    satisfies (evalScalar r w v) (read e w v) := by
  cases v <;> first | exact h _ | trivial | exact ⟨_, rfl, Nat.le_refl _, Nat.le_refl _⟩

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

def binary (op : BinOp) (fl : Flags) (m : Nat) (a b : Span) : Value :=
  if op == .and && b.lo == b.hi then
    some (some (reduce ⟨⟨0, a.hi⟩, [.bits 0 b.hi]⟩).unsigned)
  else if op == .add && checkedAdd fl m a b then
    some (some ⟨a.lo + b.lo, a.hi + b.hi⟩)
  else if opSafeWide op fl m || shiftOK op fl m b then some none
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
    have good : evalBinop op fl w x y ≠ none := by
      rcases Bool.or_eq_true_iff.mp ok with wide | shift
      · exact evalBinop_ne_none_of_opSafeWide _ _ _ _ _ wide
      · exact shift_sound hy shift x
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

def inferValue (a : State) : Instr → Value
  | .phi ty inc => do
    let (p, src) ← a.source
    let (v, _) ← inc.find? (·.2 == p)
    read src ty.bits v
  | .binop op fl w x y => do
    let m := width w
    let u ← read a.regs m x
    let v ← read a.regs m y
    binary op fl m (clip m u) (clip m v)
  | .icmp _ w x y => do
    let _ ← read a.regs (width w) x
    let _ ← read a.regs (width w) y
    some (some ⟨0, 1⟩)
  | .select c ty x y => do
    let _ ← read a.regs 1 c
    let _ ← read a.regs ty.bits x
    let _ ← read a.regs ty.bits y
    some none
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
  | .freeze .. | .alloca .. => some none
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
    case icmp =>
      obtain ⟨_, hu, _, hv, rfl⟩ := fact
      obtain ⟨_, hx, _⟩ := operand h.1 hu
      obtain ⟨_, hy, _⟩ := operand h.1 hv
      unfold width at hx hy
      simp only [applyInstr, hx, hy, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.some.injEq] at run
      subst t
      apply bind
      repeat' split
      all_goals simp [fit, Span.has]
    case select =>
      obtain ⟨_, hc, _, hu, _, hv, rfl⟩ := fact
      obtain ⟨_, hx, _⟩ := operand h.1 hu
      obtain ⟨_, hy, _⟩ := operand h.1 hv
      obtain ⟨_, he, _⟩ := operand h.1 hc
      simp [applyInstr, hx, hy, he] at run
      subst t
      exact bind _ trivial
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
      · simp [applyInstr, eq] at run
        subst t
        exact bind _ trivial
      · simp [applyInstr, eq, Option.bind_eq_some_iff] at run
        obtain ⟨x, _, rfl⟩ := run
        exact bind _ trivial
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
    (ok : Dispatch.supported i = true) (run : applyInstr r name i = some t)
    (ne : name ≠ some m) : t.get m = r.get m := by
  have bind (v : Scalar) : (r.bindResult name v).get m = r.get m := by
    cases name with
    | none => rfl
    | some n => exact other v (fun e => ne (congrArg some e.symm))
  cases i <;> simp only [Dispatch.supported, Bool.false_eq_true] at ok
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

private theorem advance_sound (h : Valid r a) (ok : Dispatch.supported st.body = true)
    (run : applyInstr r st.result st.body = some t) : Valid t (advance a st) := by
  refine ⟨update h (fun _ => keep ok run) ?_, ?_⟩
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
  let .icmp .ult w (.reg n) (.int _ k) := st.body | none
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
    simp only [applyInstr, evalScalar, hx, Option.bind_eq_bind, Option.bind_some,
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

def exitOK (cs : Cert) (p : String) (e : Env) (g : Option Test) (term : Term) : Bool :=
  match term with
  | .cbr c yes no => (read e 1 c).isSome &&
    edge cs p yes (refineTrue e g c) && edge cs p no e
  | .switch v .. => (read e 64 v).isSome && (SSA.targets term).all fun l => edge cs p l e
  | .br l => edge cs p l e
  | .ret .. => true
  | _ => false

def replay (cs : Cert) (p : String) (term : Term) (a : State) (g : Option Test) :
    List Stmt → Bool
  | [] => exitOK cs p a.regs g term
  | st :: rest => Dispatch.supported st.body &&
    replay cs p term (advance a st) (testOf a st) rest

def start (d : Cut) : State := ⟨d.regs, some (d.pred, d.regs)⟩

def check (fn : Fn) (cs : Cert) : Bool :=
  edge cs "" "entry" (fn.params.map fun p => (p.1, none)) &&
  cs.all fun d =>
    match fn.blocks.find? (·.label == d.label) with
    | none => false
    | some b => replay cs b.label b.term (start d) none b.body

variable {fn : Fn} {cs : Cert} {f : Frame} {g : Option Test}

def Inv (fn : Fn) (cs : Cert) : Control → Prop
  | .running f => f.fn = fn ∧ ∃ a g, Valid f.rt a ∧ Implies f.rt g ∧
    replay cs f.block.label f.block.term a g f.block.body = true
  | _ => True

private theorem enterCut {p l : String} {b : Block}
    (ok : check fn cs = true) (go : edge cs p l e = true)
    (found : fn.blocks.find? (·.label == l) = some b)
    (h : Holds r e) (hp : r.pred = p) (src : r.phiRegs = none) :
    Inv fn cs (.running ⟨fn, b, r⟩) := by
  obtain ⟨d, mem, hit⟩ := List.any_eq_true.mp go
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  have regs := subset_sound h hit.2
  have prev : r.phiSource = r := by cases r; simp_all [Rt.phiSource]
  have body := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 d mem
  rw [hit.1.2, found] at body
  exact ⟨rfl, start d, none, ⟨regs, hp.trans hit.1.1.symm, prev.symm ▸ regs⟩, trivial, body⟩

private theorem init_sound {u : Control} (ok : check fn cs = true)
    (entry : Dispatch.entry fn u) : Inv fn cs u := by
  obtain ⟨args, r, len, run⟩ := entry
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at run
  obtain ⟨b, found, rfl⟩ := run
  apply enterCut ok (Bool.and_eq_true_iff.mp ok).1 found _ rfl rfl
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

private theorem jump_sound {l : String} {b : Block}
    (ok : check fn cs = true) (same : f.fn = fn) (h : Holds f.rt e) (hg : Implies f.rt g)
    (out : exitOK cs f.block.label e g f.block.term = true)
    (run : finish f.rt f.fn.ret f.block.term = some (.jump l))
    (found : f.fn.blocks.find? (·.label == l) = some b) :
    Inv fn cs (.running ⟨f.fn, b, f.rt.arrive f.block.label⟩) := by
  rw [same] at found ⊢
  suffices ∃ dst, edge cs f.block.label l dst = true ∧ Holds f.rt dst by
    obtain ⟨dst, go, holds⟩ := this
    exact enterCut ok go found (r := f.rt.arrive f.block.label) holds rfl rfl
  have target := SSA.jump run
  cases eq : f.block.term <;> rw [eq] at target out run <;>
    simp only [exitOK, Bool.and_eq_true, Bool.false_eq_true] at out
  case ret => contradiction
  case br =>
    simp [SSA.targets] at target
    exact ⟨e, target.symm ▸ out, h⟩
  case switch => exact ⟨e, List.all_eq_true.mp out.2 l target, h⟩
  case cbr =>
    simp [finish, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, rfl⟩ := run
    split
    · exact ⟨e, out.2, h⟩
    · rename_i nz
      exact ⟨_, out.1.2, refine_sound h hg hx nz⟩

private def After (P : Control → Prop) : Outcome → Prop
  | .ret _ => True
  | .tau y => P y
  | .vis _ k => ∀ a, P (k a)

private theorem next_sound (resolve : Resolve) (ok : check fn cs = true)
    (inv : Inv fn cs (.running f)) : After (Inv fn cs) (next resolve f) := by
  obtain ⟨same, a, g, h, hg, checkBody⟩ := inv
  have failed (why) : After (Inv fn cs) (fault why) := fun _ => trivial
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
      | done => trivial
      | jump dest =>
        dsimp only
        cases found : f.fn.blocks.find? (·.label == dest) with
        | none => exact failed _
        | some b => exact jump_sound ok same h.1 hg checkBody move found
  | cons st rest =>
    rw [body, replay, Bool.and_eq_true] at checkBody
    obtain ⟨valid, tail⟩ := checkBody
    dsimp only
    split
    · cases step : applyInstr f.rt st.result st.body with
      | none => exact failed _
      | some t =>
        exact ⟨same, advance a st, testOf a st, advance_sound h valid step,
          test_sound h step, tail⟩
    · rename_i outside
      obtain ⟨name, i⟩ := st
      cases i <;> simp only [internal, Dispatch.supported, not_true_eq_false,
        Bool.false_eq_true] at outside valid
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
          intro res
          cases res <;> first | exact resumeLoad _ | trivial
      case store ty ptr v al =>
        have resumeStore : Inv fn cs (resume f rest f.rt) :=
          ⟨same, advance a ⟨name, .store ty ptr v al⟩, none,
            ⟨update h (fun _ _ => rfl) (fun _ _ => trivial), trivial⟩, trivial, tail⟩
        dsimp only
        cases ac : access resolve f.rt ty ptr <;> cases val : evalScalar f.rt ty.bits v <;>
          try exact failed _
        rename_i pair x
        cases x <;> intro res <;> cases res <;> first | exact resumeStore | trivial

variable {p : Platform} {d : DeviceSpec} {b : Hardware.Binding} {c : CpuId}

theorem preserve (ok : check fn cs = true) {s u : Hardware.System p d} {l : Label}
    (h : Inv fn cs (s.cpus c).control) (step : (Hardware.machine p d b).step s l u) :
    Inv fn cs (u.cpus c).control := by
  rcases SSA.frame step c with eq | run
  · rw [eq]; exact h
  cases run with
  | ret => simp [setControl, Inv]
  | tau f y pc move =>
    rw [pc] at h
    have out := next_sound (Hardware.resolve (p := p) (d := d) b s c) ok h
    rw [move] at out
    simpa [setControl, After] using out
  | vis t f req cont res l pc move _ =>
    rw [pc] at h
    have out := next_sound (Hardware.resolve (p := p) (d := d) b s c) ok h
    rw [move] at out
    simpa [setControl] using out res

private theorem safe {u : Control} (h : Inv fn cs u) : Dispatch.safe u := by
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
    all_goals rw [eq] at body; simp only [exitOK, Bool.and_eq_true] at body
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
    (fn : Fn) (cs : Cert) : View (Hardware.machine p d b) :=
  View.product
    (component _ fun w s => match (s.cpus c).control with
      | .running f => f.fn = fn ∧ replay cs f.block.label f.block.term w.1 w.2 f.block.body = true
      | _ => True)
    (component _ fun w s => match (s.cpus c).control with
      | .running f => Valid f.rt w.1 ∧ Implies f.rt w.2
      | _ => True)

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
  | _ => exact ⟨fun _ => ⟨(⟨[], none⟩, none), trivial, trivial⟩, fun _ => trivial⟩

/-- Restrict the product to the diagonal and rule out forgetting on a
checked step. Each transition has witnesses on the actual hardware step. -/
def checkedView (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (ok : check fn cs = true) : View (Hardware.machine p d b) :=
  let v := product p d b c fn cs
  { AbsState := Witness
    represents := fun w => v.represents (some w, some w)
    transfer := fun x l y => v.transfer (some x, some x) l (some y, some y)
    sim := by
      intro a s l u rep step
      have h := (represented (b := b) (fn := fn) (cs := cs) (c := c) s).mpr ⟨a, rep⟩
      obtain ⟨w, hw⟩ := (represented (b := b) u).mp (preserve ok h step)
      exact ⟨w, ⟨⟨s, u, rep.1, step, hw.1⟩, ⟨s, u, rep.2, step, hw.2⟩⟩, hw⟩ }

theorem verified (ok : check fn cs = true) : Dispatch.Verified fn false := by
  intro p d b c init entry _
  refine ⟨entry, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  obtain ⟨a, ha⟩ := (represented (b := b) init).mp (init_sound ok entry)
  refine (checkedView p d b c ok).sound_reachable (a₀ := a) (Inv := fun _ => True)
    ha trivial (fun _ _ _ _ _ => trivial) ?_
  intro w s _ hs
  exact safe ((represented (fn := fn) (cs := cs) (b := b) (c := c) s).mpr ⟨w, hs⟩)

end Klean.Llvm.Reduced
