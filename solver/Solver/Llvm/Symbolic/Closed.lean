import Solver.Llvm.Symbolic.Call

/-!
# Automatic closure of direct call chains

`select` keeps, in callee-first order, each function whose paths can be shown
to reach a return using only the signatures of functions already kept.
`verified` discharges those signatures with the callee bodies, so the result
has no contract premise: every answered call is the execution of a selected
body (`Solver.Llvm.Symbolic.Call`).

The walk tracks which registers hold a defined word and its width. It follows
every branch and switch case, so it covers acyclic control flow over integers,
and pointers which are compared or passed on. Scalar intrinsics are accepted
when their operands are defined and no operand can request poison, and `freeze`
when its operand is defined. Memory, assembly, indirect calls, recursion and
operations which can trap or produce poison are rejected.

The statement is about the emitted SSA. Parameter and return attributes are
not part of that syntax. A call is one atomic step of `Effect.machine`;
refining it into stack frames, and relating the SSA to linked bytes, remain
linking obligations.
-/
namespace Klean.Llvm.Symbolic.Closed
open Effect Solver.Core Klean.Llvm.Symbolic.Call

/-- Registers known to hold a word of at most the given width. -/
abbrev Regs := List (String × Nat)

/-- Abstract counterpart of the register file, the pending phi snapshot and the
predecessor label. -/
structure Abs where
  pred : String
  regs : Regs
  phi : Option Regs := none

def Typed (g : Regs) (r : Rt) : Prop :=
  ∀ n w, g.lookup n = some w → ∃ x, r.get n = some (.word x) ∧ x < 2 ^ w

structure Holds (a : Abs) (r : Rt) : Prop where
  pred : r.pred = a.pred
  regs : Typed a.regs r
  phi : match a.phi with
    | none => r.phiRegs = none
    | some g => ∃ old, r.phiRegs = some old ∧ Typed g { r with regs := old }

/-- An operand which evaluates to a word below `2 ^ bits`. -/
def operand (g : Regs) (bits : Nat) : Val → Bool
  | .reg n => match g.lookup n with
    | some w => decide (w ≤ bits)
    | none => false
  | .int _ _ | .null => true
  | _ => false

def literal (bits : Nat) : Val → Option Word
  | .int _ v => some (mask bits v)
  | _ => none

/-- Operators which cannot trap or produce poison without flags, given the
stated restriction on a literal right operand. -/
def total (op : BinOp) (bits : Nat) (rhs : Val) : Bool :=
  match op with
  | .add | .sub | .mul | .and | .or | .xor => true
  | .shl | .lshr | .ashr => match literal bits rhs with
    | some k => decide (k % 2 ^ bits < bits)
    | none => false
  | .udiv | .urem => match literal bits rhs with
    | some k => decide (k % 2 ^ bits ≠ 0)
    | none => false
  | .sdiv | .srem => false

def plain (fl : Flags) : Bool := !fl.nsw && !fl.nuw && !fl.exact && !fl.disjoint

def bind (a : Abs) (name : Option String) (w : Nat) : Abs :=
  match name with
  | some n => { a with regs := (n, w) :: a.regs }
  | none => a

def arguments (g : Regs) : List (String × Ty) → List Val → Bool
  | [], [] => true
  | p :: ps, v :: vs => operand g p.2.bits v && arguments g ps vs
  | _, _ => false

/-- Scalar intrinsics which yield a word for all defined operands. The flag of
`ctlz`, `cttz` and `abs` must be a literal false, which excludes poison. -/
def scalar (g : Regs) (op : ScalarOp) (w : Nat) : List Val → Bool
  | [x] => match op with
    | .reverse _ | .count .population => operand g w x
    | _ => false
  | [x, y] => match op with
    | .limit .. => operand g w x && operand g w y
    | .count .leading | .count .trailing | .abs =>
      operand g w x && literal w y == some 0
    | _ => false
  | [x, y, z] => match op with
    | .funnelShift _ => operand g w x && operand g w y && operand g w z
    | _ => false
  | _ => false

variable (env : String → Option Fn)

def step (a : Abs) (s : Stmt) : Option Abs :=
  match s.body with
  | .binop op fl w x y =>
    if plain fl && decide (0 < w) && total op w y && operand a.regs w x && operand a.regs w y then
      some (bind a s.result w) else none
  | .icmp _ ty x y =>
    if decide (0 < ty.bits) && operand a.regs ty.bits x && operand a.regs ty.bits y then
      some (bind a s.result 1) else none
  | .select c ty t f =>
    if operand a.regs 1 c && operand a.regs ty.bits t && operand a.regs ty.bits f then
      some (bind a s.result ty.bits) else none
  | .zext fw tw v nneg =>
    if !nneg && decide (fw ≤ tw) && operand a.regs fw v then some (bind a s.result tw) else none
  | .sext fw tw v =>
    if operand a.regs fw v then some (bind a s.result tw) else none
  | .trunc fw tw v fl =>
    if !fl.nsw && !fl.nuw && operand a.regs fw v then some (bind a s.result tw) else none
  | .phi ty inc =>
    match inc.find? (fun e => e.2 == a.pred) with
    | none => none
    | some (v, _) =>
      let source := a.phi.getD a.regs
      if operand source ty.bits v then
        some { bind a s.result ty.bits with phi := some source } else none
  | .freeze ty v =>
    if operand a.regs ty.bits v then some (bind a s.result ty.bits) else none
  | .call c =>
    match c.callee, scalarCall c with
    | .fn _, some (op, w) =>
      if scalar a.regs op w c.args then some (bind a s.result w) else none
    | .fn n, none =>
      match env n with
      | none => none
      | some g =>
        if arguments a.regs g.params c.args && ((c.ret.getD .void).bits == g.ret.bits) then
          match c.ret with
          | none => some a
          | some t => if t.bits ≤ 64 then some (bind a s.result t.bits) else none
        else none
    | _, _ => none
  | _ => none

def body (a : Abs) : List Stmt → Option Abs
  | [] => some a
  | s :: rest => (step env a s).bind (body · rest)

/-- Follow every path from `label`, at most `fuel` blocks long. -/
def walk (f : Fn) : Nat → Abs → String → Bool
  | 0, _, _ => false
  | fuel + 1, a, label =>
    match f.blocks.find? (fun b => b.label == label) with
    | none => false
    | some blk =>
      match body env a blk.body with
      | none => false
      | some out =>
        let next := walk f fuel ⟨blk.label, out.regs, none⟩
        match blk.term with
        | .ret (some v) => operand out.regs f.ret.bits v
        | .ret none => true
        | .br t => next t
        | .cbr c t e => operand out.regs 1 c && next t && next e
        | .switch v d cases =>
          operand out.regs 64 v && next d && cases.all fun c => next c.target
        | _ => false

def entryRegs (f : Fn) : Regs := f.params.map fun p => (p.1, p.2.bits)

def checkFn (f : Fn) : Bool := walk env f f.blocks.length ⟨"", entryRegs f, none⟩ "entry"

/-- Arguments of the declared arity and widths. -/
def Fits : List (String × Ty) → List Word → Prop
  | [], [] => True
  | p :: ps, x :: xs => x < 2 ^ p.2.bits ∧ Fits ps xs
  | _, _ => False

/-! ## Soundness of the walk -/

theorem get_set (r : Rt) (n m : String) (v : Scalar) :
    (r.set n v).get m = if m = n then some v else r.get m := by
  by_cases h : m = n
  · subst m; simp [Rt.set, Rt.get]
  · have other : (n == m) = false := by simp [Ne.symm h]
    simp only [Rt.set, Rt.get, List.find?_cons, other, h, ↓reduceIte, List.find?_filter]
    congr 2
    funext x
    by_cases e : x.1 = m
    · simp [e, h]
    · simp [e]

theorem Typed.set {g : Regs} {r : Rt} (ok : Typed g r) {n : String} {w : Nat} {x : Word}
    (fits : x < 2 ^ w) : Typed ((n, w) :: g) (r.set n (.word x)) := by
  intro m k found
  rw [get_set]
  by_cases h : m = n
  · subst m
    simp only [List.lookup_cons_self, Option.some.injEq] at found
    exact ⟨x, by simp, found ▸ fits⟩
  · have other : (m == n) = false := by simp [h]
    simp only [List.lookup_cons, other] at found
    simpa [h] using ok m k found

theorem Holds.bind {a : Abs} {r : Rt} (ok : Holds a r) (name : Option String) {w : Nat}
    {x : Word} (fits : x < 2 ^ w) : Holds (bind a name w) (r.bindResult name (.word x)) := by
  cases name with
  | none => exact ok
  | some n =>
    refine ⟨ok.pred, ok.regs.set fits, ?_⟩
    have snapshot := ok.phi
    simp only [Closed.bind] at snapshot ⊢
    cases h : a.phi with
    | none => simpa [h, Rt.bindResult, Rt.set] using snapshot
    | some g => simpa [h, Rt.bindResult, Rt.set, Typed, Rt.get] using snapshot

theorem mask_lt (w : Nat) (v : Int) : mask w v < 2 ^ w := by
  have pos : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have cast : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  unfold mask
  rw [Int.toNat_lt (Int.emod_nonneg v (Int.ne_of_gt pos)), cast]
  exact Int.emod_lt_of_pos v pos

theorem maskU_lt (w : Nat) (x : Word) : maskU w x < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

theorem operand_sound {g : Regs} {r : Rt} (typed : Typed g r) {bits : Nat} {v : Val}
    (ok : operand g bits v = true) :
    ∃ x, evalScalar r bits v = some (.word x) ∧ x < 2 ^ bits := by
  cases v with
  | reg n =>
    simp only [operand] at ok
    split at ok
    next w found =>
      obtain ⟨x, got, small⟩ := typed n w found
      exact ⟨x, got, Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right (by decide) (of_decide_eq_true ok))⟩
    next => contradiction
  | int t k => exact ⟨mask bits k, rfl, mask_lt _ _⟩
  | null => exact ⟨0, rfl, Nat.two_pow_pos _⟩
  | _ => simp [operand] at ok

theorem literal_sound {r : Rt} {bits : Nat} {v : Val} {k x : Word}
    (lit : literal bits v = some k) (got : evalScalar r bits v = some (.word x)) : x = k := by
  cases v <;> simp [literal, evalScalar] at lit got
  exact got.symm.trans lit

theorem total_sound {op : BinOp} {fl : Flags} {w : Nat} {rhs : Val} {r : Rt} {x y : Word}
    (flags : plain fl = true) (ok : total op w rhs = true)
    (got : evalScalar r w rhs = some (.word y)) (small : x < 2 ^ w) :
    ∃ z, evalBinary op fl w (.word x) (.word y) = some (.word z) ∧ z < 2 ^ w := by
  simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at flags
  obtain ⟨⟨⟨nsw, nuw⟩, exact_⟩, disjoint⟩ := flags
  have lit : ∀ k, literal w rhs = some k → y = k := fun k h => literal_sound h got
  have low : ∀ a : Nat, a % 2 ^ w < 2 ^ w := fun a => Nat.mod_lt _ (Nat.two_pow_pos w)
  have kept : x % 2 ^ w = x := Nat.mod_eq_of_lt small
  suffices ∃ z, evalBinop op fl w x y = some z ∧ z < 2 ^ w by
    obtain ⟨z, value, bound⟩ := this
    refine ⟨z, ?_, bound⟩
    cases op <;> simp [evalBinary, deferred, value]
  cases op with
  | add => exact ⟨_, by simp [evalBinop, nsw, nuw, maskU]; rfl, low _⟩
  | sub => exact ⟨_, by simp [evalBinop, nsw, nuw, maskU]; rfl, low _⟩
  | mul => exact ⟨_, by simp [evalBinop, nsw, nuw, maskU]; rfl, low _⟩
  | and => exact ⟨_, rfl, BitVec.isLt _⟩
  | or => exact ⟨_, by simp [evalBinop, disjoint]; rfl, by
      exact Nat.or_lt_two_pow (low x) (low y)⟩
  | xor => exact ⟨_, rfl, BitVec.isLt _⟩
  | shl =>
    simp only [total] at ok
    split at ok
    next k found =>
      have below : y % 2 ^ w < w := lit k found ▸ of_decide_eq_true ok
      exact ⟨_, by simp [evalBinop, nsw, nuw, Nat.not_le.mpr below, maskU]; rfl, low _⟩
    next => contradiction
  | lshr =>
    simp only [total] at ok
    split at ok
    next k found =>
      have below : y % 2 ^ w < w := lit k found ▸ of_decide_eq_true ok
      exact ⟨_, by simp [evalBinop, exact_, Nat.not_le.mpr below]; rfl,
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low x)⟩
    next => contradiction
  | ashr =>
    simp only [total] at ok
    split at ok
    next k found =>
      have below : y % 2 ^ w < w := lit k found ▸ of_decide_eq_true ok
      exact ⟨_, by simp [evalBinop, exact_, Nat.not_le.mpr below]; rfl, mask_lt _ _⟩
    next => contradiction
  | udiv =>
    simp only [total] at ok
    split at ok
    next k found =>
      have nonzero : y % 2 ^ w ≠ 0 := lit k found ▸ of_decide_eq_true ok
      exact ⟨_, by simp [evalBinop, exact_, nonzero]; rfl,
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low x)⟩
    next => contradiction
  | urem =>
    simp only [total] at ok
    split at ok
    next k found =>
      have nonzero : y % 2 ^ w ≠ 0 := lit k found ▸ of_decide_eq_true ok
      exact ⟨_, by simp [evalBinop, nonzero]; rfl,
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) (low x)⟩
    next => contradiction
  | sdiv => simp [total] at ok
  | srem => simp [total] at ok

theorem arguments_sound {g : Regs} {r : Rt} (typed : Typed g r) :
    ∀ {ps : List (String × Ty)} {vs : List Val}, arguments g ps vs = true →
      vs.length = ps.length ∧
        ∃ xs, (ps.zip vs).mapM (fun p => evalVal r p.1.2.bits p.2) = some xs ∧ Fits ps xs := by
  intro ps
  induction ps with
  | nil =>
    intro vs ok
    cases vs with
    | nil => exact ⟨rfl, [], rfl, trivial⟩
    | cons => simp [arguments] at ok
  | cons p ps ih =>
    intro vs ok
    cases vs with
    | nil => simp [arguments] at ok
    | cons v vs =>
      simp only [arguments, Bool.and_eq_true] at ok
      obtain ⟨x, got, small⟩ := operand_sound typed ok.1
      obtain ⟨length, xs, all, fits⟩ := ih ok.2
      have word : evalVal r p.2.bits v = some x := by simp [evalVal, got, Scalar.concrete]
      exact ⟨by simp [length], x :: xs, by simp [word, all], small, fits⟩

theorem reverseGroups_lt (k x n : Nat) : reverseGroups k x n < 2 ^ (k * n) := by
  induction n with
  | zero => simp [reverseGroups]
  | succ n ih =>
    rw [reverseGroups, Nat.mul_succ]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    · rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos k)

theorem literal_eval {r : Rt} {bits : Nat} {v : Val} {k : Word}
    (lit : literal bits v = some k) : evalScalar r bits v = some (.word k) := by
  cases v <;> simp [literal] at lit
  simp [evalScalar, lit]

theorem scalar_sound {g : Regs} {r : Rt} (typed : Typed g r) {op : ScalarOp} {w : Nat}
    {args : List Val} (ok : scalar g op w args = true) :
    ∃ xs z, args.mapM (evalScalar r w) = some xs ∧
      op.eval w xs = some (.word z) ∧ z < 2 ^ w := by
  have width : w < 2 ^ w := Nat.lt_two_pow_self
  match args, ok with
  | [x], ok =>
    cases op with
    | reverse kind =>
      obtain ⟨u, got, _⟩ := operand_sound typed ok
      cases kind with
      | bits =>
        exact ⟨[.word u], reverseGroups 1 u w, by simp [got], rfl,
          by simpa using reverseGroups_lt 1 u w⟩
      | bytes =>
        exact ⟨[.word u], reverseGroups 8 u (w / 8), by simp [got], rfl,
          Nat.lt_of_lt_of_le (reverseGroups_lt 8 u (w / 8))
            (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le w 8))⟩
    | count kind =>
      cases kind <;> simp only [scalar, Bool.false_eq_true] at ok
      obtain ⟨u, got, _⟩ := operand_sound typed ok
      refine ⟨[.word u], (List.range w).countP u.testBit, by simp [got], rfl,
        Nat.lt_of_le_of_lt ?_ width⟩
      exact Nat.le_trans List.countP_le_length (by simp)
    | _ => simp [scalar] at ok
  | [x, y], ok =>
    cases op with
    | limit signed high =>
      simp only [scalar, Bool.and_eq_true] at ok
      obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1
      obtain ⟨v, gotV, _⟩ := operand_sound typed ok.2
      exact ⟨[.word u, .word v], _, by simp [gotU, gotV], rfl, BitVec.isLt _⟩
    | abs =>
      simp only [scalar, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1
      have gotF := literal_eval (r := r) ok.2
      exact ⟨[.word u, .word 0], (BitVec.ofNat w u).abs.toNat, by simp [gotU, gotF],
        by simp [ScalarOp.eval, guard], BitVec.isLt _⟩
    | count kind =>
      cases kind with
      | population => simp [scalar] at ok
      | leading =>
        simp only [scalar, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1
        have gotF := literal_eval (r := r) ok.2
        by_cases zero : maskU w u = 0
        · exact ⟨[.word u, .word 0], w, by simp [gotU, gotF],
            by simp [ScalarOp.eval, BitCount.eval, guard, zero], width⟩
        · refine ⟨[.word u, .word 0], w - 1 - (maskU w u).log2, by simp [gotU, gotF],
            by simp [ScalarOp.eval, BitCount.eval, guard, zero],
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) width⟩
      | trailing =>
        simp only [scalar, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1
        have gotF := literal_eval (r := r) ok.2
        by_cases zero : maskU w u = 0
        · exact ⟨[.word u, .word 0], w, by simp [gotU, gotF],
            by simp [ScalarOp.eval, BitCount.eval, guard, zero], width⟩
        · refine ⟨[.word u, .word 0], ((List.range w).find? (maskU w u).testBit).getD w,
            by simp [gotU, gotF], by simp [ScalarOp.eval, BitCount.eval, guard, zero],
            Nat.lt_of_le_of_lt ?_ width⟩
          cases found : (List.range w).find? (maskU w u).testBit with
          | none => exact Nat.le_refl _
          | some i => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some found))
    | _ => simp [scalar] at ok
  | [x, y, z], ok =>
    cases op with
    | funnelShift left =>
      simp only [scalar, Bool.and_eq_true] at ok
      obtain ⟨u, gotU, _⟩ := operand_sound typed ok.1.1
      obtain ⟨v, gotV, _⟩ := operand_sound typed ok.1.2
      obtain ⟨n, gotN, _⟩ := operand_sound typed ok.2
      exact ⟨[.word u, .word v, .word n], _, by simp [gotU, gotV, gotN], rfl, BitVec.isLt _⟩
    | _ => simp [scalar] at ok
  | [], ok => simp [scalar] at ok
  | _ :: _ :: _ :: _ :: _, ok => simp [scalar] at ok

/-- The signature of a function as a contract: fitting arguments yield a word
of the return width. -/
def signature (g : Fn) : Klean.Llvm.Symbolic.Call.Contract :=
  ⟨Fits g.params, fun _ v => ∃ x, v = .word x ∧ x < 2 ^ g.ret.bits⟩

variable {env}
variable {prog : String → Option Fn} {calls : Calls}

/-- Each callee in scope is the linked definition and its signature may be used. -/
def Provides (env prog : String → Option Fn) (calls : Calls) : Prop :=
  ∀ n g, env n = some g → prog n = some g ∧
    ∀ args K, Fits g.params args → (∀ v, (signature g).post args v → K v) → calls n args K

theorem step_sound (provides : Provides env prog calls) {a out : Abs} {s : Stmt}
    (ok : step env a s = some out) {r : Rt} (holds : Holds a r) {rest : List Stmt}
    {Q : Rt → Prop} (next : ∀ t, Holds out t → Body prog calls t rest Q) :
    Body prog calls r (s :: rest) Q := by
  have local_ : ∀ t, site s.body = none → internal r s.body = true →
      applyInstr r s.result s.body = some t → Holds out t → Body prog calls r (s :: rest) Q := by
    intro t direct priv run typed
    simp only [Body, direct]
    exact ⟨priv, t, run, next t typed⟩
  cases kind : s.body with
  | binop op fl w x y =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨flags, positive⟩, safe⟩, left⟩, right⟩ := h
      obtain ⟨u, gotU, smallU⟩ := operand_sound holds.regs left
      obtain ⟨v, gotV, _⟩ := operand_sound holds.regs right
      obtain ⟨z, value, small⟩ := total_sound (x := u) flags safe gotV smallU
      have width : (w == 0) = false := beq_false_of_ne (Nat.ne_of_gt positive)
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, width, gotU, gotV, value]) (holds.bind _ small)
  | icmp pred w x y =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨positive, left⟩, right⟩ := h
      obtain ⟨u, gotU, _⟩ := operand_sound holds.regs left
      obtain ⟨v, gotV, _⟩ := operand_sound holds.regs right
      have width : (w == 0) = false := by
        cases w with
        | int bits => exact show (bits == 0) = false from beq_false_of_ne (Nat.ne_of_gt positive)
        | ptr => rfl
      have bit : ∀ b : Bool, (if b = true then 1 else 0) < 2 ^ 1 := by decide
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp only [applyInstr, kind, width, Bool.false_eq_true, ↓reduceIte, gotU, gotV,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl) (holds.bind _ (bit _))
  | select c ty t f =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨cond, yes⟩, no⟩ := h
      obtain ⟨b, gotC, _⟩ := operand_sound holds.regs cond
      obtain ⟨u, gotU, smallU⟩ := operand_sound holds.regs yes
      obtain ⟨v, gotV, smallV⟩ := operand_sound holds.regs no
      have small : (if b != 0 then u else v) < 2 ^ ty.bits := by split <;> assumption
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, gotC, gotU, gotV]) (holds.bind _ small)
  | zext fw tw v nneg =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨unflagged, _⟩, source⟩ := h
      obtain ⟨u, got, _⟩ := operand_sound holds.regs source
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, got, unflagged, evalZext, Scalar.map]; rfl)
        (holds.bind _ (maskU_lt _ _))
  | sext fw tw v =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next source =>
      cases ok
      obtain ⟨u, got, _⟩ := operand_sound holds.regs source
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, got, Scalar.map]; rfl) (holds.bind _ (mask_lt _ _))
  | trunc fw tw v fl =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next h =>
      cases ok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨nsw, nuw⟩, source⟩ := h
      obtain ⟨u, got, _⟩ := operand_sound holds.regs source
      exact local_ _ (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, got, nsw, nuw, evalTrunc]; rfl)
        (holds.bind _ (maskU_lt _ _))
  | phi ty inc =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next v label found =>
      split at ok <;> try contradiction
      next source =>
        cases ok
        have incoming : inc.find? (fun e => e.2 == r.pred) = some (v, label) := by
          rw [holds.pred]; exact found
        have snapshot : Typed (a.phi.getD a.regs) r.phiSource := by
          have saved := holds.phi
          cases h : a.phi with
          | none =>
            rw [h] at saved
            simpa [Rt.phiSource, saved, Typed, Rt.get] using holds.regs
          | some g =>
            rw [h] at saved
            obtain ⟨old, kept, typed⟩ := saved
            simpa [Rt.phiSource, kept, Typed, Rt.get] using typed
        obtain ⟨u, got, small⟩ := operand_sound snapshot source
        refine local_ { r.bindResult s.result (.word u) with phiRegs := some r.phiSource.regs }
          (by simp [site, kind]) (by simp [internal, kind])
          (by simp [applyInstr, kind, incoming, got]) ?_
        have bound := holds.bind s.result small
        refine ⟨bound.pred, bound.regs, r.phiSource.regs, rfl, ?_⟩
        simpa [Typed, Rt.get] using snapshot
  | freeze ty v =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next source =>
      cases ok
      obtain ⟨u, got, small⟩ := operand_sound holds.regs source
      have present : (v == Val.undef) = false := by
        cases v <;> first | rfl | simp [operand] at source
      have bound := holds.bind s.result small
      exact local_ { r.bindResult s.result (.word u) with cursor := r.cursor + 1 }
        (by simp [site, kind]) (by simp [internal, kind])
        (by simp [applyInstr, kind, present, got, Scalar.freeze, Scalar.concrete])
        ⟨bound.pred, bound.regs, bound.phi⟩
  | call c =>
    simp only [step, kind] at ok
    split at ok <;> try contradiction
    next _ op w _ intrinsic =>
      split at ok <;> try contradiction
      next h =>
        cases ok
        obtain ⟨xs, z, inputs, value, small⟩ := scalar_sound holds.regs h
        exact local_ _ (by simp [site, kind, intrinsic]) (by simp [internal, kind, intrinsic])
          (by simp [applyInstr, kind, intrinsic, inputs, value]) (holds.bind _ small)
    next n target intrinsic =>
      split at ok <;> try contradiction
      next g found =>
        split at ok <;> try contradiction
        next h =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨passed, width⟩ := h
          obtain ⟨linked, use⟩ := provides n g found
          obtain ⟨length, xs, values, fits⟩ := arguments_sound holds.regs passed
          have direct : site s.body = some (n, c) := by simp [site, kind, target, intrinsic]
          simp only [Body, direct]
          refine ⟨g, xs, linked, by simp [argWords, length, values], width,
            use xs _ fits fun v ⟨x, word, small⟩ => ?_⟩
          subst v
          cases ty : c.ret with
          | none =>
            rw [ty] at ok
            cases ok
            exact ⟨r, rfl, next r holds⟩
          | some t =>
            rw [ty] at ok width
            simp only at ok
            split at ok <;> try contradiction
            next narrow =>
              cases ok
              have small' : x < 2 ^ t.bits := width ▸ small
              exact ⟨_, by simp only [receive, small', narrow, and_self, ↓reduceIte],
                next _ (holds.bind _ small')⟩
  | _ => simp [step, kind] at ok

theorem body_sound (provides : Provides env prog calls) {stmts : List Stmt} :
    ∀ {a out : Abs} {r : Rt} {Q : Rt → Prop}, body env a stmts = some out → Holds a r →
      (∀ t, Holds out t → Q t) → Body prog calls r stmts Q := by
  induction stmts with
  | nil =>
    intro a out r Q ok holds post
    cases ok
    exact post r holds
  | cons s rest ih =>
    intro a out r Q ok holds post
    simp only [body, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, first, tail⟩ := ok
    exact step_sound provides first holds fun t h => ih tail h post

theorem walk_sound (provides : Provides env prog calls) {f : Fn} :
    ∀ {fuel : Nat} {a : Abs} {label : String} {r : Rt}, walk env f fuel a label = true →
      Holds a r → Wp prog calls f fuel r label (fun _ v => (signature f).post [] v) := by
  intro fuel
  induction fuel with
  | zero => intro a label r ok; simp [walk] at ok
  | succ fuel ih =>
    intro a label r ok holds
    simp only [walk] at ok
    split at ok <;> try contradiction
    next blk found =>
      split at ok <;> try contradiction
      next out checked =>
        have term : localTerm blk.term = true := by
          cases h : blk.term <;> first | rfl | (rw [h] at ok; simp at ok)
        refine ⟨blk, found, term, body_sound provides checked holds fun t typed => ?_⟩
        have goto : ∀ dest, walk env f fuel ⟨blk.label, out.regs, none⟩ dest = true →
            Wp prog calls f fuel (t.arrive blk.label) dest (fun _ v => (signature f).post [] v) := by
          intro dest sub
          exact ih sub ⟨rfl, by simpa [Typed, Rt.get, Rt.arrive] using typed.regs, rfl⟩
        cases h : blk.term with
        | ret v =>
          rw [h] at ok
          cases v with
          | none => exact ⟨.done (.word 0), rfl, 0, rfl, Nat.two_pow_pos _⟩
          | some v =>
            obtain ⟨x, got, small⟩ := operand_sound typed.regs ok
            exact ⟨.done (.word x), by simp [finish, got], x, rfl, small⟩
        | br dest =>
          rw [h] at ok
          exact ⟨.jump dest, rfl, goto _ ok⟩
        | cbr c yes no =>
          rw [h] at ok
          simp only [Bool.and_eq_true] at ok
          obtain ⟨⟨cond, left⟩, right⟩ := ok
          obtain ⟨b, got, _⟩ := operand_sound typed.regs cond
          have word : evalVal t 1 c = some b := by simp [evalVal, got, Scalar.concrete]
          by_cases taken : (b != 0) = true
          · refine ⟨.jump yes, ?_, goto _ left⟩
            simp [finish, word, show b ≠ 0 by simpa using taken]
          · refine ⟨.jump no, ?_, goto _ right⟩
            simp [finish, word, show b = 0 by simpa using taken]
        | switch v d cases =>
          rw [h] at ok
          simp only [Bool.and_eq_true, List.all_eq_true] at ok
          obtain ⟨⟨selector, fallback⟩, every⟩ := ok
          obtain ⟨x, got, _⟩ := operand_sound typed.regs selector
          have word : evalVal t 64 v = some x := by simp [evalVal, got, Scalar.concrete]
          cases taken : cases.find? fun c => mask 64 c.value == x with
          | none => exact ⟨.jump d, by simp [finish, word, taken], goto _ fallback⟩
          | some case =>
            exact ⟨.jump case.target, by simp [finish, word, taken],
              goto _ (every case (List.mem_of_find?_eq_some taken))⟩
        | _ => rw [h] at ok; simp at ok

theorem entry_holds {f : Fn} {args : List Word} (fits : Fits f.params args) (r : Rt) :
    Holds ⟨"", entryRegs f, none⟩ (entryState f args r) := by
  refine ⟨rfl, ?_, rfl⟩
  suffices ∀ (ps : List (String × Ty)) (xs : List Word), Fits ps xs → ∀ n w,
      (ps.map fun p => (p.1, p.2.bits)).lookup n = some w →
      ∃ x, (((ps.zip xs).map fun ((n, _), v) => (n, Scalar.word v)).find?
        (fun e => e.1 == n)).map Prod.snd = some (.word x) ∧ x < 2 ^ w by
    exact this f.params args fits
  intro ps
  induction ps with
  | nil => intro xs _ n w found; simp at found
  | cons p ps ih =>
    intro xs fits n w found
    cases xs with
    | nil => exact fits.elim
    | cons x xs =>
      by_cases h : n = p.1
      · subst n
        simp only [List.map_cons, List.lookup_cons_self, Option.some.injEq] at found
        exact ⟨x, by simp, found ▸ fits.1⟩
      · have other : (n == p.1) = false := by simp [h]
        have flipped : (p.1 == n) = false := by simp [Ne.symm h]
        simp only [List.map_cons, List.lookup_cons, other] at found
        simpa [List.find?_cons, flipped] using ih xs fits.2 n w found

/-! ## Callee-first closure -/

def find (fns : List Fn) (n : String) : Option Fn := fns.find? fun g => g.name == n

/-- A function can extend a closed list when its name is new and it checks
against the signatures already present. -/
def admits (done : List Fn) (f : Fn) : Bool :=
  (find done f.name).isNone && checkFn (find done) f

/-- Untrusted ordering is harmless: a function offered before its callees is
dropped. -/
def select (fns : List Fn) : List Fn :=
  fns.foldl (fun done f => if admits done f then done ++ [f] else done) []

/-- Every element was admitted against its own prefix. -/
def Ordered (fns : List Fn) : Prop :=
  ∀ done f rest, fns = done ++ f :: rest → admits done f = true

theorem ordered_snoc {done : List Fn} {f : Fn} (ok : Ordered done) (new : admits done f = true) :
    Ordered (done ++ [f]) := by
  intro pre g post eq
  rcases List.eq_nil_or_concat post with rfl | ⟨init, last, rfl⟩
  · obtain ⟨same, one⟩ := List.append_inj' eq rfl
    cases one
    exact same ▸ new
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
    exact ok pre g init (List.append_inj' eq rfl).1

theorem select_ordered (fns : List Fn) : Ordered (select fns) := by
  suffices ∀ done, Ordered done →
      Ordered (fns.foldl (fun done f => if admits done f then done ++ [f] else done) done) by
    refine this [] fun pre f rest eq => ?_
    cases pre <;> simp at eq
  induction fns with
  | nil => exact fun _ ok => ok
  | cons f rest ih =>
    intro done ok
    simp only [List.foldl_cons]
    split
    next new => exact ih _ (ordered_snoc ok new)
    next => exact ih _ ok

def contracts (fns : List Fn) : Contracts := fun n => (find fns n).map signature

def rank (fns : List Fn) (n : String) (_ : List Word) : Nat := fns.findIdx fun g => g.name == n

theorem Ordered.discharges {fns : List Fn} (ok : Ordered fns) (init : String → List Word → Rt) :
    Discharges (find fns) init (contracts fns) (rank fns) := by
  intro n c args found pre
  obtain ⟨g, linked, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨named, done, rest, split, _⟩ := List.find?_eq_some_iff_append.mp linked
  have name : g.name = n := by simpa using named
  have new := ok done g rest split
  simp only [admits, Bool.and_eq_true, Option.isNone_iff_eq_none] at new
  obtain ⟨fresh, checked⟩ := new
  have index : ∀ m (pre : List Fn), find pre m = none →
      ∀ post, (pre ++ post).findIdx (fun h => h.name == m) =
        pre.length + post.findIdx (fun h => h.name == m) := by
    intro m pre none_ post
    rw [List.findIdx_append, ite_eq_right]
    · omega
    · rw [List.findIdx_eq_length_of_false]
      · omega
      intro x member
      simpa using List.find?_eq_none.mp none_ x member
  have own : rank fns n args = done.length := by
    unfold rank
    rw [split, index n done (name ▸ fresh)]
    simp [List.findIdx_cons, named]
  have provides : Provides (find done) (find fns)
      (assumeWhen (contracts fns) fun m b => rank fns m b < rank fns n args) := by
    intro m h earlierFound
    have full : find fns m = some h := by
      rw [split]
      unfold find at earlierFound ⊢
      rw [List.find?_append, earlierFound]
      rfl
    refine ⟨full, fun xs K fits post => ⟨signature h, by simp [contracts, full], ?_, fits, post⟩⟩
    rw [own]
    show fns.findIdx (fun k => k.name == m) < done.length
    have earlier : done.findIdx (fun k => k.name == m) < done.length :=
      List.findIdx_lt_length_of_exists
        ⟨h, List.mem_of_find?_eq_some earlierFound,
          List.find?_some (p := fun k : Fn => k.name == m) earlierFound⟩
    rw [split, List.findIdx_append, ite_eq_left earlier]
    exact earlier
  exact ⟨g, g.blocks.length, linked,
    walk_sound provides checked (entry_holds pre (init n args))⟩

/-- Every fitting invocation runs to a returned word on the machine, with each
call answered by the execution of the linked body. -/
def Returns (prog : String → Option Fn) (f : Fn) : Prop :=
  ∀ (init : String → List Word → Rt) (p : Platform) (resolve : Resolve) (c : CpuId)
    (args : List Word), Fits f.params args →
    ∃ depth blk, f.blocks.find? (fun b => b.label == "entry") = some blk ∧
      ∀ s : Effect.State p,
        (s.cpus c).control = .running ⟨f, blk, entryState f args (init f.name args)⟩ →
        ∃ x trace, x < 2 ^ f.ret.bits ∧
          Steps (Effect.machine p resolve (answer p prog (linked prog init depth)) c) s trace
            (setControl s c (.halted (.word x)))

theorem Ordered.returns {fns : List Fn} (ok : Ordered fns) :
    ∀ f ∈ fns, Returns (find fns) f := by
  intro f member init p resolve c args fits
  have linked_ : find fns f.name = some f := by
    obtain ⟨done, rest, split⟩ := List.append_of_mem member
    have new := ok done f rest split
    simp only [admits, Bool.and_eq_true, Option.isNone_iff_eq_none] at new
    unfold find at new ⊢
    rw [split, List.find?_append, new.1]
    simp
  obtain ⟨depth, v, ⟨x, word, small⟩, run⟩ :=
    (ok.discharges init).result (n := f.name) (c := signature f) (a := args)
      (by simp [contracts, linked_]) fits
  subst v
  cases depth with
  | zero => exact run.elim
  | succ depth =>
    obtain ⟨g, fuel, found, checked⟩ := run
    have same : g = f := Option.some.inj (found.symm.trans linked_)
    subst g
    obtain ⟨blk, entry, path⟩ :=
      Wp.machine (p := p) (resolve := resolve) (linked_exact depth) c checked
    refine ⟨depth, blk, entry, fun s pc => ?_⟩
    obtain ⟨_, v, trace, value, steps⟩ := path s pc
    subst v
    exact ⟨x, trace, small, steps⟩

/-- The selected functions need no contract premise. -/
theorem verified (fns : List Fn) : ∀ f ∈ select fns, Returns (find (select fns)) f :=
  (select_ordered fns).returns

end Klean.Llvm.Symbolic.Closed
