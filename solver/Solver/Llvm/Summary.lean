import Solver.Llvm.Semantics

/-!
# UB-freedom summaries for LLVM SSA functions

The arithmetic check accepts binary operations safe for all operand words,
safe for every left operand given a known right operand, or successful
under `evalBinop` on two known constants. Flagged casts additionally require
a known operand that converts without producing poison. The safety flag
is local to the instructions. Their proofs require concrete operands and
agreement with the propagated constants at the point of use.

`Summary.lean` builds a bottom-up summary table ordered by call rank: a
function receives rank `1 + max rank of its defined callees`, so ranks
strictly decrease along call edges in an acyclic module.  The table records
each function's rank, call targets and safety flag, and the ranking
invariant is proved to be preserved by construction.
-/
namespace Klean.Llvm

/-- An operation is safe for *every* pair of operand words. -/
def opSafeWide (op : BinOp) (fl : Flags) (_m : Nat) : Bool :=
  match op with
  | .add => !fl.nsw && !fl.nuw
  | .sub => !fl.nsw && !fl.nuw
  | .mul => !fl.nsw && !fl.nuw
  | .and => true
  | .or => !fl.disjoint
  | .xor => true
  | _ => false

/-- Safety for any dividend requires a nonzero divisor at the operation's
width. An exact quotient can additionally depend on the dividend. -/
def opSafeRight (op : BinOp) (fl : Flags) (m : Nat) (y : Word) : Bool :=
  match op with
  | .udiv => !fl.exact && maskU m y != 0
  | .urem => maskU m y != 0
  | _ => opSafeWide op fl m

/-- Use the concrete evaluator when both operands are known. -/
def binopSafe (op : BinOp) (fl : Flags) (m : Nat) (xl yl : Option Word) : Bool :=
  match yl, xl with
  | none, _ => opSafeWide op fl m
  | some y, none => opSafeRight op fl m y
  | some y, some x => (evalBinop op fl m x y).isSome

/-- A wide-safe op never traps, for any operands. -/
theorem evalBinop_ne_none_of_opSafeWide (op : BinOp) (fl : Flags) (m x y : Word)
    (h : opSafeWide op fl m = true) : evalBinop op fl m x y ≠ none := by
  cases op <;> simp [opSafeWide] at h <;> simp [evalBinop] <;> simp_all

/-- No range or divisibility premise on the left operand is needed. -/
theorem evalBinop_ne_none_of_opSafeRight (op : BinOp) (fl : Flags) (m x y : Word)
    (h : opSafeRight op fl m y = true) : evalBinop op fl m x y ≠ none := by
  cases op <;> try exact evalBinop_ne_none_of_opSafeWide _ fl m x y h
  all_goals simp [opSafeRight, maskU] at h; simp_all [evalBinop]

/-- A constant-safe op never traps on its concrete operands. -/
theorem evalBinop_ne_none_of_binopSafe (op : BinOp) (fl : Flags) (m : Nat)
    (xl yl : Option Word) (x y : Word)
    (h : binopSafe op fl m xl yl = true) (hx : xl = some x) (hy : yl = some y) :
    evalBinop op fl m x y ≠ none := by
  subst hx; subst hy
  simp only [binopSafe, Option.isSome_iff_exists] at h
  obtain ⟨v, hv⟩ := h
  rw [hv]; exact Option.some_ne_none v

/-- Immediate UB and deferred poison witnesses. -/
theorem trap_udiv_zero : evalBinop .udiv {} 32 5 0 = none := rfl
theorem trap_sdiv_zero : evalBinop .sdiv {} 32 5 0 = none := rfl
theorem trap_srem_zero : evalBinop .srem {} 32 5 0 = none := rfl
theorem trap_sdiv_intmin : evalBinop .sdiv {} 32 (2 ^ 31) (2 ^ 32 - 1) = none := rfl
theorem poison_shl_range : evalBinary .shl {} 32 (.word 1) (.word 32) = some .poison := rfl
theorem poison_add_nsw : evalBinary .add { nsw := true } 32 (.word (2 ^ 31 - 1)) (.word 1) = some .poison := rfl
theorem poison_sub_nuw : evalBinary .sub { nuw := true } 32 (.word 0) (.word 1) = some .poison := rfl
theorem wrap_add_wide : evalBinop .add {} 32 (2 ^ 31 - 1) 1 = some (2 ^ 31) := rfl

/-- Memory initialisation: a fresh allocation reads back `none` until written,
and reads the stored word after a store. -/
theorem fresh_alloc_read_none :
    (let m := (Mem.alloc Mem.empty 4).1
     let b := (Mem.alloc Mem.empty 4).2
     Mem.loadLE m b 0 4) = none := rfl

theorem store_then_load :
    (let m := (Mem.alloc Mem.empty 4).1
     let b := (Mem.alloc Mem.empty 4).2
     match Mem.storeLE m b 0 4 42 with
     | some m' => Mem.loadLE m' b 0 4
     | none => none) = some 42 := rfl

theorem load_oob_none :
    (let m := (Mem.alloc Mem.empty 4).1
     let b := (Mem.alloc Mem.empty 4).2
     Mem.loadLE m b 2 4) = none := rfl

/-- Struct layout: `{i32, i32}` is 8 bytes, 4-aligned; field 1 at offset 4. -/
theorem layout_pair : layout (.agg [.i 32, .i 32]) = (8, 4) := rfl
theorem fieldOffset_pair : fieldOffset (.agg [.i 32, .i 32]) 1 = 4 := rfl
theorem layout_pair_size : typeSize (.agg [.i 32, .i 32]) = 8 := rfl

/-- Constant environment from constant-propagation: prefix of register
bindings. -/
abbrev CEnv := List (String × Word)

def cval (e : CEnv) (m : Nat) : Val → Option Word
  | .reg n => (e.lookup n).map (maskU m)
  | .arg _ => none
  | .glob _ | .globAddr _ => none
  | .int _ v => some (mask m v)
  | .null => some 0
  -- A replay witness cannot justify a flag for every undef choice.
  | .undef | .poison => none
  | .unit => some 0

/-- Constant propagation over one block: an instruction with constant
operands binds its result register to the word `evalBinop` computes. -/
def propStep (e : CEnv) (s : Stmt) : CEnv :=
  match s.body, s.result with
  | .binop op fl w a b, some n =>
      let m := if w == 0 then 32 else w
      match cval e m a, cval e m b with
      | some x, some y =>
          match evalBinop op fl m x y with
          | some v => (n, maskU m v) :: e
          | none => e
      | _, _ => e
  | _, _ => e

def propBlock (e : CEnv) (b : Block) : CEnv := b.body.foldl propStep e

/-- Environment at the end of the entry block. -/
def fnConstEnv (f : Fn) : CEnv :=
  match f.blocks.head? with
  | none => []
  | some b => propBlock [] b

/-- Instruction-level safety under a constant environment. -/
def instrSafe (e : CEnv) (i : Instr) : Bool :=
  match i with
  | .binop op fl w a b =>
      let m := if w == 0 then 32 else w
      binopSafe op fl m (cval e m a) (cval e m b)
  | .zext fw tw v nneg =>
      !nneg || match cval e fw v with
        | some x => (evalZext fw tw true (.word x)).concrete.isSome
        | none => false
  | .ptrtoint _ v =>
      match v with
      | .int .. | .null => true
      | _ => false
  | .trunc fw tw v fl =>
      if fl.nuw || fl.nsw then
        match cval e fw v with
        | some x => (evalTrunc fw tw fl (.word x)).concrete.isSome
        | none => false
      else true
  | _ => true

/-- All binary operations and integer casts in a function are safe under the propagated
constants of its entry block. -/
def fnSafe (f : Fn) : Bool :=
  let e := fnConstEnv f
  (f.blocks.flatMap (fun b => b.body)).all (fun s => instrSafe e s.body)

/-- A runtime state agrees with a constant environment at width `m` when
every register listed in the environment holds the masked constant. -/
def AgreeAt (e : CEnv) (r : Rt) (m : Nat) : Prop :=
  ∀ n w, e.lookup n = some w → r.get n = some (.word (maskU m w))

/-- Under agreement, a constant-propagated operand evaluates to its
propagated constant. -/
theorem evalVal_of_cval (e : CEnv) (r : Rt) (m : Nat) (h : AgreeAt e r m) :
    ∀ (v : Val) (c : Word), cval e m v = some c → evalVal r m v = some c := by
  intro v c hc
  cases v with
  | reg n =>
      have hmap : (e.lookup n).map (maskU m) = some c := hc
      cases hl : e.lookup n with
      | none => rw [hl] at hmap; simp at hmap
      | some w =>
          rw [hl] at hmap
          simp only [Option.map_some, Option.some.injEq] at hmap
          rw [← hmap]
          simp [evalVal, evalScalar, h n w hl, Scalar.concrete]
  | arg _ => simp [cval] at hc
  | glob _ => simp [cval] at hc
  | globAddr _ => simp [cval] at hc
  | int _ _ => simp [cval, evalVal, evalScalar, Scalar.concrete] at hc ⊢; exact hc
  | null => simp [cval, evalVal, evalScalar, Scalar.concrete] at hc ⊢; exact hc
  | undef => simp [cval] at hc
  | poison => simp [cval] at hc
  | unit => simp [cval, evalVal, evalScalar, Scalar.concrete] at hc ⊢; exact hc

/-- Equality and inequality agree on the complete pointer identity,
independently of any information about allocation order. -/
theorem comparePtr_identity (order : IcmpPred → Word → Word → Bool) (x y : Word) :
    (comparePtr order .eq x y = true ↔ blockOf x = blockOf y ∧ ofsOf x = ofsOf y) ∧
    (comparePtr order .ne x y = true ↔ blockOf x ≠ blockOf y ∨ ofsOf x ≠ ofsOf y) := by
  have same : x = y ↔ blockOf x = blockOf y ∧ ofsOf x = ofsOf y := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨hb, ho⟩
      have rep (p : Word) : ptrOf (blockOf p) (ofsOf p) = p := Nat.div_add_mod' p _
      exact (rep x).symm.trans (by rw [hb, ho, rep])
  simp only [comparePtr, beq_iff_eq, bne_iff_ne, ne_eq, same]
  grind

/-- The abstract block numbers imply no ordering between allocations. -/
theorem comparePtr_cross (order : IcmpPred → Word → Word → Bool) (pred : IcmpPred)
    (lt : pred ≠ .eq) (gt : pred ≠ .ne) {x y : Word} (diff : blockOf x ≠ blockOf y) :
    comparePtr order pred x y = order pred x y := by
  cases pred <;> simp_all [comparePtr]

/-- Defined operands always give an i1, for every replay order. -/
theorem applyInstr_icmp_defined {r : Rt} (name : Option String) (pred : IcmpPred)
    (ty : IcmpType) {a b : Val} {x y : Word}
    (left : evalScalar r (if ty == 0 then 32 else ty) a = some (.word x))
    (right : evalScalar r (if ty == 0 then 32 else ty) b = some (.word y)) :
    ∃ z, applyInstr r name (.icmp pred ty a b) = some (r.bindResult name (.word z)) ∧ z ≤ 1 := by
  refine ⟨if compareWords r.ptrOrder pred ty x y then 1 else 0, ?_, ?_⟩
  · simp only [applyInstr, left, right, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · split <;> decide

theorem applyInstr_zext_safe {e : CEnv} {r : Rt} {fw tw : Bits} {v : Val} {nneg : Bool}
    {x : Word} (name : Option String) (safe : instrSafe e (.zext fw tw v nneg) = true)
    (agree : AgreeAt e r fw) (value : evalScalar r fw v = some (.word x)) :
    applyInstr r name (.zext fw tw v nneg) =
      some (r.bindResult name (.word (maskU tw (maskU fw x)))) := by
  cases nneg with
  | false => simp [applyInstr, value, evalZext, Scalar.map]
  | true =>
    cases known : cval e fw v with
    | none => simp [instrSafe, known] at safe
    | some y =>
      have read := evalVal_of_cval e r fw agree v y known
      simp [evalVal, value, Scalar.concrete] at read
      subst y
      by_cases h : maskU fw x < 2^(fw - 1) <;>
        simp [instrSafe, applyInstr, known, value, evalZext, h, Scalar.concrete] at *

/-- Arithmetic certification rules out newly introduced poison. An input
already carrying poison still propagates it through the cast. -/
theorem applyInstr_trunc_safe {e : CEnv} {r : Rt} {fw tw : Bits} {v : Val} {fl : Flags}
    {x : Word} (name : Option String) (safe : instrSafe e (.trunc fw tw v fl) = true)
    (agree : AgreeAt e r fw) (value : evalScalar r fw v = some (.word x)) :
    applyInstr r name (.trunc fw tw v fl) =
      some (r.bindResult name (.word (maskU tw (maskU fw x)))) := by
  suffices evalTrunc fw tw fl (.word x) = .word (maskU tw (maskU fw x)) by
    simp [applyInstr, value, this]
  simp only [instrSafe] at safe
  split at safe
  · cases known : cval e fw v with
    | none => simp [known] at safe
    | some y =>
      have read := evalVal_of_cval e r fw agree v y known
      simp [evalVal, value, Scalar.concrete] at read
      subst y
      simp only [known, evalTrunc] at safe ⊢
      split <;> simp_all [Scalar.concrete]
  · rename_i plain
    simp at plain
    simp [evalTrunc, plain]

/-- A binop accepted by `instrSafe` never traps on operands that evaluate
to words, provided the runtime state agrees with the propagated constants. -/
theorem evalBinop_of_instrSafe (e : CEnv) (r : Rt) (op : BinOp) (fl : Flags) (w : Nat)
    (a b : Val) (x y : Word)
    (hsafe : instrSafe e (.binop op fl w a b) = true)
    (hagree : AgreeAt e r (if w == 0 then 32 else w))
    (hx : evalVal r (if w == 0 then 32 else w) a = some x)
    (hy : evalVal r (if w == 0 then 32 else w) b = some y) :
    evalBinop op fl (if w == 0 then 32 else w) x y ≠ none := by
  simp only [instrSafe] at hsafe
  cases hb : cval e (if w == 0 then 32 else w) b with
  | none =>
    rw [hb] at hsafe
    exact evalBinop_ne_none_of_opSafeWide op fl _ x y hsafe
  | some cb =>
    have eq := Option.some.inj (hy.symm.trans (evalVal_of_cval e r _ hagree b cb hb))
    subst cb
    cases ha : cval e (if w == 0 then 32 else w) a with
    | none =>
      rw [ha, hb] at hsafe
      exact evalBinop_ne_none_of_opSafeRight op fl _ x y hsafe
    | some ca =>
      have eq := Option.some.inj (hx.symm.trans (evalVal_of_cval e r _ hagree a ca ha))
      subst ca
      exact evalBinop_ne_none_of_binopSafe op fl _ _ _ x y hsafe ha hb

/-- A safe binop instruction applied to a state that agrees with the
propagated constants and binds both operands yields a state. -/
theorem applyInstr_binop_safe (e : CEnv) (r : Rt) (name : Option String)
    (op : BinOp) (fl : Flags) (w : Nat) (a b : Val)
    (hsafe : instrSafe e (.binop op fl w a b) = true)
    (hagree : AgreeAt e r (if w == 0 then 32 else w))
    (hx : (evalVal r (if w == 0 then 32 else w) a).isSome)
    (hy : (evalVal r (if w == 0 then 32 else w) b).isSome) :
    (applyInstr r name (.binop op fl w a b)).isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hy
  have hne := evalBinop_of_instrSafe e r op fl w a b x y hsafe hagree hx hy
  cases hv : evalBinop op fl (if w == 0 then 32 else w) x y with
  | none => exact absurd hv hne
  | some v =>
      have concrete (v : Val) (n x : Nat) (h : evalVal r n v = some x) :
          evalScalar r n v = some (.word x) := by
        unfold evalVal at h
        cases hs : evalScalar r n v with
        | none => simp [hs] at h
        | some a => cases a <;> simp [hs, Scalar.concrete] at h <;> simp [h]
      simp only [applyInstr, concrete _ _ _ hx, concrete _ _ _ hy, Option.bind_eq_bind, Option.bind, evalBinary, hv]
      cases op <;> rfl

/-- Call targets of a function, in program order. -/
def calleeNames (f : Fn) : List String :=
  (f.blocks.flatMap (fun b => b.body)).flatMap (fun s =>
    match s.body with
    | .call c => match c.callee with | .fn n => [n] | _ => []
    | _ => []) ++
  f.blocks.flatMap (fun b =>
    match b.term with
    | .callbr c _ _ => match c.callee with | .fn n => [n] | _ => []
    | _ => [])

/-- A bottom-up function summary: call rank, call targets and safety flag. -/
structure FnSum where
  name : String
  rank : Nat
  callees : List String
  safe : Bool
  deriving Repr, Inhabited, BEq

/-- Callee ranks of already-summarised entries (empty for absent names). -/
def calleeRanks (table : List FnSum) (cs : List String) : List Nat :=
  cs.filterMap (fun n => (table.find? (fun s => s.name == n)).map (fun s => s.rank + 1))

/-- Rank of a function given the current table: one above the largest rank
of its already-summarised callees (0 when none). -/
def rankOf (table : List FnSum) (cs : List String) : Nat :=
  (calleeRanks table cs).foldl Nat.max 0

/-- The predicate used to look up a function by name. -/
def nameIs (c : String) (s : FnSum) : Bool := s.name == c

/-- A summary table is ranked when every listed callee of a listed entry
different from the entry itself is also listed with strictly smaller rank. -/
def Ranked (table : List FnSum) : Prop :=
  ∀ s ∈ table, ∀ c ∈ s.callees, c ≠ s.name →
    ∃ t ∈ table, t.name = c ∧ t.rank < s.rank

theorem mem_filterMap_of_find? (table : List FnSum) (cs : List String) (n : String)
    (t : FnSum) (hfind : table.find? (nameIs n) = some t) (hcs : n ∈ cs) :
    t.rank + 1 ∈ calleeRanks table cs := by
  refine List.mem_filterMap.mpr ⟨n, hcs, ?_⟩
  show (table.find? (fun s => s.name == n)).map (fun s => s.rank + 1) = some (t.rank + 1)
  have h : table.find? (fun s => s.name == n) = some t := hfind
  rw [h]
  rfl

theorem foldl_max_ge (l : List Nat) (a b : Nat) (h : a ≤ b) :
    a ≤ l.foldl Nat.max b := by
  induction l generalizing b with
  | nil => exact h
  | cons x rest ih =>
      exact ih (Nat.max b x) (Nat.le_trans h (Nat.le_max_left b x))

theorem le_foldl_max_bit (l : List Nat) (x b : Nat) (hx : x ∈ l) : x ≤ l.foldl Nat.max b := by
  induction l generalizing b with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.foldl]
      rcases List.mem_cons.mp hx with heq | hrest
      · rw [heq]
        exact foldl_max_ge rest a (Nat.max b a) (Nat.le_max_right b a)
      · exact ih (Nat.max b a) hrest

theorem le_foldl_max (l : List Nat) (x : Nat) (hx : x ∈ l) : x ≤ l.foldl Nat.max 0 :=
  le_foldl_max_bit l x 0 hx

theorem find?_exists_of_mem (table : List FnSum) (p : FnSum → Bool) (t : FnSum)
    (ht : t ∈ table) (hp : p t = true) : ∃ u, table.find? p = some u := by
  match table with
  | [] => cases ht
  | a :: rest =>
      by_cases hpa : p a = true
      · exact ⟨a, List.find?_cons_of_pos hpa⟩
      · rcases List.mem_cons.mp ht with heq | hrest
        · subst heq; exact absurd hp hpa
        · obtain ⟨u, hu⟩ := find?_exists_of_mem rest p t hrest hp
          exact ⟨u, by rw [List.find?_cons_of_neg (by simp [hpa])]; exact hu⟩

theorem rankOf_mem (table : List FnSum) (n : String) (t : FnSum)
    (hfind : table.find? (nameIs n) = some t) :
    ∀ cs, n ∈ cs → t.rank + 1 ≤ rankOf table cs := by
  intro cs hcs
  exact le_foldl_max _ _ (mem_filterMap_of_find? table cs n t hfind hcs)

/-- A function is ready to be summarised when it is not yet in the table and
each of its distinct callees is either itself or already in the table. -/
def ready (table : List FnSum) (f : Fn) : Bool :=
  !table.any (fun s => s.name == f.name) &&
    (calleeNames f).all (fun n => n == f.name || table.any (fun s => s.name == n))

/-- One step of bottom-up summary construction: pick a ready function and
give it rank one above its largest listed callee. -/
def summarizeStep (fns : List Fn) (table : List FnSum) : List FnSum :=
  match fns.find? (fun f => ready table f) with
  | none => table
  | some f =>
      table ++ [⟨f.name, rankOf table (calleeNames f), calleeNames f, fnSafe f⟩]

def summarizeFuel : Nat → List Fn → List FnSum → List FnSum
  | 0, _, table => table
  | fuel + 1, fns, table => summarizeFuel fuel fns (summarizeStep fns table)

/-- Summary of a module's functions. -/
def summarize (m : Module) : List FnSum :=
  summarizeFuel (m.fns.length + 1) m.fns []

theorem summarizeStep_ranked (fns : List Fn) (table : List FnSum) (h : Ranked table) :
    Ranked (summarizeStep fns table) := by
  unfold summarizeStep
  split
  · exact h
  · next f hf =>
      have hprop : ready table f = true := List.find?_some hf
      have hp := Bool.and_eq_true_iff.mp hprop
      have hnot : table.any (fun s => s.name == f.name) = false := by
        simpa using hp.1
      have hall := List.all_eq_true.mp hp.2
      intro s hs c hc hcne
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · obtain ⟨t, ht, htc, htr⟩ := h s hs c hc hcne
        exact ⟨t, List.mem_append_left _ ht, htc, htr⟩
      · have hc_table : table.any (fun s => s.name == c) = true := by
          have h1 := hall c hc
          rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
          · exact absurd (by simpa using h2) hcne
          · exact h2
        obtain ⟨t, ht, htc⟩ := List.any_eq_true.mp hc_table
        have htc' : (fun s : FnSum => s.name == c) t = true := htc
        obtain ⟨u, hfind⟩ := find?_exists_of_mem table (fun s => s.name == c) t ht htc'
        have hu : u.name = c := by
          have := List.find?_some (p := fun s => s.name == c) (a := u) hfind
          simpa using this
        have hfind' : table.find? (nameIs c) = some u := by
          rw [show nameIs c = fun s : FnSum => s.name == c from rfl]; exact hfind
        have hgt : u.rank + 1 ≤ rankOf table (calleeNames f) :=
          rankOf_mem table c u hfind' (calleeNames f) hc
        refine ⟨u, List.mem_append.mpr (Or.inl (List.mem_of_find?_eq_some hfind)), hu, ?_⟩
        show u.rank < rankOf table (calleeNames f)
        omega

theorem summarizeFuel_ranked (fuel : Nat) (fns : List Fn) (table : List FnSum)
    (h : Ranked table) : Ranked (summarizeFuel fuel fns table) := by
  induction fuel generalizing table with
  | zero => exact h
  | succ n ih => exact ih _ (summarizeStep_ranked fns table h)

/-- Every summary table produced by `summarize` is ranked. -/
theorem summarize_ranked (m : Module) : Ranked (summarize m) :=
  summarizeFuel_ranked _ _ _ (fun s hs => by cases hs)
