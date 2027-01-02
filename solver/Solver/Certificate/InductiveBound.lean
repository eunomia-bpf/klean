import Solver.Certificate.LoopBound
import Solver.Llvm.LoopRefinement

/-! Indexed edge invariants for cyclic SSA step bounds. A rank is a
loop-carried unsigned word. Contracting recurrences use interval bands.
Linear recurrences carry the word through a region and prove a strict
drop at its latch, independently of the number of iterations. -/
namespace Solver.Certificate.InductiveBound
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Reduced
open Solver.EndToEnd LoopBound

structure Row where
  cut : Cut
  limit : Nat
  yes : Nat
  no : Nat
  rank : Option (String × List Nat)

abbrev Table := Array Row

/-- Indices are hints only. Check both labels, the full projected
invariant and the available credit at the referenced row. -/
def edge (rows : Table) (n i : Nat) (p l : String) (e : Env) : Bool :=
  rows[i]?.any fun d =>
    d.cut.accepts p l e && d.limit ≤ n

def branches (go : Nat → String → Env → Bool) (d : Row)
    (e : Env) (g : Option Test) : Term → Bool
  | .ret _ | .unreachable => true
  | .br l => go d.yes l e
  | .cbr c y z =>
    let take (side : Bool) := go (if side then d.yes else d.no)
      (if side then y else z) (refineBranch e g c side)
    match constant e 1 c with
    | some x => take (x != 0)
    | none => take true && take false
  | _ => false

/-- A self edge goes back to the same incoming cut only after the
first iteration. Other predecessors must prove initiation via the table. -/
def visit (rows : Table) (d : Row) (b : Block) (n : Nat) (e : Env)
    (back : Env → Bool) : Bool :=
  let a := start {d.cut with regs := e}
  let go := fun i l out =>
    if d.cut.pred == b.label && l == d.cut.label then back out
    else edge rows (n - (b.body.length + 1)) i b.label l out
  decide (b.body.length < n) &&
    branches go d (b.body.foldl LoopBound.advance a).regs (lastTest a none b.body) b.term

def restrict (e : Env) (key : String) (lo hi : Nat) :=
  put e key (some (some ⟨lo, hi⟩))

/-- Descending split points. The smallest band must exclude every
self edge. Each larger band must re-enter below its lower endpoint. -/
def bands (rows : Table) (d : Row) (b : Block) (key : String) (lo : Nat) :
    List Nat → Nat → Nat → Bool
  | [], hi, n => visit rows d b n (restrict d.cut.regs key lo hi) (fun _ => false)
  | k :: ks, hi, n =>
    let lower := restrict d.cut.regs key lo (k-1)
    decide (lo < k ∧ k ≤ hi) &&
    visit rows d b n (restrict d.cut.regs key k hi) (fun e => subset e lower) &&
    bands rows d b key lo ks (k-1) (n - (b.body.length + 1))

def checkRow (fn : Fn) (rows : Table) (d : Row) : Bool :=
  (fn.blocks.find? (·.label == d.cut.label)).any fun b =>
    match d.rank with
    | none => visit rows d b d.limit d.cut.regs (fun _ => false)
    | some (key, ks) =>
      match lookup d.cut.regs key with
      | some (some s) => bands rows d b key s.lo ks s.hi d.limit
      | _ => false

variable {fn : Fn} {rows : Table} {d : Row} {b : Block} {r : Rt} {n : Nat}

def Covered (fn : Fn) (p l : String) (e : Env) (n : Nat) : Prop :=
  ∀ b, fn.blocks.find? (·.label == l) = some b →
    ∀ r, Holds r e → Within n (.running ⟨fn, b, r.arrive p⟩)

private theorem edge_sound {i : Nat} {p l : String} {e : Env}
    (ih : ∀ z ∈ rows, z.limit ≤ n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : edge rows n i p l e = true) : Covered fn p l e n := by
  unfold edge at ok
  cases hit : rows[i]? with
  | none => simp [hit] at ok
  | some z =>
    simp only [hit, Option.any_some, Cut.accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl, rfl⟩, sub⟩, le⟩ := ok
    intro blk found t holds
    exact (ih z (Array.mem_of_getElem? hit) le blk found t (subset_sound holds sub)).mono le

private theorem branches_sound {go : Nat → String → Env → Bool} {term : Term}
    {ty : Ty} {e : Env} {g : Option Test} {l : String}
    (ok : branches go d e g term = true) (h : Holds r e) (hg : Implies r g)
    (run : finish r ty term = some (.jump l)) :
    ∃ i out, go i l out = true ∧ Holds r out := by
  cases term <;> simp only [branches] at ok <;> try contradiction
  case ret => have := SSA.jump run; contradiction
  case br =>
    simp [finish] at run
    exact ⟨_, _, run ▸ ok, h⟩
  case cbr c y z =>
    simp [finish, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, rfl⟩ := run
    refine ⟨if x != 0 then d.yes else d.no, _, ?_, refine_sound h hg hx⟩
    cases known : constant e 1 c with
    | none =>
      rw [known] at ok
      by_cases eq : x = 0
      · simpa [eq] using (Bool.and_eq_true_iff.mp ok).2
      · simpa [eq, bne_iff_ne.mpr eq] using (Bool.and_eq_true_iff.mp ok).1
    | some u =>
      have same : u = x := by
        simpa [evalVal, constant_sound h known, Scalar.concrete] using hx
      subst u
      by_cases eq : x = 0 <;> simpa [known, eq] using ok

private theorem visit_sound {e : Env} {back : Env → Bool}
    (found : fn.blocks.find? (·.label == d.cut.label) = some b)
    (ih : ∀ z ∈ rows, z.limit < n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : visit rows d b n e back = true)
    (loop : ∀ out, back out = true →
      Covered fn d.cut.pred d.cut.label out (n - (b.body.length + 1))) :
    Covered fn d.cut.pred d.cut.label e n := by
  intro blk hit r holds
  have sameBlock := Option.some.inj (found.symm.trans hit)
  subst b
  obtain ⟨cost, branchesOK⟩ := Bool.and_eq_true_iff.mp ok
  have lt : blk.body.length < n := of_decide_eq_true cost
  let a := start { d.cut with regs := e }
  have valid : Valid (r.arrive d.cut.pred) a := ⟨holds, rfl, holds⟩
  let m := n - (blk.body.length + 1)
  suffices Within (m + blk.body.length + 1) (.running ⟨fn, blk, r.arrive d.cut.pred⟩) by
    simpa only [show m + blk.body.length + 1 = n by unfold m; omega] using this
  apply block_sound (g := none) valid trivial
  · intro t ht hg l run dst target
    obtain ⟨i, out, go, kept⟩ := branches_sound branchesOK ht hg run
    split at go
    · rename_i same
      obtain ⟨pred, label⟩ := Bool.and_eq_true_iff.mp same
      rw [← beq_iff_eq.mp pred]
      rw [beq_iff_eq.mp label] at target
      exact loop out go dst target t kept
    · exact edge_sound (fun z mem le => ih z mem (by omega)) go dst target t kept

private theorem restrict_sound {e : Env} {key : String} {x lo hi : Nat}
    (h : Holds r e) (get : r.get key = some (.word x)) (l : lo ≤ x) (u : x ≤ hi) :
    Holds r (restrict e key lo hi) := by
  intro m
  rw [restrict, lookup_put]
  split
  · subst m; exact ⟨x, get, l, u⟩
  · exact h m

/-- A covered back edge decreases the concrete linear rank, even
when its abstract source contains many different words. -/
theorem descent {e : Env} {key : String} {lo k x : Nat} (pos : 0 < k)
    (high : k ≤ x) (h : Holds r (restrict e key lo (k-1))) :
    ∃ y < x, r.get key = some (.word y) := by
  have v := h key
  rw [restrict, lookup_put, ite_eq_left rfl] at v
  obtain ⟨y, get, _, le⟩ := v
  exact ⟨y, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt le (Nat.sub_lt pos (by decide))) high, get⟩

private theorem bands_sound {key : String} {lo hi : Nat} {ks : List Nat} {x : Nat}
    (found : fn.blocks.find? (·.label == d.cut.label) = some b)
    (ih : ∀ z ∈ rows, z.limit < n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : bands rows d b key lo ks hi n = true)
    (h : Holds r (restrict d.cut.regs key lo hi)) (get : r.get key = some (.word x)) :
    Within n (.running ⟨fn, b, r.arrive d.cut.pred⟩) := by
  induction x using Nat.strongRecOn generalizing r hi ks n with
  | ind x drop =>
    induction ks generalizing hi n with
    | nil => exact visit_sound found ih ok (by simp) b found r h
    | cons k ks lower =>
      simp only [bands, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨pos, _⟩, top⟩, bottom⟩ := ok
      have v := h key
      rw [restrict, lookup_put, ite_eq_left rfl] at v
      obtain ⟨y, hy, l, u⟩ := v
      cases Option.some.inj (get.symm.trans hy)
      have narrow {a b : Nat} (ha : a ≤ x) (hb : x ≤ b) :
          Holds r (restrict d.cut.regs key a b) := by
        intro m
        have v := h m
        rw [restrict, lookup_put] at v ⊢
        split <;> rename_i eq
        · subst m; exact ⟨x, get, ha, hb⟩
        · rwa [ite_eq_right eq] at v
      by_cases high : k ≤ x
      · refine visit_sound found ih top ?_ b found r (narrow high u)
        intro out sub target locate t ht
        have next := subset_sound ht sub
        obtain ⟨z, less, val⟩ := descent (by omega) high next
        cases Option.some.inj (locate.symm.trans found)
        exact drop z less (fun a mem lt => ih a mem (by omega)) bottom next val
      · have below := narrow l (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge high))
        exact (lower (fun z mem lt => ih z mem (by omega)) bottom below).mono (Nat.sub_le ..)

theorem rows_sound (all : rows.all (checkRow fn rows) = true) (mem : d ∈ rows) :
    Covered fn d.cut.pred d.cut.label d.cut.regs d.limit := by
  generalize eq : d.limit = budget
  induction budget using Nat.strongRecOn generalizing d with
  | ind budget ih =>
    subst budget
    have smaller (z : Row) (hz : z ∈ rows) (lt : z.limit < d.limit) :=
      ih z.limit lt hz rfl
    have ok : checkRow fn rows d = true := by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
      exact Array.all_eq_true.mp all i hi
    unfold checkRow at ok
    cases found : fn.blocks.find? (·.label == d.cut.label) with
    | none => simp [found] at ok
    | some blk =>
      simp only [found, Option.any_some] at ok
      split at ok
      · exact visit_sound found smaller ok (by simp)
      · rename_i key ks _
        split at ok <;> try contradiction
        rename_i s hit
        intro dst locate r h
        have v := h key
        rw [hit] at v
        obtain ⟨x, get, l, u⟩ := v
        cases Option.some.inj (locate.symm.trans found)
        exact bands_sound found smaller ok (restrict_sound h get l u) get

/-- The step contract quantifies over *all* argument lists. Seed the
first parameter only when an empty list faults on the first instruction. -/
def strictFirst : Instr → Bool
  | .icmp _ _ (.reg _) _ | .binop _ _ _ (.reg _) _ | .trunc _ _ (.reg _) _ => true
  | _ => false

def seed (fn : Fn) (b : Block) : Env :=
  match fn.params, b.body with
  | (name, _) :: _, st :: _ => if strictFirst st.body then [(name, none)] else []
  | _, _ => []

/-- The rows and the entry budget, independent of how calls are treated. -/
def covers (fn : Fn) (rows : Table) (limit : Nat) : Bool :=
  rows.all (checkRow fn rows) && decide (0 < limit) &&
    (fn.blocks.find? (·.label == "entry")).any fun blk =>
      edge rows limit 0 "" "entry" (seed fn blk)

def check (fn : Fn) (rows : Table) (limit : Nat) : Bool :=
  Cutpoint.internalBody fn && covers fn rows limit

def checkReturning (fn : Fn) (rows : Table) (limit : Nat) : Bool :=
  LoopBound.returningBody fn && covers fn rows limit

private theorem empty_fault {st : Stmt} {rest : List Stmt} {label : String} {term : Term}
    (rt : Rt) (pos : 0 < n) (strict : strictFirst st.body = true) :
    Within n (.running ⟨fn, ⟨label, st :: rest, term⟩, entryState fn [] rt⟩) := by
  cases n with
  | zero => contradiction
  | succ n =>
    refine ⟨fun resolve => ?_, fun name a rest' t body _ _ => ?_⟩
    case refine_2 =>
      cases (List.cons.inj body).1
      cases strict
    unfold strictFirst at strict
    split at strict <;> try contradiction
    all_goals
      rename_i eq
      simp [next, eq, internal, applyInstr, evalScalar, entryState, Rt.get, fault]
      exact fun _ => stopped ..

private theorem covered {limit : Nat} (ok : covers fn rows limit = true) :
    ∃ b, fn.blocks.find? (·.label == "entry") = some b ∧
      ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩) := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨all, pos⟩, entry⟩ := ok
  cases found : fn.blocks.find? (·.label == "entry") with
  | none => simp [found] at entry
  | some blk =>
    simp only [found, Option.any_some] at entry
    refine ⟨blk, rfl, ?_⟩
    intro args rt
    have start := edge_sound (fn := fn) (fun _ mem _ => rows_sound all mem)
      entry blk found (entryState fn args rt)
    suffices Holds (entryState fn args rt) (seed fn blk) ∨
        Within limit (.running ⟨fn, blk, entryState fn args rt⟩) from this.elim start id
    unfold seed
    split
    · rename_i name ty ps st rest params body
      split
      · rename_i strict
        cases args with
        | nil =>
          right
          cases blk
          simp only at body
          subst_vars
          exact empty_fault rt pos strict
        | cons x xs =>
          left
          intro m
          by_cases eq : name = m
          · simp [lookup, entryState, params, Rt.get, eq, satisfies, fit]
          · simp [lookup, eq, satisfies]
      · exact .inl (fun _ => trivial)
    · exact .inl (fun _ => trivial)

theorem entryWithin {limit : Nat} (ok : check fn rows limit = true) :
    ∃ b, fn.blocks.find? (·.label == "entry") = some b ∧
      ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩) :=
  covered (Bool.and_eq_true_iff.mp ok).2

theorem verified {limit : Nat} (ok : check fn rows limit = true) :
    LoopBound.Verified fn limit := by
  obtain ⟨_, found, within⟩ := entryWithin ok
  exact verified_of_within (Bool.and_eq_true_iff.mp ok).1 found within

theorem verifiedReturning {limit : Nat} (ok : checkReturning fn rows limit = true) :
    LoopBound.VerifiedReturning fn limit := by
  obtain ⟨inside, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, found, within⟩ := covered rest
  exact verifiedReturning_of_within inside found within

/-- A private refinement can discharge its existential block budget
using the very same table, without assuming that a fault returns. -/
theorem defined_iff {limit : Nat} (ok : check fn rows limit = true)
    (args : List Word) (rt : Rt) :
    Loop.Defined fn "entry" (entryState fn args rt) ↔
      ∃ frame v, runLocalFrame fn limit (entryState fn args rt) = some (frame, v) := by
  obtain ⟨_, found, within⟩ := entryWithin ok
  constructor
  · rintro ⟨_, frame, v, run, _⟩
    exact ⟨frame, v, (within args rt).replay found run⟩
  · rintro ⟨_, _, run⟩
    exact Loop.Defined.of_run run

namespace Linear

/- A row pays a fixed block credit plus a multiple of a word rank. A
positive floor denotes a countdown, zero an increasing unsigned counter.
The first trip may enter with arbitrary registers. Only the guarded
back edge establishes a countdown's lower bound. -/
structure Point where
  pred : String
  label : String
  base : Nat
  scale : Nat
  key : String
  bits : Nat
  floor : Nat
  update : Nat
  yes : Nat
  no : Nat

abbrev Plan := Array Point

variable {r t u : Rt} {xs : List Stmt} {src dst p : String} {d z : Point}

def Point.value (d : Point) (r : Rt) : Nat :=
  match r.get d.key with
  | some (.word x) => maskU d.bits x
  | _ => 0

def Point.rank (d : Point) (r : Rt) :=
  if d.floor = 0 then 2^d.bits - d.value r else d.value r

def Point.credit (d : Point) (r : Rt) := d.base + d.scale * d.rank r

def Point.peak (d : Point) := d.base + d.scale * 2^d.bits

theorem peak (d : Point) (r : Rt) : d.credit r ≤ d.peak := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold Point.rank
  split
  · exact Nat.sub_le ..
  · unfold Point.value
    split
    · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
    · exact Nat.zero_le _

theorem atStep {i : Nat} {st : Stmt} (run : Run r xs t) (hit : xs[i]? = some st) :
    ∃ a b, Run r (xs.take i) a ∧ Transfer st a b ∧ Run b (xs.drop (i+1)) t := by
  induction run generalizing i with
  | nil => simp at hit
  | cons step rest ih =>
    cases i with
    | zero =>
      simp at hit
      subst st
      exact ⟨_, _, .nil _, step, rest⟩
    | succ i =>
      obtain ⟨_, _, pre, mid, post⟩ := ih (by simpa using hit : _[i]? = some st)
      exact ⟨_, _, .cons step pre, mid, post⟩

def kept (key : String) (xs : List Stmt) := xs.all (·.result != some key)

theorem kept_sound (run : Run r xs t) (ok : kept dst xs = true) :
    t.get dst = r.get dst := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    simp only [kept, List.all_cons, Bool.and_eq_true, bne_iff_ne] at ok
    exact (ih ok.2).trans (step.frame _ ok.1)

/-- Only a leading parallel phi group can rename the incoming word. -/
def renamePhi (p src dst : String) : List Stmt → Bool
  | [] => false
  | st :: rest =>
    match st.body with
    | .phi _ inc =>
      if st.result == some dst then
        (inc.find? (·.2 == p)).any (fun v => match v.1 with | .reg n => n == src | _ => false) && kept dst rest
      else renamePhi p src dst rest
    | _ => false

theorem rename_sound (run : Run r xs t) (hp : r.pred = p)
    (ok : renamePhi p src dst xs = true) : t.get dst = r.phiSource.get src := by
  induction run with
  | nil => contradiction
  | @cons r a t st rest step tail ih =>
    simp only [renamePhi] at ok
    split at ok <;> try contradiction
    rename_i ty inc body
    have exec := step.scalar (by rw [body]; rfl)
    rw [body] at exec
    have same := phi_preserves_source exec
    split at ok
    · rename_i result
      rw [beq_iff_eq.mp result] at exec
      obtain ⟨hit, keep⟩ := Bool.and_eq_true_iff.mp ok
      rw [kept_sound tail keep]
      simp [applyInstr, hp, Option.bind_eq_some_iff] at exec
      obtain ⟨v, find, x, read, rfl⟩ := exec
      obtain ⟨_, find⟩ := find
      simp [find] at hit
      split at hit <;> try contradiction
      simp only [beq_iff_eq] at hit
      subst_vars
      simp only [evalScalar] at read
      rw [read]
      exact Loop.get_set_self ..
    · have pred : a.pred = r.pred := by
        have h := congrArg Rt.pred same
        exact h
      exact (ih (pred.trans hp) ok).trans (by rw [same])

def copies (p src dst : String) (xs : List Stmt) :=
  (src == dst && kept dst xs) || renamePhi p src dst xs

theorem copies_sound (run : Run (r.arrive p) xs t)
    (ok : copies p src dst xs = true) : t.get dst = r.get src := by
  simp only [copies, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ⟨rfl, h⟩ | h
  · exact kept_sound (r := r.arrive p) run h
  · exact rename_sound run rfl h


/-- A branch consuming a comparison forces both operands to be concrete.
For a countdown it also has to re-establish the stride lower bound. -/
def lower (w k : Nat) (side : Bool) (pred : IcmpPred) (rhs : Val) : Bool :=
  k == 0 || match rhs with
  | .int _ c =>
    let v := maskU w (mask w c)
    match pred with
    | .eq => !side && v == 0 && k == 1
    | .ne => side && v == 0 && k == 1
    | .ugt => side && decide (k ≤ v + 1)
    | .uge => side && decide (k ≤ v)
    | .ult => !side && decide (k ≤ v)
    | .ule => !side && decide (k ≤ v + 1)
    | _ => false
  | _ => false

theorem lower_sound {w k x y : Nat} {side : Bool} {q : IcmpPred} {rhs : Val}
    (ok : lower w k side q rhs = true) (read : evalScalar r w rhs = some (.word y))
    (cmp : compareInt q w x y = side) : k ≤ maskU w x := by
  unfold lower at ok
  rcases Bool.or_eq_true_iff.mp ok with zero | ok
  · simp [beq_iff_eq.mp zero]
  split at ok <;> try contradiction
  simp [evalScalar] at read
  subst y
  cases q <;> cases side <;>
    simp [compareInt, bne_iff_ne] at ok cmp <;> simp only [Word] at * <;> omega

abbrev Signal := Option (Val × Bool)
def Seen (r : Rt) : Signal → Prop
  | none => True
  | some (c, side) => ∃ x, evalVal r 1 c = some x ∧ (x != 0) = side

def guarded (z : Point) (xs : List Stmt) (s : Signal) : Bool :=
  match xs[xs.length - 1]?, s with
  | some ⟨some flag, .icmp q (.int w) (.reg key) rhs⟩, some (.reg c, side) =>
    flag == c && key == z.key && flag != key && width w == z.bits &&
      lower z.bits z.floor side q rhs
  | _, _ => false

theorem guarded_sound {s : Signal} (run : Run r xs t) (seen : Seen t s)
    (ok : guarded z xs s = true) :
    (∃ x, t.get z.key = some (.word x)) ∧ z.floor ≤ z.value t := by
  unfold guarded at ok
  split at ok <;> try contradiction
  rename_i flag q w key rhs c side hit
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨rfl, keyEq⟩, ne⟩, bits⟩, low⟩ := ok
  subst key
  obtain ⟨a, b, _, mid, tail⟩ := atStep run hit
  rw [List.drop_eq_nil_of_le (by omega)] at tail
  cases tail
  have exec := mid.scalar rfl
  obtain ⟨v, eval, same⟩ := seen
  change applyInstr a (some flag) (.icmp q (.int w) (.reg z.key) rhs) = some t at exec
  have size : (if (IcmpType.int w == 0) then 32 else (IcmpType.int w).bits) = width w := rfl
  simp only [applyInstr, size, Option.bind_eq_bind, Option.bind_eq_some_iff, evalScalar] at exec
  obtain ⟨x, read, y, arg, result⟩ := exec
  cases x <;> cases y <;> simp at result <;> subst t <;>
    simp [evalVal, evalScalar, Rt.bindResult, Loop.get_set_self, Scalar.concrete] at eval
  rename_i x y
  have get := mid.frame z.key (by simpa using ne)
  rw [read] at get
  refine ⟨⟨x, get⟩, ?_⟩
  simp only [Point.value, get, ← bits]
  rw [← bits] at low
  apply lower_sound low arg
  subst v
  have flagValue (b : Bool) : ((if b then 1 else 0 : Nat) != 0) = b := by cases b <;> rfl
  rw [flagValue] at same
  simpa [width] using same

def progress (op : BinOp) (fl : Flags) (w k y : Nat) : Bool :=
  let v := maskU w y
  match op with
  | .add => if k == 0 then fl.nuw && decide (0 < v)
            else decide (2^w ≤ k + v)
  | .sub => decide (0 < v ∧ v ≤ k)
  | _ => false

/-- A defined increment cannot wrap under nuw. For a decrement, the
incoming guard covers the stride, including a negative addend. -/
theorem progress_sound {op : BinOp} {fl : Flags} {w k x y v : Nat}
    (ok : progress op fl w k y = true) (bound : k ≤ maskU w x)
    (run : evalBinary op fl w (.word x) (.word y) = some (.word v)) :
    if k = 0 then 2^w - maskU w v < 2^w - maskU w x else maskU w v < maskU w x := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos w)
  have hy := Nat.mod_lt y (Nat.two_pow_pos w)
  simp only [maskU, Word] at bound ⊢
  cases op <;> simp only [progress, maskU] at ok <;> try contradiction
  · simp only [evalBinary, deferred, evalBinop, BitVec.toNat_ofNat, maskU] at run
    split at run
    · simp at run
    rename_i fits
    split at run <;> simp at run
    subst v
    simp only [Word] at *
    rw [Nat.mod_mod]
    rw [Nat.add_mod]
    split at ok
    · rename_i hz
      simp at hz ok
      simp [ok.1] at fits
      rw [Nat.mod_eq_of_lt fits]
      have pos : 0 < y % 2^w := of_decide_eq_true ok.2
      split <;> omega
    · rename_i hz
      simp at hz ok
      have big : 2^w ≤ k + y % 2^w := of_decide_eq_true ok
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      split <;> omega
  · simp only [evalBinary, deferred, evalBinop, BitVec.toNat_ofNat, maskU] at run
    split at run
    · simp at run
    split at run <;> simp at run
    subst v
    simp only [Word] at *
    have stride : 0 < y % 2^w ∧ y % 2^w ≤ k := of_decide_eq_true ok
    rw [Nat.mod_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    split <;> omega

def advances (d z : Point) (xs : List Stmt) : Bool :=
  match xs[d.update]? with
  | some ⟨some key, .binop op fl w (.reg input) (.int _ c)⟩ =>
    key == z.key && width w == d.bits &&
      copies d.pred d.key input (xs.take d.update) &&
      kept key (xs.drop (d.update + 1)) &&
      progress op fl d.bits d.floor (mask d.bits c)
  | _ => false

theorem advances_sound (run : Run (r.arrive d.pred) xs t)
    (bound : d.floor ≤ d.value r) (ok : advances d z xs = true)
    (concrete : ∃ v, t.get z.key = some (.word v))
    (bits : d.bits = z.bits) (floor : d.floor = z.floor) :
    z.rank t < d.rank r := by
  unfold advances at ok
  split at ok <;> try contradiction
  rename_i key op fl w input lit c hit
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl, size⟩, copy⟩, keep⟩, move⟩ := ok
  obtain ⟨a, b, pre, step, post⟩ := atStep run hit
  obtain ⟨v, get⟩ := concrete
  rw [kept_sound post keep] at get
  have exec := step.scalar rfl
  simp only [applyInstr, ← width.eq_def, size, evalScalar, copies_sound pre copy,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at exec
  obtain ⟨x, read, _, rfl, y, bin, rfl⟩ := exec
  simp only [Rt.bindResult, Loop.get_set_self, Option.some.injEq] at get
  subst y
  simp only [Point.value, read] at bound
  simp only [Point.rank, Point.value, kept_sound post keep, Rt.bindResult, Loop.get_set_self,
    read, ← bits, ← floor]
  cases x with
  | word x =>
    have h := progress_sound move bound bin
    split at h <;> simp_all only [↓reduceIte]
  | poison => cases op <;> simp [progress, evalBinary, deferred] at move bin


/-- Every edge pays the whole block. A reset pays the worst case of
the next component, a copy spends fixed credit, and a strict step can
recover one scale unit for the next traversal. -/
def pays (d z : Point) (xs : List Stmt) (s : Signal) : Bool :=
  let cost := xs.length + 1
  (decide (cost + z.peak ≤ d.base) && (z.floor == 0 || guarded z xs s)) ||
    (d.bits == z.bits && d.floor == z.floor && d.scale == z.scale &&
      ((decide (cost + z.base ≤ d.base) && copies d.pred d.key z.key xs) ||
       (decide (cost + z.base ≤ d.base + d.scale) && guarded z xs s && advances d z xs)))

theorem pays_sound {s : Signal} (run : Run (r.arrive d.pred) xs t)
    (bound : d.floor ≤ d.value r) (seen : Seen t s) (ok : pays d z xs s = true) :
    z.floor ≤ z.value t ∧ xs.length + 1 + z.credit t ≤ d.credit r := by
  simp only [pays, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  rcases ok with ⟨cost, init⟩ | ⟨⟨⟨bits, floor⟩, scale⟩, step⟩
  · refine ⟨?_, ?_⟩
    · rcases init with eq | guard
      · simp [eq]
      · exact (guarded_sound run seen guard).2
    · have le := peak z t
      unfold Point.credit at le ⊢
      omega
  · rcases step with ⟨cost, copy⟩ | ⟨⟨cost, guard⟩, move⟩
    · have same : z.value t = d.value r := by
        simp only [Point.value, copies_sound run copy, bits]
      have rank : z.rank t = d.rank r := by simp only [Point.rank, same, bits, floor]
      simp only [Point.credit, rank, scale, same, ← floor]
      omega
    · obtain ⟨get, low⟩ := guarded_sound run seen guard
      have drop := Nat.mul_le_mul_left d.scale (advances_sound run bound move get bits floor)
      rw [Nat.mul_succ] at drop
      refine ⟨low, ?_⟩
      simp only [Point.credit, ← scale]
      omega

def successorsOK (d : Point) (go : Nat → String → Signal → Bool) (term : Term) :=
  match term with
  | .ret _ | .unreachable => true
  | .br l => go d.yes l none
  | .cbr c y n => go d.yes y (some (c, true)) && go d.no n (some (c, false))
  | _ => false

def checkPoint (fn : Fn) (a : Plan) (d : Point) : Bool :=
  (fn.blocks.find? (·.label == d.label)).any fun b =>
    let go (i : Nat) (l : String) (s : Signal) := a[i]?.any fun z =>
      z.pred == b.label && z.label == l && pays d z b.body s
    decide (b.body.length < d.base) &&
      successorsOK d go b.term

def covers (fn : Fn) (a : Plan) (limit : Nat) :=
  a.all (checkPoint fn a) &&
    a[0]?.any fun e => e.pred == "" && e.label == "entry" &&
      e.floor == 0 && decide (e.peak ≤ limit)

def check (fn : Fn) (a : Plan) (limit : Nat) :=
  Cutpoint.internalBody fn && covers fn a limit

def checkReturning (fn : Fn) (a : Plan) (limit : Nat) :=
  LoopBound.returningBody fn && covers fn a limit

variable {a : Plan}

theorem jump {term : Term} {ty : Ty} {l : String}
    {go : Nat → String → Signal → Bool}
    (ok : successorsOK d go term = true)
    (run : finish t ty term = some (.jump l)) :
    ∃ i s, go i l s = true ∧ Seen t s := by
  cases term <;> simp only [successorsOK] at ok <;> try contradiction
  case ret => have := SSA.jump run; contradiction
  case br =>
    simp [finish] at run
    exact ⟨d.yes, none, run ▸ ok, trivial⟩
  case cbr c y n =>
    simp [finish, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, rfl⟩ := run
    obtain ⟨yes, no⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : x = 0
    · exact ⟨d.no, some (c, false), by simpa [h] using no, x, hx, by simp [h]⟩
    · exact ⟨d.yes, some (c, true), by simpa [h] using yes, x, hx, by simp [h]⟩

theorem points_sound (all : a.all (checkPoint fn a) = true) (mem : d ∈ a)
    (found : fn.blocks.find? (·.label == d.label) = some b)
    (bound : d.floor ≤ d.value r) :
    Within (d.credit r) (.running ⟨fn, b, r.arrive d.pred⟩) := by
  generalize eq : d.credit r = budget
  induction budget using Nat.strongRecOn generalizing d b r with
  | ind budget ih =>
    have ok : checkPoint fn a d = true := by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
      exact Array.all_eq_true.mp all i hi
    simp only [checkPoint, found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨cost, branches⟩ := ok
    let m := budget - (b.body.length + 1)
    have total : m + b.body.length + 1 = budget := by
      unfold m
      unfold Point.credit at eq
      omega
    rw [← total]
    have valid : Valid (r.arrive d.pred) ⟨[], none⟩ := ⟨fun _ => trivial, trivial⟩
    apply block_run (g := none) valid trivial
    · intro t trace _ _ l run target hit
      obtain ⟨i, s, go, seen⟩ := jump (d := d)
        (go := fun i l s => a[i]?.any fun z =>
          z.pred == b.label && z.label == l && pays d z b.body s) branches run
      cases row : a[i]? with
      | none => simp [row] at go
      | some z =>
        simp only [row, Option.any_some, Bool.and_eq_true, beq_iff_eq] at go
        obtain ⟨⟨pred, label⟩, pay⟩ := go
        obtain ⟨low, le⟩ := pays_sound trace bound seen pay
        rw [← pred]
        rw [← label] at hit
        exact (ih (z.credit t) (by omega) (Array.mem_of_getElem? row) hit low rfl).mono
          (by unfold m; omega)

private theorem covered {limit : Nat} (ok : covers fn a limit = true) :
    ∃ b, fn.blocks.find? (·.label == "entry") = some b ∧
      ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩) := by
  obtain ⟨all, start⟩ := Bool.and_eq_true_iff.mp ok
  cases row : a[0]? with
  | none => simp [row] at start
  | some d =>
    simp only [row, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at start
    obtain ⟨⟨⟨pred, label⟩, low⟩, le⟩ := start
    have mem := Array.mem_of_getElem? row
    have valid : checkPoint fn a d = true := by
      obtain ⟨hi, heq⟩ := Array.getElem?_eq_some_iff.mp row
      rw [← heq]
      exact Array.all_eq_true.mp all 0 hi
    cases found : fn.blocks.find? (·.label == d.label) with
    | none => simp [checkPoint, found] at valid
    | some b =>
      refine ⟨b, label ▸ found, fun args rt => ?_⟩
      have h := points_sound (r := entryState fn args rt) all mem found (by simp [low])
      rw [pred] at h
      exact h.mono (Nat.le_trans (peak d _) le)

theorem verified {limit : Nat} (ok : check fn a limit = true) :
    LoopBound.Verified fn limit := by
  obtain ⟨inside, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, found, within⟩ := covered rest
  exact verified_of_within inside found within

theorem verifiedReturning {limit : Nat} (ok : checkReturning fn a limit = true) :
    LoopBound.VerifiedReturning fn limit := by
  obtain ⟨inside, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, found, within⟩ := covered rest
  exact verifiedReturning_of_within inside found within

end Linear
end Solver.Certificate.InductiveBound
