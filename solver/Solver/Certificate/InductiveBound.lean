import Solver.Certificate.LoopBound
import Solver.Llvm.LoopRefinement

/-! Indexed edge invariants for cyclic SSA step bounds. A rank is a
loop-carried unsigned word. Partitioning it lets the ordinary interval
transfer prove a strict drop for a whole range of inputs at once. -/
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
    (inside : Cutpoint.internalBody fn = true)
    (found : fn.blocks.find? (·.label == d.cut.label) = some b)
    (ih : ∀ z ∈ rows, z.limit < n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : visit rows d b n e back = true)
    (loop : ∀ out, back out = true →
      Covered fn d.cut.pred d.cut.label out (n - (b.body.length + 1))) :
    Covered fn d.cut.pred d.cut.label e n := by
  intro blk hit r holds
  have sameBlock := Option.some.inj (found.symm.trans hit)
  subst b
  have localBody := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp inside blk (List.mem_of_find?_eq_some hit))).2
  obtain ⟨cost, branchesOK⟩ := Bool.and_eq_true_iff.mp ok
  have lt : blk.body.length < n := of_decide_eq_true cost
  let a := start { d.cut with regs := e }
  have valid : Valid (r.arrive d.cut.pred) a := ⟨holds, rfl, holds⟩
  let m := n - (blk.body.length + 1)
  suffices Within (m + blk.body.length + 1) (.running ⟨fn, blk, r.arrive d.cut.pred⟩) by
    simpa only [show m + blk.body.length + 1 = n by unfold m; omega] using this
  apply block_sound (g := none) valid trivial
  · intro st mem c eq
    have hs := List.all_eq_true.mp localBody st mem
    rwa [eq] at hs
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
    (inside : Cutpoint.internalBody fn = true)
    (found : fn.blocks.find? (·.label == d.cut.label) = some b)
    (ih : ∀ z ∈ rows, z.limit < n → Covered fn z.cut.pred z.cut.label z.cut.regs z.limit)
    (ok : bands rows d b key lo ks hi n = true)
    (h : Holds r (restrict d.cut.regs key lo hi)) (get : r.get key = some (.word x)) :
    Within n (.running ⟨fn, b, r.arrive d.cut.pred⟩) := by
  induction x using Nat.strongRecOn generalizing r hi ks n with
  | ind x drop =>
    induction ks generalizing hi n with
    | nil => exact visit_sound inside found ih ok (by simp) b found r h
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
      · refine visit_sound inside found ih top ?_ b found r (narrow high u)
        intro out sub target locate t ht
        have next := subset_sound ht sub
        obtain ⟨z, less, val⟩ := descent (by omega) high next
        cases Option.some.inj (locate.symm.trans found)
        exact drop z less (fun a mem lt => ih a mem (by omega)) bottom next val
      · have below := narrow l (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge high))
        exact (lower (fun z mem lt => ih z mem (by omega)) bottom below).mono (Nat.sub_le ..)

theorem rows_sound (inside : Cutpoint.internalBody fn = true)
    (all : rows.all (checkRow fn rows) = true) (mem : d ∈ rows) :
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
      · exact visit_sound inside found smaller ok (by simp)
      · rename_i key ks _
        split at ok <;> try contradiction
        rename_i s hit
        intro dst locate r h
        have v := h key
        rw [hit] at v
        obtain ⟨x, get, l, u⟩ := v
        cases Option.some.inj (locate.symm.trans found)
        exact bands_sound inside found smaller ok (restrict_sound h get l u) get

/-- The step contract quantifies over *all* argument lists. Seed the
first parameter only when an empty list faults on the first instruction. -/
def strictFirst : Instr → Bool
  | .icmp _ _ (.reg _) _ | .binop _ _ _ (.reg _) _ | .trunc _ _ (.reg _) _ => true
  | _ => false

def seed (fn : Fn) (b : Block) : Env :=
  match fn.params, b.body with
  | (name, _) :: _, st :: _ => if strictFirst st.body then [(name, none)] else []
  | _, _ => []

def check (fn : Fn) (rows : Table) (limit : Nat) : Bool :=
  Cutpoint.internalBody fn && rows.all (checkRow fn rows) && decide (0 < limit) &&
    (fn.blocks.find? (·.label == "entry")).any fun blk =>
      edge rows limit 0 "" "entry" (seed fn blk)

private theorem empty_fault {st : Stmt} {rest : List Stmt} {label : String} {term : Term}
    (rt : Rt) (pos : 0 < n) (strict : strictFirst st.body = true) :
    Within n (.running ⟨fn, ⟨label, st :: rest, term⟩, entryState fn [] rt⟩) := by
  cases n with
  | zero => contradiction
  | succ n =>
    intro resolve
    unfold strictFirst at strict
    split at strict <;> try contradiction
    all_goals
      rename_i eq
      simp [next, eq, internal, applyInstr, evalScalar, entryState, Rt.get, fault]
      exact fun _ => stopped ..

theorem entryWithin {limit : Nat} (ok : check fn rows limit = true) :
    ∃ b, fn.blocks.find? (·.label == "entry") = some b ∧
      ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨inside, all⟩, pos⟩, entry⟩ := ok
  cases found : fn.blocks.find? (·.label == "entry") with
  | none => simp [found] at entry
  | some blk =>
    simp only [found, Option.any_some] at entry
    refine ⟨blk, rfl, ?_⟩
    intro args rt
    have start := edge_sound (fn := fn) (fun _ mem _ => rows_sound inside all mem)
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

theorem verified {limit : Nat} (ok : check fn rows limit = true) :
    LoopBound.Verified fn limit := by
  obtain ⟨_, found, within⟩ := entryWithin ok
  simp only [check, Bool.and_eq_true] at ok
  exact verified_of_within ok.1.1.1 found within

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

end Solver.Certificate.InductiveBound
