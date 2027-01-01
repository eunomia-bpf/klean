import Solver.Certificate.LinkedStack

/-! Step bounds for linked stack graphs. The same instruction may have
different ranks under different live return addresses. The last RET
counts as a step, but a cut immediately before SYSCALL costs zero. -/
namespace Solver.Certificate.LinkedStack
open Solver.Core X86

def rankOf (g : Graph) (ranks : List Nat) (key : Key) : Nat :=
  (((g.map Prod.fst).zip ranks).lookup key).getD 0

def remaining (rank : Key → Nat) (s : State) : Nat :=
  match context s with
  | none => 0
  | some c => rank ((cpu s).rip.toNat, c)

def decreasing (g : Graph) (rank : Key → Nat) : Bool :=
  g.all fun (key, bs) =>
    let nr := BitVec.ofNat 64 key.1 + BitVec.ofNat 64 bs.length
    (decode bs).any fun i =>
      if i.cut then rank key == 0 else
        0 < rank key && (targets key.2 nr i).all fun k => rank k < rank key

def checkRanks (g : Graph) (ranks : List Nat) (entry limit : Nat) : Bool :=
  let rank := rankOf g ranks
  ranks.length == g.length && rank (entry, initial) == limit && decreasing g rank

theorem Follows.decreases {g : Graph} {rank : Key → Nat} {s t : State}
    (edge : Follows g s t) (ok : decreasing g rank = true) :
    remaining rank t < remaining rank s := by
  obtain ⟨c, bs, i, ctx, row, dec, run, next⟩ := edge
  have cut : i.cut = false := by cases i <;> first | rfl | contradiction
  have h := List.all_eq_true.mp ok _ row
  simp only [dec, Option.any_some, cut, Bool.false_eq_true, ite_false,
    Bool.and_eq_true, decide_eq_true_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  unfold remaining
  rw [ctx]
  cases hd : context t with
  | none => exact h.1
  | some d => exact of_decide_eq_true (List.all_eq_true.mp h.2 _ (next d hd))

/-- Every prefix is bounded and some execution reaches a terminal
state. The machine has a unique successor whenever it can step. -/
def EndsWithin (g : Graph) (trap : Bool) (s : State) (limit : Nat) : Prop :=
  (∀ tr t, Steps (machine g) s tr t → tr.length ≤ limit) ∧
  ∃ tr t, Steps (machine g) s tr t ∧ finished trap t ∧ issue g t = none

theorem endsWithin {g : Graph} {entry peak : Nat} {trap : Bool} {base : Val}
    {rank : Key → Nat} (ok : check g peak trap entry = true)
    (down : decreasing g rank = true) (s : State) (inv : invariant g base s) :
    EndsWithin g trap s (remaining rank s) := by
  induction n : remaining rank s using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rcases progressAlong ok inv with ⟨done, stop⟩ | ⟨u, move, _, next, edge⟩
    · refine ⟨?_, [], s, .refl _, done, stop⟩
      intro tr t path
      cases path with
      | refl => exact Nat.zero_le _
      | step first _ => simp [machine, stop] at first
    have lt := edge.decreases down
    rw [n] at lt
    obtain ⟨bound, tr, t, path, done, stop⟩ := ih _ lt u next rfl
    refine ⟨?_, .tau :: tr, t, .step ⟨rfl, move⟩ path, done, stop⟩
    intro labels v steps
    cases steps with
    | refl => exact Nat.zero_le _
    | step first tail =>
      cases Option.some.inj (move.symm.trans first.2)
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (bound _ _ tail) lt)

def Bounded (addr bias : Nat) (g : Graph) (peak : Nat) (trap : Bool) (limit : Nat) : Prop :=
  Verified addr bias g peak trap ∧
  ∀ s : State, context s = some initial → (cpu s).stopped = false →
    (cpu s).rip.toNat = addr + bias → LinkedFlow.Bound (code g) s.memory →
    EndsWithin g trap s limit

theorem bounded {addr bias peak limit : Nat} {g : Graph} {trap : Bool}
    (ranks : List Nat) (ok : check g peak trap (addr + bias) = true)
    (valid : checkRanks g ranks (addr + bias) limit = true) :
    Bounded addr bias g peak trap limit := by
  have proof := verified (addr := addr) (bias := bias) ok
  refine ⟨proof, ?_⟩
  intro s start live rip bytes
  simp only [checkRanks, Bool.and_eq_true, beq_iff_eq] at valid
  have inv := (proof.1 s start live rip bytes).initPre.1
  simpa only [remaining, start, rip, valid.1.2] using endsWithin ok valid.2 s inv

open Solver.Machine.Relocation Solver.Machine.Image in
theorem Bounded.loaded {addr bias peak limit : Nat} {g : Graph} {trap : Bool}
    (proof : Bounded addr bias g peak trap limit)
    {file l} (_layout : LinkedImage.layout file bias = some l)
    (valid : LinkedImage.valid l (fun _ => 0) = true) (span : LinkedFlow.Projects l (code g))
    (values : Nat → BitVec 64) (s : State) (start : context s = some initial)
    (live : (cpu s).stopped = false) (rip : (cpu s).rip.toNat = addr + bias) :
    EndsWithin g trap {s with memory := load (patch l.img (l.fixes values)) s.memory} limit :=
  proof.2 _ start live rip (LinkedFlow.bound values valid span _)

/-- Propose longest-path ranks by visiting exits first. A cycle leaves
nodes unranked, without affecting the independent stack-window proof. -/
def proposeRanks (g : Graph) (entry : Nat) : Option (Nat × List Nat) := do
  let mut parents : Std.HashMap Key (List Key) := ∅
  let mut pending : Std.HashMap Key Nat := ∅
  let mut ranks : Std.HashMap Key Nat := ∅
  let mut todo := []
  for (key, bs) in g do
    let i ← decode bs
    let nr := BitVec.ofNat 64 key.1 + BitVec.ofNat 64 bs.length
    let children := targets key.2 nr i
    pending := pending.insert key children.length
    if children.isEmpty then
      todo := key :: todo
      ranks := ranks.insert key (if i.cut then 0 else 1)
    for child in children do
      parents := parents.insert child (key :: parents.getD child [])
  for _ in [:g.length] do
    let child :: rest := todo | none
    todo := rest
    let some cost := ranks[child]? | none
    for key in parents.getD child [] do
      let some (n+1) := pending[key]? | none
      pending := pending.insert key n
      ranks := ranks.insert key (max (ranks.getD key 0) (cost+1))
      if n == 0 then todo := key :: todo
  let limit ← ranks[(entry, initial)]?
  let values ← g.mapM fun (key, _) => ranks[key]?
  return (limit, values)

end Solver.Certificate.LinkedStack
