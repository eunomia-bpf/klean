import Solver.Resource.FlowLift

/-!
# Counter paths split on repeated branch values

A block can be copied for each set of branch outcomes under which control
reaches it. `checkSplits` compares such a graph with the original one, whose
blocks say which values they define and which outcome each transfer needs.
A definition forgets what was known about its value, so a loop which computes
the value again, or a copy through an instruction with an unknown result,
carries no fact. The search which builds the split graph needs no trust.

Values are abstract. That a branch needs the outcome on its arm, and that a
value changes only in a block which defines it, are parts of the control-flow
premise of `CorrelatedVerified`.
-/

namespace Solver.Resource.Correlated
open Solver.Core

abbrev Val := Nat → Bool
abbrev Facts := List (Nat × Bool)

def Holds (ρ : Val) (facts : Facts) : Prop := ∀ p ∈ facts, ρ p.1 = p.2

/-- A block of the original graph. `defs` are the values it defines. A transfer
with a condition is taken only if the value has that outcome on leaving. -/
structure GBlock where
  acts : List Act
  defs : List Nat
  succ : List (Nat × Option (Nat × Bool))
  ret : Bool

abbrev GFn := List GBlock

/-- `origin` names, for each block of the split graph of `fn`, the original
block it copies and the outcomes known on entry to it. -/
structure Split where
  fn : Nat
  orig : GFn
  origin : List (Nat × Facts)

def find (ss : List Split) (f : Nat) : Option Split := ss.find? fun s => s.fn == f

/-- A function without a split is its own original graph. -/
def plain (F : Fn) : GFn := F.blocks.map fun B => ⟨B.acts, [], B.succ.map (·, none), B.ret⟩

def original (t : Tree) (ss : List Split) (f : Nat) : Option GFn :=
  match find ss f with
  | some s => some s.orig
  | none => (t.lookup f).map plain

def originOf (ss : List Split) (f n : Nat) : Option (Nat × Facts) :=
  match find ss f with
  | some s => s.origin[n]?
  | none => some (n, [])

/-- What is still known after a block which defines `defs`. -/
def kept (defs : List Nat) (facts : Facts) : Facts := facts.filter fun p => !defs.contains p.1

def refuted (facts : Facts) : Option (Nat × Bool) → Bool
  | none => false
  | some c => facts.contains (c.1, !c.2)

/-- Split block `m` may stand for original block `j` when `known` holds. -/
def stands (F : Fn) (s : Split) (j : Nat) (known : Facts) (N : GBlock) (m : Nat) : Bool :=
  (F.blocks[m]?).any fun N' => decide (N'.acts = N.acts) &&
    (s.origin[m]?).any fun o => o.1 == j && o.2.all known.contains

def checkBlock (F : Fn) (s : Split) (n : Nat) (B' : Block) : Bool :=
  (s.origin[n]?).any fun o => (s.orig[o.1]?).all fun B =>
    (!B.ret || B'.ret) && B.succ.all fun e => (s.orig[e.1]?).all fun N =>
      refuted (kept B.defs o.2) e.2 ||
        B'.succ.any (stands F s e.1 (e.2.toList ++ kept B.defs o.2) N)

def checkSplit (F : Fn) (s : Split) : Bool :=
  ((s.orig[0]?).all fun B => (F.blocks[0]?).any fun B' => decide (B'.acts = B.acts)) &&
  ((s.origin[0]?).any fun o => o.1 == 0 && o.2.isEmpty) &&
  (List.range F.blocks.length).all fun n => (F.blocks[n]?).all (checkBlock F s n)

def checkSplits (t : Tree) (ss : List Split) : Bool :=
  ss.all fun s => (t.lookup s.fn).any fun F => checkSplit F s

/-- A state of the original program. Each frame has its own values. -/
structure GState where
  count : Nat
  failed : Bool
  stack : List (Frame × Val)

inductive GStep (t : Tree) (ss : List Split) : GState → GState → Prop where
  /-- A counter action, with the same effect as in the summary machine. -/
  | act {c c' fl f b a r v v' k ρ} :
      Step t ⟨c, false, [⟨f, b, a :: r, v⟩]⟩ ⟨c', fl, [⟨f, b, r, v'⟩]⟩ →
      GStep t ss ⟨c, false, (⟨f, b, a :: r, v⟩, ρ) :: k⟩ ⟨c', fl, (⟨f, b, r, v'⟩, ρ) :: k⟩
  | call {c f b r v k g G B ρ ρ₀} : original t ss g = some G → G[0]? = some B →
      GStep t ss ⟨c, false, (⟨f, b, .call g :: r, v⟩, ρ) :: k⟩
        ⟨c, false, (⟨g, 0, B.acts, none⟩, ρ₀) :: (⟨f, b, r, v⟩, ρ) :: k⟩
  | jump {c f b v j cond k G B N ρ ρ'} : original t ss f = some G → G[b]? = some B →
      (j, cond) ∈ B.succ → G[j]? = some N → (∀ v, v ∉ B.defs → ρ' v = ρ v) →
      (∀ p, cond = some p → ρ' p.1 = p.2) →
      GStep t ss ⟨c, false, (⟨f, b, [], v⟩, ρ) :: k⟩ ⟨c, false, (⟨f, j, N.acts, v⟩, ρ') :: k⟩
  | ret {c f b v k G B ρ} : original t ss f = some G → G[b]? = some B → B.ret = true →
      GStep t ss ⟨c, false, (⟨f, b, [], v⟩, ρ) :: k⟩ ⟨c, false, k⟩

inductive GSteps (t : Tree) (ss : List Split) : GState → GState → Prop where
  | refl (s) : GSteps t ss s s
  | tail {s u v} : GSteps t ss s u → GStep t ss u v → GSteps t ss s v

variable {t : Tree} {ss : List Split}

/-- What the simulation needs from one function. -/
private structure Refines (ss : List Split) (f : Nat) (F : Fn) (G : GFn) : Prop where
  entry : ∀ B, G[0]? = some B →
    ∃ B', F.blocks[0]? = some B' ∧ originOf ss f 0 = some (0, []) ∧ B'.acts = B.acts
  block : ∀ n b facts B' B, F.blocks[n]? = some B' → originOf ss f n = some (b, facts) →
    G[b]? = some B → (B.ret = true → B'.ret = true) ∧
    ∀ j cond N, (j, cond) ∈ B.succ → G[j]? = some N → ∀ ρ ρ' : Val, Holds ρ facts →
      (∀ v, v ∉ B.defs → ρ' v = ρ v) → (∀ p, cond = some p → ρ' p.1 = p.2) →
      ∃ m ∈ B'.succ, ∃ N' fs, F.blocks[m]? = some N' ∧ N'.acts = N.acts ∧
        originOf ss f m = some (j, fs) ∧ Holds ρ' fs

private theorem plain_get {F : Fn} {n : Nat} {B : GBlock} (h : (plain F)[n]? = some B) :
    ∃ B', F.blocks[n]? = some B' ∧ B = ⟨B'.acts, [], B'.succ.map (·, none), B'.ret⟩ := by
  simp only [plain, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨B', h, rfl⟩ := h
  exact ⟨B', h, rfl⟩

private theorem refines (ok : check t = true) (sp : checkSplits t ss = true) {f : Nat} {G : GFn}
    (hg : original t ss f = some G) : ∃ F, t.lookup f = some F ∧ Refines ss f F G := by
  unfold original at hg
  cases hs : find ss f with
  | none =>
    simp only [hs, Option.map_eq_some_iff] at hg
    obtain ⟨F, hf, rfl⟩ := hg
    have origin : ∀ n, originOf ss f n = some (n, []) := by intro n; simp [originOf, hs]
    have checked : checkFn t F = true := List.all_eq_true.mp ok F (Tree.member hf)
    refine ⟨F, hf, fun B h => ?_, fun n b facts B' B hn ho hb => ?_⟩
    · obtain ⟨B', h', rfl⟩ := plain_get h
      exact ⟨B', h', origin 0, rfl⟩
    · rw [origin n] at ho
      cases ho
      obtain ⟨B'', h'', rfl⟩ := plain_get hb
      rw [hn] at h''
      cases h''
      refine ⟨id, fun j cond N mem hj ρ ρ' _ _ _ => ?_⟩
      obtain ⟨m, mm, e⟩ := List.mem_map.mp mem
      cases e
      obtain ⟨N', hN', rfl⟩ := plain_get hj
      exact ⟨_, mm, N', [], hN', rfl, origin _, by simp [Holds]⟩
  | some s =>
    simp only [hs, Option.some.injEq] at hg
    subst hg
    have name : s.fn = f := by simpa using List.find?_some hs
    have one := List.all_eq_true.mp sp s (List.mem_of_find?_eq_some hs)
    rw [name, Option.any_eq_true] at one
    obtain ⟨F, hf, one⟩ := one
    simp only [checkSplit, Bool.and_eq_true, List.all_eq_true, List.mem_range] at one
    obtain ⟨⟨first, zero⟩, blocks⟩ := one
    have origin : ∀ n, originOf ss f n = s.origin[n]? := by intro n; simp [originOf, hs]
    refine ⟨F, hf, fun B h => ?_, fun n b facts B' B hn ho hb => ?_⟩
    · rw [h, Option.all_some, Option.any_eq_true] at first
      obtain ⟨B', h', acts⟩ := first
      rw [Option.any_eq_true] at zero
      obtain ⟨⟨b, facts⟩, ho, z⟩ := zero
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at z
      obtain ⟨rfl, rfl⟩ := z
      exact ⟨B', h', by rw [origin]; exact ho, of_decide_eq_true acts⟩
    · have lt : n < F.blocks.length := (List.getElem?_eq_some_iff.mp hn).1
      have c := blocks n lt
      rw [origin] at ho
      simp only [hn, Option.all_some, checkBlock, ho, Option.any_some, hb, Bool.and_eq_true,
        List.all_eq_true] at c
      obtain ⟨ret, succ⟩ := c
      refine ⟨fun h => by simpa [h] using ret, fun j cond N mem hj ρ ρ' holds same taken => ?_⟩
      have still : Holds ρ' (kept B.defs facts) := by
        intro p h
        simp only [kept, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at h
        rw [same p.1 h.2]
        exact holds p h.1
      have edge := succ (j, cond) mem
      simp only [hj, Option.all_some, Bool.or_eq_true, List.any_eq_true] at edge
      rcases edge with no | ⟨m, mm, covered⟩
      · cases cond with
        | none => simp [refuted] at no
        | some p =>
          simp only [refuted, List.contains_iff_mem] at no
          have a := still _ no
          rw [taken p rfl] at a
          simp at a
      · simp only [stands, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at covered
        obtain ⟨N', hN', acts, ⟨j', fs⟩, hm, rfl, sub⟩ := covered
        refine ⟨m, mm, N', fs, hN', acts, by rw [origin]; exact hm, fun p h => ?_⟩
        rcases List.mem_append.mp (sub p h) with new | old
        · exact taken p (Option.mem_toList.mp new)
        · exact still p old

/-- A frame of the original program and the split frame which stands for it. -/
private structure Rel (t : Tree) (ss : List Split) (g : Frame × Val) (fr : Frame) : Prop where
  fn : g.1.fn = fr.fn
  rest : g.1.rest = fr.rest
  mark : g.1.mark = fr.mark
  known : ∃ facts, originOf ss fr.fn fr.block = some (g.1.block, facts) ∧ Holds g.2 facts
  here : ∃ F B', t.lookup fr.fn = some F ∧ F.blocks[fr.block]? = some B'

private inductive Stack (t : Tree) (ss : List Split) : List (Frame × Val) → List Frame → Prop where
  | nil : Stack t ss [] []
  | cons {g fr gs frs} : Rel t ss g fr → Stack t ss gs frs → Stack t ss (g :: gs) (fr :: frs)

/-- An action of one frame does not read the block index or the callers. -/
private theorem lift_act {c c' : Nat} {fl : Bool} {f b : Nat} {a : Act} {r : List Act}
    {v v' : Option Nat} (h : Step t ⟨c, false, [⟨f, b, a :: r, v⟩]⟩ ⟨c', fl, [⟨f, b, r, v'⟩]⟩)
    (n : Nat) (k : List Frame) :
    Step t ⟨c, false, ⟨f, n, a :: r, v⟩ :: k⟩ ⟨c', fl, ⟨f, n, r, v'⟩ :: k⟩ := by
  cases h with
  | acq => exact .acq
  | rel le => exact .rel le
  | relShort short => exact .relShort short
  | need => exact .need
  | needZero => exact .needZero
  | save => exact .save
  | restore => exact .restore
  | restoreUnset => exact .restoreUnset
  | set => exact .set

private theorem simulate (ok : check t = true) (sp : checkSplits t ss = true) {s u : GState}
    (step : GStep t ss s u) {frs : List Frame} (stack : Stack t ss s.stack frs) :
    ∃ frs', Steps t ⟨s.count, s.failed, frs⟩ ⟨u.count, u.failed, frs'⟩ ∧
      Stack t ss u.stack frs' := by
  have one : ∀ {a b : State}, Step t a b → Steps t a b := fun h => .tail (.refl _) h
  cases step with
  | @act c c' fl f b a r v v' k ρ h =>
    cases stack with
    | @cons _ fr _ frs rel below =>
      obtain ⟨hfn, hrest, hmark, known, here⟩ := rel
      obtain ⟨f', n, r', v''⟩ := fr
      dsimp only at hfn hrest hmark known here
      subst hfn hrest hmark
      exact ⟨⟨f, n, r, v'⟩ :: frs, one (lift_act h n frs), .cons ⟨rfl, rfl, rfl, known, here⟩ below⟩
  | @call c f b r v k g G B ρ ρ₀ hg hB =>
    cases stack with
    | @cons _ fr _ frs rel below =>
      obtain ⟨hfn, hrest, hmark, known, here⟩ := rel
      obtain ⟨f', n, r', v'⟩ := fr
      dsimp only at hfn hrest hmark known here
      subst hfn hrest hmark
      obtain ⟨F, hF, ref⟩ := refines ok sp hg
      obtain ⟨B', h0, origin, acts⟩ := ref.entry B hB
      refine ⟨⟨g, 0, B'.acts, none⟩ :: ⟨f, n, r, v⟩ :: frs, one (.call hF h0),
        .cons ⟨rfl, acts.symm, rfl, ⟨[], origin, by simp [Holds]⟩, F, B', hF, h0⟩
          (.cons ⟨rfl, rfl, rfl, known, here⟩ below)⟩
  | @jump c f b v j cond k G B N ρ ρ' hg hB mem hN same taken =>
    cases stack with
    | @cons _ fr _ frs rel below =>
      obtain ⟨hfn, hrest, hmark, ⟨facts, origin, holds⟩, F, B', hF, hn⟩ := rel
      obtain ⟨f', n, r', v'⟩ := fr
      dsimp only at hfn hrest hmark origin holds hF hn
      subst hfn hrest hmark
      obtain ⟨F', hF', ref⟩ := refines ok sp hg
      rw [hF] at hF'
      cases hF'
      obtain ⟨m, mm, N', fs, hm, acts, origin', holds'⟩ :=
        (ref.block n b facts B' B hn origin hB).2 j cond N mem hN ρ ρ' holds same taken
      exact ⟨⟨f, m, N'.acts, v⟩ :: frs, one (.jump hF hn mm hm),
        .cons ⟨rfl, acts.symm, rfl, ⟨fs, origin', holds'⟩, F, N', hF, hm⟩ below⟩
  | @ret c f b v k G B ρ hg hB hr =>
    cases stack with
    | @cons _ fr _ frs rel below =>
      obtain ⟨hfn, hrest, hmark, ⟨facts, origin, _⟩, F, B', hF, hn⟩ := rel
      obtain ⟨f', n, r', v'⟩ := fr
      dsimp only at hfn hrest hmark origin hF hn
      subst hfn hrest hmark
      obtain ⟨F', hF', ref⟩ := refines ok sp hg
      rw [hF] at hF'
      cases hF'
      exact ⟨frs, one (.ret hF hn ((ref.block n b facts B' B hn origin hB).1 hr)), below⟩

def ginitial (f : Nat) (B : GBlock) (c₀ : Nat) (ρ : Val) : GState :=
  ⟨c₀, false, [(⟨f, 0, B.acts, none⟩, ρ)]⟩

def GState.view (u : GState) : State := ⟨u.count, u.failed, u.stack.map Prod.fst⟩

/-- The summary of the split graph bounds every execution of the original. -/
theorem sound_correlated (ok : check t = true) (sp : checkSplits t ss = true) {f : Nat} {F : Fn}
    {G : GFn} {B : GBlock} (hf : t.lookup f = some F) (hg : original t ss f = some G)
    (hb : G[0]? = some B) {c₀ : Nat} (req : F.sum.req ≤ c₀) {ρ : Val} {u : GState}
    (run : GSteps t ss (ginitial f B c₀ ρ) u) : Safe F.sum c₀ u.view := by
  obtain ⟨F', hF', ref⟩ := refines ok sp hg
  rw [hf] at hF'
  cases hF'
  obtain ⟨B', h0, origin, acts⟩ := ref.entry B hb
  have follow : ∃ frs, Steps t (initial f B' c₀) ⟨u.count, u.failed, frs⟩ ∧
      Stack t ss u.stack frs := by
    induction run with
    | refl =>
      exact ⟨_, .refl _,
        .cons ⟨rfl, acts.symm, rfl, ⟨[], origin, by simp [Holds]⟩, F, B', hf, h0⟩ .nil⟩
    | tail _ step ih =>
      obtain ⟨frs, before, stack⟩ := ih
      obtain ⟨frs', after, stack'⟩ := simulate ok sp step stack
      exact ⟨frs', before.trans after, stack'⟩
  obtain ⟨frs, steps, stack⟩ := follow
  have safe := sound ok hf h0 req steps
  refine ⟨safe.noUnderflow, safe.bounded, fun empty => safe.returned ?_⟩
  have none : u.stack = [] := List.map_eq_nil_iff.mp empty
  rw [none] at stack
  cases stack
  rfl

def correlatedContract {P : Platform} (read : MachineState P → GState) (s : Summary) (f : Nat)
    (B : GBlock) (c₀ : Nat) (ρ : Val) : Contract P where
  pre m := read m = ginitial f B c₀ ρ
  post m := Safe s c₀ (read m).view
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def correlatedResidual {P : Platform} (t : Tree) (ss : List Split) (M : MachineSemantics P)
    (init : MachineState P) (read : MachineState P → GState) (f : Nat) (B : GBlock) (c₀ : Nat)
    (ρ : Val) : List Assumption :=
  [⟨"entry, call stack, counter and value binding", .binaryBinding,
      read init = ginitial f B c₀ ρ⟩,
   ⟨"control flow, branch values, definitions, callee identity and excluded effects",
      .binaryBinding,
      ∀ m l m', Reachable M init m → M.step m l m' → GSteps t ss (read m) (read m')⟩]

def CorrelatedVerified (t : Tree) (ss : List Split) (f : Nat) : Prop :=
  ∀ F G B, t.lookup f = some F → original t ss f = some G → G[0]? = some B →
    ∀ c₀, F.sum.req ≤ c₀ → ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
      (read : MachineState P → GState) (ρ : Val),
      AllAssumptionsHold (correlatedResidual t ss M init read f B c₀ ρ) →
        ContractSatisfied M init (correlatedContract read F.sum f B c₀ ρ)

theorem GSteps.trans {s u v : GState} (a : GSteps t ss s u) (b : GSteps t ss u v) :
    GSteps t ss s v := by
  induction b with
  | refl => exact a
  | tail _ step ih => exact .tail ih step

theorem verified_correlated (ok : check t = true) (sp : checkSplits t ss = true) (f : Nat) :
    CorrelatedVerified t ss f := by
  intro F G B hf hg hb c₀ req P M init read ρ ledger
  have start := ledger.1
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro m reach
  have both : Reachable M init m ∧ GSteps t ss (ginitial f B c₀ ρ) (read m) := by
    refine Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun m => Reachable M init m ∧ GSteps t ss (ginitial f B c₀ ρ) (read m))
      ⟨.refl _, by rw [start]; exact .refl _⟩ ?_ m reach
    intro a l b h step
    exact ⟨h.1.step step, h.2.trans (ledger.2.1 a l b h.1 step)⟩
  exact sound_correlated ok sp hf hg hb req both.2

end Solver.Resource.Correlated
