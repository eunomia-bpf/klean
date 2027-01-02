import Solver.Resource.FlowLift

/-!
# Counter summaries paired with the returned class

A try-acquisition holds the counter only when it returns nonzero. A summary here
pairs each net change with the zero/nonzero class of the returned value, and a
call binds that class to a value of the caller. Each block lists the states,
a height with the known classes, at which control can arrive, so branches on a
bound or repeated value drop the arm which the known class excludes. A value
whose class is unknown keeps both arms.

Values are abstract classes. That a branch needs the class on its arm, that a
value changes only where the graph says so, and what a block returns are parts
of the control-flow premise of `Verified`.
-/

namespace Solver.Resource.Returns
open Solver.Core

abbrev Val := Nat → Bool
abbrev Facts := List (Nat × Bool)

def Holds (ρ : Val) (facts : Facts) : Prop := ∀ p ∈ facts, ρ p.1 = p.2

/-- The class of a returned or copied value. -/
inductive Src where
  | const (b : Bool)
  | val (v : Nat)
  | any
  deriving Repr, DecidableEq

def Src.Gives (ρ : Val) : Src → Bool → Prop
  | .const c, b => b = c
  | .val v, b => b = ρ v
  | .any, _ => True

structure Out where
  delta : Int
  /-- `none` when the returned class is unknown. -/
  cls : Option Bool
  deriving Repr, DecidableEq

def Out.Allows (o : Out) (r : Bool) : Prop := ∀ c, o.cls = some c → r = c

structure Summary where
  req : Nat
  peak : Nat
  outs : List Out
  deriving Repr, DecidableEq

inductive Act where
  | acq (amount : Nat)
  | rel (amount : Nat)
  | need
  /-- `dest` is the caller's value which receives the returned class. -/
  | call (callee : Nat) (dest : Option Nat)
  deriving Repr, DecidableEq

structure Edge where
  target : Nat
  /-- The transfer needs this class on leaving the block. -/
  cond : Option (Nat × Bool)
  /-- Parallel copies made by the transfer. -/
  moves : List (Nat × Src)

structure Block where
  acts : List Act
  /-- Values given an unknown class by the block. -/
  defs : List Nat
  succ : List Edge
  ret : Option Src
  states : List (Int × Facts)

structure Fn where
  sum : Summary
  blocks : List Block

abbrev Graph := List Fn

def forget (vs : List Nat) (facts : Facts) : Facts := facts.filter fun p => !vs.contains p.1

def known (facts : Facts) : Src → Option Bool
  | .const b => some b
  | .val v => (facts.find? fun p => p.1 == v).map Prod.snd
  | .any => none

def bind (facts : Facts) (dest : Option Nat) (cls : Option Bool) : Facts :=
  match dest with
  | none => facts
  | some w => (cls.map (w, ·)).toList ++ forget [w] facts

def refuted (facts : Facts) : Option (Nat × Bool) → Bool
  | none => false
  | some c => facts.contains (c.1, !c.2)

/-- What is known after a transfer, from what was known on leaving. -/
def after (e : Edge) (facts : Facts) : Facts :=
  (e.moves.filterMap fun m => (known (e.cond.toList ++ facts) m.2).map (m.1, ·)) ++
    forget (e.moves.map Prod.fst) (e.cond.toList ++ facts)

def covers (b : Block) (h : Int) (facts : Facts) : Bool :=
  b.states.any fun s => s.1 == h && s.2.all facts.contains

def effect (g : Graph) : Act → Option (Summary × Option Nat)
  | .acq n => some (⟨0, n, [⟨n, none⟩]⟩, none)
  | .rel n => some (⟨n, 0, [⟨-(n : Int), none⟩]⟩, none)
  | .need => some (⟨1, 0, [⟨0, none⟩]⟩, none)
  | .call f dest => g[f]?.map fun F => (F.sum, dest)

def walk (g : Graph) (s : Summary) (done : Int → Facts → Bool) :
    List Act → Int → Facts → Bool
  | [], h, facts => decide (h ≤ s.peak) && done h facts
  | a :: rest, h, facts =>
    match effect g a with
    | none => false
    | some (c, dest) =>
      decide ((c.req : Int) ≤ h + s.req) && decide (h + c.peak ≤ s.peak) &&
        c.outs.all fun o => walk g s done rest (h + o.delta) (bind facts dest o.cls)

def done (f : Fn) (b : Block) (h : Int) (facts : Facts) : Bool :=
  (b.ret.all fun src => f.sum.outs.any fun o =>
      o.delta == h && o.cls.all fun c => known facts src == some c) &&
    b.succ.all fun e => refuted (forget b.defs facts) e.cond ||
      (f.blocks[e.target]?).any fun n => covers n h (after e (forget b.defs facts))

def checkFn (g : Graph) (f : Fn) : Bool :=
  (f.blocks[0]?).any (fun b => covers b 0 []) &&
    f.blocks.all fun b => b.states.all fun s => walk g f.sum (done f b) b.acts s.1 s.2

def checkPart (g part : Graph) : Bool := part.all (checkFn g)

theorem combine {g a b : Graph} (left : checkPart g a = true) (right : checkPart g b = true) :
    checkPart g (a ++ b) = true := by
  simp only [checkPart, List.all_append, Bool.and_eq_true] at *
  exact ⟨left, right⟩

def check (g : Graph) : Bool := checkPart g g

structure Frame where
  fn : Nat
  block : Nat
  rest : List Act
  val : Val
  /-- The value of the frame below which receives the returned class. -/
  dest : Option Nat

structure State where
  count : Nat
  failed : Bool
  /-- The class of the last returned value. -/
  result : Bool
  stack : List Frame

/-- The frames below a return of class `r`. -/
inductive Returned (dest : Option Nat) (r : Bool) : List Frame → List Frame → Prop where
  | nil : Returned dest r [] []
  | cons {f k ρ} : (∀ v, dest ≠ some v → ρ v = f.val v) → (∀ w, dest = some w → ρ w = r) →
      Returned dest r (f :: k) ({ f with val := ρ } :: k)

inductive Step (g : Graph) : State → State → Prop where
  | acq {c x f b n a ρ d k} :
      Step g ⟨c, false, x, ⟨f, b, .acq n :: a, ρ, d⟩ :: k⟩
        ⟨c + n, false, x, ⟨f, b, a, ρ, d⟩ :: k⟩
  | rel {c x f b n a ρ d k} : n ≤ c →
      Step g ⟨c, false, x, ⟨f, b, .rel n :: a, ρ, d⟩ :: k⟩
        ⟨c - n, false, x, ⟨f, b, a, ρ, d⟩ :: k⟩
  | relShort {c x f b n a ρ d k} : c < n →
      Step g ⟨c, false, x, ⟨f, b, .rel n :: a, ρ, d⟩ :: k⟩
        ⟨c, true, x, ⟨f, b, a, ρ, d⟩ :: k⟩
  | need {c x f b a ρ d k} :
      Step g ⟨c + 1, false, x, ⟨f, b, .need :: a, ρ, d⟩ :: k⟩
        ⟨c + 1, false, x, ⟨f, b, a, ρ, d⟩ :: k⟩
  | needZero {x f b a ρ d k} :
      Step g ⟨0, false, x, ⟨f, b, .need :: a, ρ, d⟩ :: k⟩
        ⟨0, true, x, ⟨f, b, a, ρ, d⟩ :: k⟩
  | call {c x f b a ρ d k i w G B ρ₀} : g[i]? = some G → G.blocks[0]? = some B →
      Step g ⟨c, false, x, ⟨f, b, .call i w :: a, ρ, d⟩ :: k⟩
        ⟨c, false, x, ⟨i, 0, B.acts, ρ₀, w⟩ :: ⟨f, b, a, ρ, d⟩ :: k⟩
  | jump {c x f b ρ d k F B e N ρ₁ ρ₂} : g[f]? = some F → F.blocks[b]? = some B → e ∈ B.succ →
      F.blocks[e.target]? = some N →
      (∀ v, v ∉ B.defs → ρ₁ v = ρ v) → (∀ p, e.cond = some p → ρ₁ p.1 = p.2) →
      (∀ v, v ∉ e.moves.map Prod.fst → ρ₂ v = ρ₁ v) →
      (∀ m ∈ e.moves, m.2.Gives ρ₁ (ρ₂ m.1)) →
      Step g ⟨c, false, x, ⟨f, b, [], ρ, d⟩ :: k⟩
        ⟨c, false, x, ⟨f, e.target, N.acts, ρ₂, d⟩ :: k⟩
  | ret {c x f b ρ d k k' F B src r} : g[f]? = some F → F.blocks[b]? = some B →
      B.ret = some src → src.Gives ρ r → Returned d r k k' →
      Step g ⟨c, false, x, ⟨f, b, [], ρ, d⟩ :: k⟩ ⟨c, false, r, k'⟩

inductive Steps (g : Graph) : State → State → Prop where
  | refl (s) : Steps g s s
  | tail {s u v} : Steps g s u → Step g u v → Steps g s v

theorem Steps.trans {g : Graph} {s u v : State} (a : Steps g s u) (b : Steps g u v) :
    Steps g s v := by
  induction b with
  | refl => exact a
  | tail _ step ih => exact .tail ih step

private theorem holds_forget {ρ ρ' : Val} {facts : Facts} {vs : List Nat} (h : Holds ρ facts)
    (same : ∀ v, v ∉ vs → ρ' v = ρ v) : Holds ρ' (forget vs facts) := by
  intro p m
  simp only [forget, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at m
  rw [same p.1 m.2]
  exact h p m.1

private theorem holds_known {ρ : Val} {facts : Facts} {src : Src} {c r : Bool}
    (h : Holds ρ facts) (k : known facts src = some c) (gives : src.Gives ρ r) : r = c := by
  cases src with
  | const b => simp only [known, Option.some.injEq] at k; exact gives.trans k
  | any => simp [known] at k
  | val v =>
    simp only [known, Option.map_eq_some_iff] at k
    obtain ⟨p, found, rfl⟩ := k
    have name : p.1 = v := by simpa using List.find?_some found
    exact gives.trans (name ▸ h p (List.mem_of_find?_eq_some found))

private theorem holds_bind {ρ ρ' : Val} {facts : Facts} {dest : Option Nat} {o : Out} {r : Bool}
    (h : Holds ρ facts) (same : ∀ v, dest ≠ some v → ρ' v = ρ v)
    (got : ∀ w, dest = some w → ρ' w = r) (allows : o.Allows r) :
    Holds ρ' (bind facts dest o.cls) := by
  cases dest with
  | none => intro p m; rw [same p.1 (by simp)]; exact h p m
  | some w =>
    intro p m
    rcases List.mem_append.mp m with new | old
    · rw [Option.mem_toList, Option.map_eq_some_iff] at new
      obtain ⟨c, cls, rfl⟩ := new
      exact (got w rfl).trans (allows c cls)
    · exact holds_forget h
        (fun v n => same v fun e => n (by cases e; exact List.mem_singleton_self _)) p old

private theorem holds_after {ρ₁ ρ₂ : Val} {facts : Facts} {e : Edge} (h : Holds ρ₁ facts)
    (cond : ∀ p, e.cond = some p → ρ₁ p.1 = p.2)
    (same : ∀ v, v ∉ e.moves.map Prod.fst → ρ₂ v = ρ₁ v)
    (moved : ∀ m ∈ e.moves, m.2.Gives ρ₁ (ρ₂ m.1)) : Holds ρ₂ (after e facts) := by
  have leaving : Holds ρ₁ (e.cond.toList ++ facts) := by
    intro p m
    rcases List.mem_append.mp m with new | old
    · exact cond p (Option.mem_toList.mp new)
    · exact h p old
  intro p m
  rcases List.mem_append.mp m with new | old
  · obtain ⟨move, mm, val⟩ := List.mem_filterMap.mp new
    rw [Option.map_eq_some_iff] at val
    obtain ⟨c, k, rfl⟩ := val
    exact holds_known leaving k (moved move mm)
  · exact holds_forget leaving same p old

/-- `c₀` is the counter on entry to the outermost function, of summary `top`. -/
private inductive Wf (g : Graph) (c₀ : Nat) (top : Summary) :
    Nat → Bool → List Frame → Prop where
  | done {c : Nat} {x : Bool} : (∃ o ∈ top.outs, (c : Int) = c₀ + o.delta ∧ o.Allows x) →
      c ≤ c₀ + top.peak → Wf g c₀ top c x []
  | frame {c : Nat} {x : Bool} {f b a ρ d k F B} (n : Nat) (h : Int) (facts : Facts) :
      g[f]? = some F → F.blocks[b]? = some B → F.sum.req ≤ n → (c : Int) = n + h →
      Holds ρ facts → walk g F.sum (done F B) a h facts = true →
      n + F.sum.peak ≤ c₀ + top.peak →
      (∀ (m : Nat) (r : Bool) (k' : List Frame),
        (∃ o ∈ F.sum.outs, (m : Int) = n + o.delta ∧ o.Allows r) → m ≤ n + F.sum.peak →
        Returned d r k k' → Wf g c₀ top m r k') →
      Wf g c₀ top c x (⟨f, b, a, ρ, d⟩ :: k)

private theorem walk_le {g s done'} {a : List Act} {h : Int} {facts : Facts}
    (w : walk g s done' a h facts = true) : h ≤ s.peak := by
  cases a with
  | nil => simp [walk] at w; exact w.1
  | cons a rest =>
    simp only [walk] at w
    split at w
    · simp at w
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at w
      omega

private theorem walk_cons {g s done'} {a : Act} {r : List Act} {h : Int} {facts : Facts}
    {c : Summary} {dest : Option Nat} (w : walk g s done' (a :: r) h facts = true)
    (sum : effect g a = some (c, dest)) :
    (c.req : Int) ≤ h + s.req ∧ h + c.peak ≤ s.peak ∧
      ∀ o ∈ c.outs, walk g s done' r (h + o.delta) (bind facts dest o.cls) = true := by
  simp only [walk, sum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at w
  exact ⟨w.1.1, w.1.2, w.2⟩

variable {g : Graph}

private theorem checked (ok : check g = true) {f : Nat} {F : Fn} (h : g[f]? = some F) :
    checkFn g F = true :=
  List.all_eq_true.mp ok F (List.mem_of_getElem? h)

private theorem enter (ok : check g = true) {f b : Nat} {F : Fn} {B : Block} {h : Int}
    {facts : Facts} (hf : g[f]? = some F) (hb : F.blocks[b]? = some B)
    (c : covers B h facts = true) {ρ : Val} (holds : Holds ρ facts) :
    ∃ fs, Holds ρ fs ∧ walk g F.sum (done F B) B.acts h fs = true := by
  simp only [covers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at c
  obtain ⟨s, mem, rfl, sub⟩ := c
  have all := (Bool.and_eq_true_iff.mp (checked ok hf)).2
  exact ⟨s.2, fun p m => holds p (sub p m),
    List.all_eq_true.mp (List.all_eq_true.mp all B (List.mem_of_getElem? hb)) s mem⟩

private theorem entry (ok : check g = true) {f : Nat} {F : Fn} {B : Block} (hf : g[f]? = some F)
    (hb : F.blocks[0]? = some B) (ρ : Val) :
    ∃ fs, Holds ρ fs ∧ walk g F.sum (done F B) B.acts 0 fs = true := by
  have first := (Bool.and_eq_true_iff.mp (checked ok hf)).1
  rw [hb] at first
  exact enter ok hf hb (facts := []) (by simpa using first) (by simp [Holds])

private def Good (g : Graph) (c₀ : Nat) (top : Summary) (s : State) : Prop :=
  s.failed = false ∧ Wf g c₀ top s.count s.result s.stack

private theorem preserve (ok : check g = true) {c₀ top s u} (good : Good g c₀ top s)
    (step : Step g s u) : Good g c₀ top u := by
  obtain ⟨_, wf⟩ := good
  cases step with
  | @acq c x f b m a ρ d k =>
    cases wf with
    | frame n h facts hf hb req eq holds w bound rest =>
      obtain ⟨_, _, next⟩ := walk_cons w (c := ⟨0, m, [⟨m, none⟩]⟩) (dest := none) rfl
      exact ⟨rfl, .frame n (h + m) facts hf hb req (by (try simp only at *); omega) holds
        (next ⟨m, none⟩ (by simp)) bound rest⟩
  | @rel c x f b m a ρ d k le =>
    cases wf with
    | frame n h facts hf hb req eq holds w bound rest =>
      obtain ⟨_, _, next⟩ :=
        walk_cons w (c := ⟨m, 0, [⟨-(m : Int), none⟩]⟩) (dest := none) rfl
      exact ⟨rfl, .frame n (h + -m) facts hf hb req (by (try simp only at *); omega) holds
        (next ⟨-(m : Int), none⟩ (by simp)) bound rest⟩
  | @relShort c x f b m a ρ d k short =>
    cases wf with
    | frame n h facts hf hb req eq holds w bound rest =>
      obtain ⟨enough, _, _⟩ :=
        walk_cons w (c := ⟨m, 0, [⟨-(m : Int), none⟩]⟩) (dest := none) rfl
      simp only at enough eq
      omega
  | need =>
    cases wf with
    | frame n h facts hf hb req eq holds w bound rest =>
      obtain ⟨_, _, next⟩ := walk_cons w (c := ⟨1, 0, [⟨0, none⟩]⟩) (dest := none) rfl
      exact ⟨rfl, .frame n (h + 0) facts hf hb req (by (try simp only at *); omega) holds
        (next ⟨0, none⟩ (by simp)) bound rest⟩
  | needZero =>
    cases wf with
    | frame n h facts hf hb req eq holds w bound rest =>
      obtain ⟨enough, _, _⟩ := walk_cons w (c := ⟨1, 0, [⟨0, none⟩]⟩) (dest := none) rfl
      simp only at enough eq
      omega
  | @call c x f b a ρ d k i dst G B ρ₀ hg hB =>
    cases wf with
    | @frame _ _ _ _ _ _ _ _ F B' n h facts hf hb req eq holds w bound rest =>
      obtain ⟨enough, fits, next⟩ :=
        walk_cons w (c := G.sum) (dest := dst) (by simp [effect, hg])
      obtain ⟨fs, holds₀, start⟩ := entry ok hg hB ρ₀
      refine ⟨rfl, .frame c 0 fs hg hB (by (try simp only at *); omega)
        (by (try simp only at *); omega) holds₀ start (by (try simp only at *); omega) ?_⟩
      rintro m r k' ⟨o, mo, hm, allows⟩ _ returned
      cases returned with
      | cons same got =>
        exact .frame n (h + o.delta) (bind facts dst o.cls) hf hb req
          (by (try simp only at *); omega) (holds_bind holds same got allows) (next o mo)
          bound rest
  | @jump c x f b ρ d k F B e N ρ₁ ρ₂ hf hB he hN keep cond same moved =>
    cases wf with
    | @frame _ _ _ _ _ _ _ _ F' B' n h facts hf' hb' req eq holds w bound rest =>
      rw [hf] at hf'; cases hf'
      rw [hB] at hb'; cases hb'
      simp only [walk, done, Bool.and_eq_true, List.all_eq_true] at w
      have edge := w.2.2 e he
      have still := holds_forget holds keep
      rw [Bool.or_eq_true, hN] at edge
      rcases edge with no | covered
      · cases hc : e.cond with
        | none => rw [hc] at no; simp [refuted] at no
        | some p =>
          rw [hc] at no
          simp only [refuted, List.contains_iff_mem] at no
          have a := still _ no
          rw [cond p hc] at a
          simp at a
      · obtain ⟨fs, holds', go⟩ := enter ok hf hN (by simpa using covered)
          (holds_after still cond same moved)
        exact ⟨rfl, .frame n h fs hf hN req eq holds' go bound rest⟩
  | @ret c x f b ρ d k k' F B src r hf hB hr gives returned =>
    cases wf with
    | @frame _ _ _ _ _ _ _ _ F' B' n h facts hf' hb' req eq holds w bound rest =>
      rw [hf] at hf'; cases hf'
      rw [hB] at hb'; cases hb'
      simp only [walk, done, hr, Option.all_some, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, beq_iff_eq] at w
      obtain ⟨o, mo, delta, cls⟩ := w.2.1
      have allows : o.Allows r := by
        intro c' hc
        rw [hc] at cls
        exact holds_known holds (by simpa using cls) gives
      have low := w.1
      have count : (c : Int) = n + h := eq
      exact ⟨rfl, rest c r k' ⟨o, mo, by omega, allows⟩ (by omega)
        returned⟩

/-- Safety of every execution from the entry of a checked function. -/
structure Safe (s : Summary) (c₀ : Nat) (u : State) : Prop where
  noUnderflow : u.failed = false
  bounded : u.count ≤ c₀ + s.peak
  returned : u.stack = [] →
    ∃ o ∈ s.outs, (u.count : Int) = c₀ + o.delta ∧ o.Allows u.result

private theorem Good.safe {c₀ top u} (good : Good g c₀ top u) : Safe top c₀ u := by
  obtain ⟨live, wf⟩ := good
  generalize hc : u.count = c at wf
  generalize hx : u.result = x at wf
  generalize hk : u.stack = k at wf
  cases wf with
  | done ret le => exact ⟨live, by omega, fun _ => by rw [hc, hx]; exact ret⟩
  | frame n h facts hf hb req eq holds w bound rest =>
    have := walk_le w
    exact ⟨live, by omega, fun e => by rw [hk] at e; simp at e⟩

def initial (f : Nat) (B : Block) (c₀ : Nat) (ρ : Val) : State :=
  ⟨c₀, false, false, [⟨f, 0, B.acts, ρ, none⟩]⟩

theorem sound (ok : check g = true) {f : Nat} {F : Fn} {B : Block} (hf : g[f]? = some F)
    (hb : F.blocks[0]? = some B) {c₀ : Nat} (req : F.sum.req ≤ c₀) {ρ : Val} {u : State}
    (run : Steps g (initial f B c₀ ρ) u) : Safe F.sum c₀ u := by
  refine Good.safe (?_ : Good g c₀ F.sum u)
  induction run with
  | refl =>
    obtain ⟨fs, holds, start⟩ := entry ok hf hb ρ
    refine ⟨rfl, .frame c₀ 0 fs hf hb req (by simp [initial]) holds start (Nat.le_refl _) ?_⟩
    intro m r k' ret le returned
    cases returned
    exact .done ret le
  | tail _ step ih => exact preserve ok ih step

def contract {P : Platform} (read : MachineState P → State) (s : Summary) (f : Nat) (B : Block)
    (c₀ : Nat) (ρ : Val) : Contract P where
  pre m := read m = initial f B c₀ ρ
  post m := Safe s c₀ (read m)
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def residual {P : Platform} (g : Graph) (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (f : Nat) (B : Block) (c₀ : Nat) (ρ : Val) :
    List Assumption :=
  [⟨"entry, call stack, counter and value binding", .binaryBinding,
      read init = initial f B c₀ ρ⟩,
   ⟨"control flow, value classes, definitions, callee identity and excluded effects",
      .binaryBinding,
      ∀ m l m', Reachable M init m → M.step m l m' → Steps g (read m) (read m')⟩]

def Verified (g : Graph) (f : Nat) : Prop :=
  ∀ F B, g[f]? = some F → F.blocks[0]? = some B → ∀ c₀, F.sum.req ≤ c₀ →
    ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
      (read : MachineState P → State) (ρ : Val),
      AllAssumptionsHold (residual g M init read f B c₀ ρ) →
        ContractSatisfied M init (contract read F.sum f B c₀ ρ)

theorem verified (ok : check g = true) (f : Nat) : Verified g f := by
  intro F B hf hb c₀ req P M init read ρ ledger
  have start := ledger.1
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro m reach
  have both : Reachable M init m ∧ Steps g (initial f B c₀ ρ) (read m) := by
    refine Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun m => Reachable M init m ∧ Steps g (initial f B c₀ ρ) (read m))
      ⟨.refl _, by rw [start]; exact .refl _⟩ ?_ m reach
    intro a l b h step
    exact ⟨h.1.step step, h.2.trans (ledger.2.1 a l b h.1 step)⟩
  exact sound ok hf hb req both.2

end Solver.Resource.Returns
