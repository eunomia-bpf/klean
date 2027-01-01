/-!
# Interprocedural counter summaries

Each function proposes an entry requirement, a peak and a set of net changes.
Each block lists the net heights, relative to function entry, at which control
can arrive. The checker replays every block at every listed height and consumes
callee summaries at calls. Soundness is an invariant over an explicit call
stack, so recursive summaries need no ranking and are not assumed.
-/

namespace Solver.Resource

structure Summary where
  req : Nat
  peak : Nat
  /-- Alternative net changes. Empty means that no path returns. -/
  deltas : List Int
  deriving Repr, DecidableEq

inductive Act where
  | acq (amount : Nat)
  | rel (amount : Nat)
  /-- The counter must be positive here. -/
  | need
  | call (callee : Nat)
  deriving Repr, DecidableEq

structure Block where
  acts : List Act
  succ : List Nat
  ret : Bool
  heights : List Int
  deriving Repr, DecidableEq

structure Fn where
  sum : Summary
  blocks : List Block
  deriving Repr, DecidableEq

/-- Lookup is by a balanced tree; a wrong pivot can only cause a failed lookup. -/
inductive Tree where
  | leaf (key : Nat) (fn : Fn)
  | fork (pivot : Nat) (left right : Tree)
  deriving DecidableEq

def Tree.toList : Tree → List Fn
  | .leaf _ f => [f]
  | .fork _ a b => a.toList ++ b.toList

def Tree.lookup (i : Nat) : Tree → Option Fn
  | .leaf k f => if i == k then some f else none
  | .fork k a b => if i < k then a.lookup i else b.lookup i

theorem Tree.member {t : Tree} {i : Nat} {f : Fn} (h : t.lookup i = some f) : f ∈ t.toList := by
  induction t with
  | leaf k g => simp [lookup] at h; simp [toList, h.2]
  | fork k a b left right =>
    simp only [lookup] at h
    simp only [toList, List.mem_append]
    split at h
    · exact .inl (left h)
    · exact .inr (right h)

def summaryOf (t : Tree) : Act → Option Summary
  | .acq n => some ⟨0, n, [(n : Int)]⟩
  | .rel n => some ⟨n, 0, [-(n : Int)]⟩
  | .need => some ⟨1, 0, [0]⟩
  | .call g => (t.lookup g).map Fn.sum

def walk (t : Tree) (s : Summary) (done : Int → Bool) : List Act → Int → Bool
  | [], h => decide (h ≤ s.peak) && done h
  | a :: rest, h =>
    match summaryOf t a with
    | none => false
    | some c =>
      decide ((c.req : Int) ≤ h + s.req) && decide (h + c.peak ≤ s.peak) &&
        c.deltas.all fun d => walk t s done rest (h + d)

def done (f : Fn) (b : Block) (h : Int) : Bool :=
  (!b.ret || f.sum.deltas.contains h) &&
    b.succ.all fun j => (f.blocks[j]?).any fun n => n.heights.contains h

def checkFn (t : Tree) (f : Fn) : Bool :=
  (f.blocks[0]?).any (fun b => b.heights.contains 0) &&
    f.blocks.all fun b => b.heights.all (walk t f.sum (done f b) b.acts)

def checkPart (t part : Tree) : Bool := part.toList.all (checkFn t)

theorem combine {t a b : Tree} (k : Nat) (left : checkPart t a = true)
    (right : checkPart t b = true) : checkPart t (.fork k a b) = true := by
  simp only [checkPart, Tree.toList, List.all_append, Bool.and_eq_true]
  exact ⟨left, right⟩

def check (t : Tree) : Bool := checkPart t t

structure Frame where
  fn : Nat
  block : Nat
  rest : List Act

structure State where
  count : Nat
  /-- Set by a release or requirement at zero. It is never a blocked step. -/
  failed : Bool
  stack : List Frame

inductive Step (t : Tree) : State → State → Prop where
  | acq {c f b n r k} :
      Step t ⟨c, false, ⟨f, b, .acq n :: r⟩ :: k⟩ ⟨c + n, false, ⟨f, b, r⟩ :: k⟩
  | rel {c f b n r k} : n ≤ c →
      Step t ⟨c, false, ⟨f, b, .rel n :: r⟩ :: k⟩ ⟨c - n, false, ⟨f, b, r⟩ :: k⟩
  | relShort {c f b n r k} : c < n →
      Step t ⟨c, false, ⟨f, b, .rel n :: r⟩ :: k⟩ ⟨c, true, ⟨f, b, r⟩ :: k⟩
  | need {c f b r k} :
      Step t ⟨c + 1, false, ⟨f, b, .need :: r⟩ :: k⟩ ⟨c + 1, false, ⟨f, b, r⟩ :: k⟩
  | needZero {f b r k} :
      Step t ⟨0, false, ⟨f, b, .need :: r⟩ :: k⟩ ⟨0, true, ⟨f, b, r⟩ :: k⟩
  | call {c f b r k g G B} : t.lookup g = some G → G.blocks[0]? = some B →
      Step t ⟨c, false, ⟨f, b, .call g :: r⟩ :: k⟩
        ⟨c, false, ⟨g, 0, B.acts⟩ :: ⟨f, b, r⟩ :: k⟩
  | jump {c f b k j F B N} : t.lookup f = some F → F.blocks[b]? = some B → j ∈ B.succ →
      F.blocks[j]? = some N →
      Step t ⟨c, false, ⟨f, b, []⟩ :: k⟩ ⟨c, false, ⟨f, j, N.acts⟩ :: k⟩
  | ret {c f b k F B} : t.lookup f = some F → F.blocks[b]? = some B → B.ret = true →
      Step t ⟨c, false, ⟨f, b, []⟩ :: k⟩ ⟨c, false, k⟩

inductive Steps (t : Tree) : State → State → Prop where
  | refl (s) : Steps t s s
  | tail {s u v} : Steps t s u → Step t u v → Steps t s v

theorem Steps.trans {t : Tree} {s u v : State} (a : Steps t s u) (b : Steps t u v) :
    Steps t s v := by
  induction b with
  | refl => exact a
  | tail _ step ih => exact .tail ih step

/-- `c₀` is the counter on entry to the outermost function `top`. -/
private inductive Wf (t : Tree) (c₀ : Nat) (top : Summary) : Nat → List Frame → Prop where
  | done {c : Nat} : (∃ d ∈ top.deltas, (c : Int) = c₀ + d) → c ≤ c₀ + top.peak → Wf t c₀ top c []
  | frame {c : Nat} {f b r k F B} (n : Nat) (h : Int) :
      t.lookup f = some F → F.blocks[b]? = some B → F.sum.req ≤ n → (c : Int) = n + h →
      walk t F.sum (done F B) r h = true → n + F.sum.peak ≤ c₀ + top.peak →
      (∀ m : Nat, (∃ d ∈ F.sum.deltas, (m : Int) = n + d) → m ≤ n + F.sum.peak →
        Wf t c₀ top m k) →
      Wf t c₀ top c (⟨f, b, r⟩ :: k)

private theorem walk_le {t s done'} {r : List Act} {h : Int}
    (w : walk t s done' r h = true) :
    h ≤ s.peak := by
  cases r with
  | nil => simp [walk] at w; exact w.1
  | cons a rest =>
    simp only [walk] at w
    split at w
    · simp at w
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at w
      omega

private theorem walk_cons {t s done'} {a : Act} {r : List Act} {h : Int} {c : Summary}
    (w : walk t s done' (a :: r) h = true) (sum : summaryOf t a = some c) :
    (c.req : Int) ≤ h + s.req ∧ h + c.peak ≤ s.peak ∧
      ∀ d ∈ c.deltas, walk t s done' r (h + d) = true := by
  simp only [walk, sum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at w
  exact ⟨w.1.1, w.1.2, w.2⟩

variable {t : Tree}

private theorem checked (ok : check t = true) {f : Nat} {F : Fn} (h : t.lookup f = some F) :
    checkFn t F = true :=
  List.all_eq_true.mp ok F (Tree.member h)

private theorem enter (ok : check t = true) {f b : Nat} {F : Fn} {B : Block} {h : Int} (hf : t.lookup f = some F)
    (hb : F.blocks[b]? = some B) (mem : B.heights.contains h = true) :
    walk t F.sum (done F B) B.acts h = true := by
  have all := (Bool.and_eq_true_iff.mp (checked ok hf)).2
  exact List.all_eq_true.mp (List.all_eq_true.mp all B (List.mem_of_getElem? hb)) h
    (List.contains_iff_mem.mp mem)

private theorem entry (ok : check t = true) {f : Nat} {F : Fn} {B : Block} (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) : walk t F.sum (done F B) B.acts 0 = true := by
  have first := (Bool.and_eq_true_iff.mp (checked ok hf)).1
  rw [hb] at first
  exact enter ok hf hb (by simpa using first)

private def Good (t : Tree) (c₀ : Nat) (top : Summary) (s : State) : Prop :=
  s.failed = false ∧ Wf t c₀ top s.count s.stack

private theorem preserve (ok : check t = true) {c₀ top s u} (good : Good t c₀ top s)
    (step : Step t s u) : Good t c₀ top u := by
  obtain ⟨_, wf⟩ := good
  cases step with
  | @acq c f b m r k =>
    cases wf with
    | frame n h hf hb req eq w bound rest =>
      obtain ⟨_, _, next⟩ := walk_cons w (c := ⟨0, m, [(m : Int)]⟩) rfl
      exact ⟨rfl, .frame n (h + m) hf hb req (by (try simp only at *); omega)
        (next m (by simp)) bound rest⟩
  | @rel c f b m r k le =>
    cases wf with
    | frame n h hf hb req eq w bound rest =>
      obtain ⟨_, _, next⟩ := walk_cons w (c := ⟨m, 0, [-(m : Int)]⟩) rfl
      exact ⟨rfl, .frame n (h + -m) hf hb req (by (try simp only at *); omega)
        (next (-m) (by simp)) bound rest⟩
  | @relShort c f b m r k short =>
    cases wf with
    | frame n h hf hb req eq w bound rest =>
      obtain ⟨enough, _, _⟩ := walk_cons w (c := ⟨m, 0, [-(m : Int)]⟩) rfl
      simp only at enough eq
      omega
  | need =>
    cases wf with
    | frame n h hf hb req eq w bound rest =>
      obtain ⟨_, _, next⟩ := walk_cons w (c := ⟨1, 0, [0]⟩) rfl
      exact ⟨rfl, .frame n (h + 0) hf hb req (by (try simp only at *); omega) (next 0 (by simp)) bound rest⟩
  | needZero =>
    cases wf with
    | frame n h hf hb req eq w bound rest =>
      obtain ⟨enough, _, _⟩ := walk_cons w (c := ⟨1, 0, [0]⟩) rfl
      simp only at enough eq
      omega
  | @call c f b r k g G B hg hB =>
    cases wf with
    | @frame _ _ _ _ _ F B' n h hf hb req eq w bound rest =>
      obtain ⟨enough, fits, next⟩ := walk_cons w (c := G.sum) (by simp [summaryOf, hg])
      refine ⟨rfl, .frame c 0 hg hB (by (try simp only at *); omega) (by (try simp only at *); omega) (entry ok hg hB) (by (try simp only at *); omega) ?_⟩
      rintro m ⟨d, hd, hm⟩ _
      exact .frame n (h + d) hf hb req (by (try simp only at *); omega) (next d hd) bound rest
  | @jump c f b k j F B N hf hB hj hN =>
    cases wf with
    | @frame _ _ _ _ _ F' B' n h hf' hb' req eq w bound rest =>
      rw [hf] at hf'; cases hf'
      rw [hB] at hb'; cases hb'
      simp only [walk, done, Bool.and_eq_true, List.all_eq_true] at w
      have target := w.2.2 j hj
      rw [hN] at target
      exact ⟨rfl, .frame n h hf hN req eq (enter ok hf hN (by simpa using target)) bound rest⟩
  | @ret c f b k F B hf hB hr =>
    cases wf with
    | @frame _ _ _ _ _ F' B' n h hf' hb' req eq w bound rest =>
      rw [hf] at hf'; cases hf'
      rw [hB] at hb'; cases hb'
      simp only [walk, done, hr, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq] at w
      exact ⟨rfl, rest c ⟨h, List.contains_iff_mem.mp w.2.1, eq⟩ (by (try simp only at *); omega)⟩

/-- Safety of every execution from the entry of a checked function. -/
structure Safe (s : Summary) (c₀ : Nat) (u : State) : Prop where
  noUnderflow : u.failed = false
  bounded : u.count ≤ c₀ + s.peak
  returned : u.stack = [] → ∃ d ∈ s.deltas, (u.count : Int) = c₀ + d

private theorem Good.safe {c₀ top u} (good : Good t c₀ top u) :
    Safe top c₀ u := by
  obtain ⟨live, wf⟩ := good
  generalize hc : u.count = c at wf
  generalize hk : u.stack = k at wf
  cases wf with
  | done ret le => exact ⟨live, by omega, fun _ => by rw [hc]; exact ret⟩
  | frame n h hf hb req eq w bound rest =>
    have := walk_le w
    exact ⟨live, by omega, fun e => by rw [hk] at e; simp at e⟩

def initial (f : Nat) (B : Block) (c₀ : Nat) : State := ⟨c₀, false, [⟨f, 0, B.acts⟩]⟩

theorem sound (ok : check t = true) {f : Nat} {F : Fn} {B : Block} (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) {c₀ : Nat} (req : F.sum.req ≤ c₀) {u : State}
    (run : Steps t (initial f B c₀) u) : Safe F.sum c₀ u := by
  refine Good.safe (?_ : Good t c₀ F.sum u)
  induction run with
  | refl =>
    refine ⟨rfl, .frame c₀ 0 hf hb req (by simp [initial]) (entry ok hf hb)
      (Nat.le_refl _) ?_⟩
    intro m ret le
    exact .done ret le
  | tail _ step ih => exact preserve ok ih step

/-- `sound` from a zero counter, for a summary that requires nothing. -/
theorem sound_zero (ok : check t = true) {f : Nat} {F : Fn} {B : Block} (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) (hreq : F.sum.req = 0) {u : State}
    (run : Steps t (initial f B 0) u) : Safe F.sum 0 u :=
  sound ok hf hb (by rw [hreq]; exact Nat.zero_le _) run

end Solver.Resource
