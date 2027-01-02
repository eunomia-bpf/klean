/-!
# Interprocedural counter summaries

Each function proposes an entry requirement, a peak, a set of net changes and a
set of constants the counter may be fixed to.
Each block lists the heights at which control can arrive, each either relative
to function entry or a constant. The checker replays every block at every listed height and consumes
callee summaries at calls. Soundness is an invariant over an explicit call
stack, so recursive summaries need no ranking and are not assumed.

A frame can save the counter and later restore it. The saved value is private
to its invocation, and a restore without an earlier save is a failure.

A frame can also set the counter to a constant. Later changes are then relative
to that constant, which the caller sees as an absolute outcome.
-/

namespace Solver.Resource

/-- Replace the low bits only on equality with the comparison operand.
The sum is reduced at word width before it is masked to counter width. -/
def maskedExchange (bits flags current expected : Nat) (delta : Int) : Nat :=
  if current = expected then
    let next := ((expected : Int) + delta) % ↑(2 ^ (bits + flags) : Nat)
    (expected &&& ((2 ^ flags - 1) * 2 ^ bits)) ||| (next.toNat &&& (2 ^ bits - 1))
  else current

/-- A failed retry is silent. On success the projected counter receives
exactly the signed delta, provided the low field does not wrap. -/
theorem maskedExchange_effect {bits flags current expected : Nat} {delta : Int}
    (width : current < 2 ^ (bits + flags))
    (room : current = expected →
      0 ≤ (current % 2 ^ bits : Nat) + delta ∧ (current % 2 ^ bits : Nat) + delta < ↑(2 ^ bits : Nat)) :
    let result := maskedExchange bits flags current expected delta
    result / 2 ^ bits = current / 2 ^ bits ∧
      (result % 2 ^ bits : Nat) = (current % 2 ^ bits : Nat) + if current = expected then delta else 0 := by
  by_cases eq : current = expected
  · subst expected
    have mask : 0 < 2 ^ bits := Nat.pow_pos (by decide)
    have hi : current / 2 ^ bits < 2 ^ flags := by
      rw [Nat.div_lt_iff_lt_mul mask, Nat.mul_comm, ← Nat.pow_add]
      exact width
    have lo : ((current : Int) + delta) % ↑(2 ^ (bits + flags) : Nat) % ↑(2 ^ bits : Nat) =
        (current % 2 ^ bits : Nat) + delta := by
      rw [Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (Nat.le_add_right _ _))),
        ← Int.emod_add_emod, ← Int.natCast_emod,
        Int.emod_eq_of_lt (room rfl).1 (room rfl).2]
    have pos : 0 < (↑(2 ^ (bits + flags) : Nat) : Int) := by
      have h : 0 < (2 : Nat) ^ (bits + flags) := Nat.pow_pos (by decide)
      omega
    have small := Nat.mod_lt (((current : Int) + delta) % ↑(2 ^ (bits + flags) : Nat)).toNat mask
    simp only [maskedExchange, ite_true, Nat.and_two_pow_sub_one_eq_mod]
    constructor
    · rw [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.mul_div_cancel _ mask,
        Nat.and_two_pow_sub_one_of_lt_two_pow hi, Nat.div_eq_of_lt small, Nat.or_zero]
    · rw [Nat.or_mod_two_pow, Nat.and_mod_two_pow, Nat.mul_mod_left, Nat.and_zero,
        Nat.zero_or, Nat.mod_eq_of_lt small, Int.natCast_emod,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt pos))]
      exact lo
  · simp [maskedExchange, eq]

structure Summary where
  req : Nat
  peak : Nat
  /-- Alternative net changes. -/
  deltas : List Int
  /-- Alternative final values which do not depend on the entry value. No path
  returns if this and `deltas` are both empty. -/
  consts : List Nat
  deriving Repr, DecidableEq

inductive Act where
  | acq (amount : Nat)
  | rel (amount : Nat)
  /-- The counter must be positive here. -/
  | need
  | call (callee : Nat)
  /-- Remember the present counter value in this frame. -/
  | save
  /-- Set the counter to the value this frame saved. -/
  | restore
  /-- Set the counter to a constant. -/
  | set (value : Nat)
  deriving Repr, DecidableEq

/-- A counter value as seen by one invocation. -/
inductive Height where
  /-- A net change since entry. -/
  | rel (offset : Int)
  /-- A value fixed since entry. -/
  | abs (value : Nat)
  deriving Repr, DecidableEq

/-- The height after a net change. Executions keep the constant nonnegative. -/
def Height.shift : Height → Int → Height
  | .rel h, d => .rel (h + d)
  | .abs v, d => .abs (v + d).toNat

/-- A constant height is bounded by what every permitted entry value allows. -/
def Height.fits (s : Summary) : Height → Bool
  | .rel h => decide (h ≤ s.peak)
  | .abs v => decide (v ≤ s.req + s.peak)

/-- A callee with summary `c` may run at this height. -/
def Height.admits (s c : Summary) : Height → Bool
  | .rel h => decide ((c.req : Int) ≤ h + s.req) && decide (h + c.peak ≤ s.peak)
  | .abs v => decide (c.req ≤ v) && decide (v + c.peak ≤ s.req + s.peak)

structure Block where
  acts : List Act
  succ : List Nat
  ret : Bool
  /-- Heights of arrivals before this invocation saved a value. -/
  heights : List Int
  /-- Arrivals after a save, as present height and saved height. -/
  marked : List (Int × Int)
  /-- Arrivals where the present or the saved height is a constant. -/
  fixed : List (Height × Option Height) := []

def Block.has (b : Block) : Height → Option Height → Bool
  | .rel h, none => b.heights.contains h
  | .rel h, some (.rel v) => b.marked.contains (h, v)
  | h, m => b.fixed.contains (h, m)

structure Fn where
  sum : Summary
  blocks : List Block

/-- Lookup is by a balanced tree; a wrong pivot can only cause a failed lookup. -/
inductive Tree where
  | leaf (key : Nat) (fn : Fn)
  | fork (pivot : Nat) (left right : Tree)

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
  | .acq n => some ⟨0, n, [(n : Int)], []⟩
  | .rel n => some ⟨n, 0, [-(n : Int)], []⟩
  | .need => some ⟨1, 0, [0], []⟩
  | .call g => (t.lookup g).map Fn.sum
  | .save => none
  | .restore => none
  | .set _ => none

/-- `m` is the saved height, if this invocation has saved one. -/
def walk (t : Tree) (s : Summary) (done : Height → Option Height → Bool) :
    List Act → Height → Option Height → Bool
  | [], h, m => h.fits s && done h m
  | .save :: rest, h, _ => walk t s done rest h (some h)
  | .restore :: rest, h, m =>
    match m with
    | none => false
    | some v => h.fits s && walk t s done rest v (some v)
  | .set n :: rest, h, m => h.fits s && walk t s done rest (.abs n) m
  | a :: rest, h, m =>
    match summaryOf t a with
    | none => false
    | some c =>
      h.admits s c && (c.deltas.all fun d => walk t s done rest (h.shift d) m) &&
        c.consts.all fun n => walk t s done rest (.abs n) m

/-- The summary lists this height among its outcomes. -/
def Summary.returns (s : Summary) : Height → Bool
  | .rel h => s.deltas.contains h
  | .abs v => s.consts.contains v

def done (f : Fn) (b : Block) (h : Height) (m : Option Height) : Bool :=
  (!b.ret || f.sum.returns h) &&
    b.succ.all fun j => (f.blocks[j]?).any fun n => n.has h m

def checkBlock (t : Tree) (f : Fn) (b : Block) : Bool :=
  (b.heights.all fun h => walk t f.sum (done f b) b.acts (.rel h) none) &&
    (b.marked.all fun p => walk t f.sum (done f b) b.acts (.rel p.1) (some (.rel p.2))) &&
    b.fixed.all fun p => walk t f.sum (done f b) b.acts p.1 p.2

def checkFn (t : Tree) (f : Fn) : Bool :=
  (f.blocks[0]?).any (fun b => b.heights.contains 0) && f.blocks.all (checkBlock t f)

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
  /-- The counter value saved by this invocation. -/
  mark : Option Nat

structure State where
  count : Nat
  /-- Set by a release or requirement at zero. It is never a blocked step. -/
  failed : Bool
  stack : List Frame

inductive Step (t : Tree) : State → State → Prop where
  | acq {c f b n r v k} :
      Step t ⟨c, false, ⟨f, b, .acq n :: r, v⟩ :: k⟩ ⟨c + n, false, ⟨f, b, r, v⟩ :: k⟩
  | rel {c f b n r v k} : n ≤ c →
      Step t ⟨c, false, ⟨f, b, .rel n :: r, v⟩ :: k⟩ ⟨c - n, false, ⟨f, b, r, v⟩ :: k⟩
  | relShort {c f b n r v k} : c < n →
      Step t ⟨c, false, ⟨f, b, .rel n :: r, v⟩ :: k⟩ ⟨c, true, ⟨f, b, r, v⟩ :: k⟩
  | need {c f b r v k} :
      Step t ⟨c + 1, false, ⟨f, b, .need :: r, v⟩ :: k⟩ ⟨c + 1, false, ⟨f, b, r, v⟩ :: k⟩
  | needZero {f b r v k} :
      Step t ⟨0, false, ⟨f, b, .need :: r, v⟩ :: k⟩ ⟨0, true, ⟨f, b, r, v⟩ :: k⟩
  | save {c f b r v k} :
      Step t ⟨c, false, ⟨f, b, .save :: r, v⟩ :: k⟩ ⟨c, false, ⟨f, b, r, some c⟩ :: k⟩
  | restore {c f b r v k} :
      Step t ⟨c, false, ⟨f, b, .restore :: r, some v⟩ :: k⟩ ⟨v, false, ⟨f, b, r, some v⟩ :: k⟩
  | restoreUnset {c f b r k} :
      Step t ⟨c, false, ⟨f, b, .restore :: r, none⟩ :: k⟩ ⟨c, true, ⟨f, b, r, none⟩ :: k⟩
  | set {c f b n r v k} :
      Step t ⟨c, false, ⟨f, b, .set n :: r, v⟩ :: k⟩ ⟨n, false, ⟨f, b, r, v⟩ :: k⟩
  | call {c f b r v k g G B} : t.lookup g = some G → G.blocks[0]? = some B →
      Step t ⟨c, false, ⟨f, b, .call g :: r, v⟩ :: k⟩
        ⟨c, false, ⟨g, 0, B.acts, none⟩ :: ⟨f, b, r, v⟩ :: k⟩
  | jump {c f b v k j F B N} : t.lookup f = some F → F.blocks[b]? = some B → j ∈ B.succ →
      F.blocks[j]? = some N →
      Step t ⟨c, false, ⟨f, b, [], v⟩ :: k⟩ ⟨c, false, ⟨f, j, N.acts, v⟩ :: k⟩
  | ret {c f b v k F B} : t.lookup f = some F → F.blocks[b]? = some B → B.ret = true →
      Step t ⟨c, false, ⟨f, b, [], v⟩ :: k⟩ ⟨c, false, k⟩

inductive Steps (t : Tree) : State → State → Prop where
  | refl (s) : Steps t s s
  | tail {s u v} : Steps t s u → Step t u v → Steps t s v

theorem Steps.trans {t : Tree} {s u v : State} (a : Steps t s u) (b : Steps t u v) :
    Steps t s v := by
  induction b with
  | refl => exact a
  | tail _ step ih => exact .tail ih step

/-- The counter value `c` is at height `h` in a frame entered at value `n`. -/
private def Holds (n : Nat) : Height → Nat → Prop
  | .rel h, c => (c : Int) = n + h
  | .abs v, c => c = v

/-- The value `c` is an outcome of a call entered at value `n`. -/
def Summary.Outcome (s : Summary) (n c : Nat) : Prop :=
  (∃ d ∈ s.deltas, (c : Int) = n + d) ∨ c ∈ s.consts

/-- A saved height describes the frame's saved counter. -/
private def Saved (n : Nat) (m : Option Height) (v : Option Nat) : Prop :=
  ∀ x, m = some x → ∃ a : Nat, v = some a ∧ Holds n x a

/-- `c₀` is the counter on entry to the outermost function `top`. -/
private inductive Wf (t : Tree) (c₀ : Nat) (top : Summary) : Nat → List Frame → Prop where
  | done {c : Nat} : top.Outcome c₀ c → c ≤ c₀ + top.peak → Wf t c₀ top c []
  | frame {c : Nat} {f b r v k F B} (n : Nat) (h : Height) (m : Option Height) :
      t.lookup f = some F → F.blocks[b]? = some B → F.sum.req ≤ n → Holds n h c →
      Saved n m v → walk t F.sum (done F B) r h m = true → n + F.sum.peak ≤ c₀ + top.peak →
      (∀ c' : Nat, F.sum.Outcome n c' → c' ≤ n + F.sum.peak → Wf t c₀ top c' k) →
      Wf t c₀ top c (⟨f, b, r, v⟩ :: k)

private theorem walk_fits {t s done'} {r : List Act} {h : Height} {m : Option Height}
    (w : walk t s done' r h m = true) : h.fits s = true := by
  induction r generalizing h m with
  | nil => simp [walk] at w; exact w.1
  | cons a rest ih =>
    cases a with
    | save => exact ih (by simpa only [walk] using w)
    | restore =>
      cases m with
      | none => simp [walk] at w
      | some v =>
        simp only [walk, Bool.and_eq_true] at w
        exact w.1
    | set =>
      simp only [walk, Bool.and_eq_true] at w
      exact w.1
    | acq | rel | need =>
      simp only [walk, summaryOf, Bool.and_eq_true] at w
      cases h <;> simp [Height.admits, Height.fits] at w ⊢ <;> omega
    | call g =>
      simp only [walk] at w
      split at w
      · simp at w
      · simp only [Bool.and_eq_true] at w
        cases h <;> simp [Height.admits, Height.fits] at w ⊢ <;> omega

private theorem fits_bound {s : Summary} {h : Height} {n c : Nat} (fits : h.fits s = true)
    (at_ : Holds n h c) (req : s.req ≤ n) : c ≤ n + s.peak := by
  cases h <;> simp [Height.fits, Holds] at fits at_ <;> omega

private theorem walk_cons {t s done'} {a : Act} {r : List Act} {h : Height} {m : Option Height}
    {g : Summary} (w : walk t s done' (a :: r) h m = true) (sum : summaryOf t a = some g)
    {n c : Nat} (at_ : Holds n h c) (req : s.req ≤ n) :
    g.req ≤ c ∧ c + g.peak ≤ n + s.peak ∧
      (∀ d ∈ g.deltas, ∀ c' : Nat, (c' : Int) = c + d → ∃ h', Holds n h' c' ∧
        walk t s done' r h' m = true) ∧
      ∀ c' ∈ g.consts, walk t s done' r (.abs c') m = true := by
  have parts : h.admits s g = true ∧ (∀ d ∈ g.deltas, walk t s done' r (h.shift d) m = true) ∧
      ∀ v ∈ g.consts, walk t s done' r (.abs v) m = true := by
    cases a with
    | save => simp [summaryOf] at sum
    | restore => simp [summaryOf] at sum
    | set => simp [summaryOf] at sum
    | acq | rel | need | call =>
      simp only [walk, sum, Bool.and_eq_true, List.all_eq_true] at w
      exact ⟨w.1.1, w.1.2, w.2⟩
  obtain ⟨fits, moved, consts⟩ := parts
  have room : g.req ≤ c ∧ c + g.peak ≤ n + s.peak := by
    cases h <;> simp [Height.admits, Holds] at fits at_ <;> omega
  refine ⟨room.1, room.2, fun d hd c' eq => ⟨h.shift d, ?_, moved d hd⟩, consts⟩
  cases h <;> simp [Height.shift, Holds] at at_ ⊢ <;> omega

variable {t : Tree}

private theorem checked (ok : check t = true) {f : Nat} {F : Fn} (h : t.lookup f = some F) :
    checkFn t F = true :=
  List.all_eq_true.mp ok F (Tree.member h)

private theorem enter (ok : check t = true) {f b : Nat} {F : Fn} {B : Block} {h : Height}
    {m : Option Height} (hf : t.lookup f = some F) (hb : F.blocks[b]? = some B)
    (mem : B.has h m = true) : walk t F.sum (done F B) B.acts h m = true := by
  have all := (Bool.and_eq_true_iff.mp (checked ok hf)).2
  have one := List.all_eq_true.mp all B (List.mem_of_getElem? hb)
  simp only [checkBlock, Bool.and_eq_true, List.all_eq_true] at one
  obtain ⟨⟨plain, marked⟩, fixed⟩ := one
  unfold Block.has at mem
  split at mem
  · exact plain _ (List.contains_iff_mem.mp mem)
  · exact marked (_, _) (List.contains_iff_mem.mp mem)
  · exact fixed (h, m) (List.contains_iff_mem.mp mem)

private theorem entry (ok : check t = true) {f : Nat} {F : Fn} {B : Block} (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) : walk t F.sum (done F B) B.acts (.rel 0) none = true := by
  have first := (Bool.and_eq_true_iff.mp (checked ok hf)).1
  rw [hb] at first
  exact enter ok hf hb (by simpa [Block.has] using first)

private def Good (t : Tree) (c₀ : Nat) (top : Summary) (s : State) : Prop :=
  s.failed = false ∧ Wf t c₀ top s.count s.stack

private theorem preserve (ok : check t = true) {c₀ top s u} (good : Good t c₀ top s)
    (step : Step t s u) : Good t c₀ top u := by
  obtain ⟨_, wf⟩ := good
  cases step with
  | @acq c f b a r v k =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      obtain ⟨_, _, next, _⟩ := walk_cons w (g := ⟨0, a, [(a : Int)], []⟩) rfl eq req
      obtain ⟨h', eq', w'⟩ := next a (by simp) (c + a) (by (try simp only at *); omega)
      exact ⟨rfl, .frame n h' m hf hb req eq' saved w' bound rest⟩
  | @rel c f b a r v k le =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      obtain ⟨_, _, next, _⟩ := walk_cons w (g := ⟨a, 0, [-(a : Int)], []⟩) rfl eq req
      obtain ⟨h', eq', w'⟩ := next (-a) (by simp) (c - a) (by (try simp only at *); omega)
      exact ⟨rfl, .frame n h' m hf hb req eq' saved w' bound rest⟩
  | @relShort c f b a r v k short =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      obtain ⟨enough, _⟩ := walk_cons w (g := ⟨a, 0, [-(a : Int)], []⟩) rfl eq req
      simp only at enough
      omega
  | @need c f b r v k =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      obtain ⟨_, _, next, _⟩ := walk_cons w (g := ⟨1, 0, [0], []⟩) rfl eq req
      obtain ⟨h', eq', w'⟩ := next 0 (by simp) (c + 1) (by (try simp only at *); omega)
      exact ⟨rfl, .frame n h' m hf hb req eq' saved w' bound rest⟩
  | needZero =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      obtain ⟨enough, _⟩ := walk_cons w (g := ⟨1, 0, [0], []⟩) (by simp [summaryOf]) eq req
      simp at enough
  | save =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      refine ⟨rfl, .frame n h (some h) hf hb req eq ?_ (by simpa only [walk] using w) bound rest⟩
      intro x hx
      cases hx
      exact ⟨_, rfl, eq⟩
  | @restore c f b r v k =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      cases m with
      | none => simp [walk] at w
      | some x =>
        simp only [walk, Bool.and_eq_true] at w
        obtain ⟨a, ha, value⟩ := saved x rfl
        cases ha
        exact ⟨rfl, .frame n x (some x) hf hb req value saved w.2 bound rest⟩
  | restoreUnset =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      cases m with
      | none => simp [walk] at w
      | some x =>
        obtain ⟨a, ha, _⟩ := saved x rfl
        cases ha
  | @set c f b a r v k =>
    cases wf with
    | frame n h m hf hb req eq saved w bound rest =>
      simp only [walk, Bool.and_eq_true] at w
      exact ⟨rfl, .frame n (.abs a) m hf hb req rfl saved w.2 bound rest⟩
  | @call c f b r v k g G B hg hB =>
    cases wf with
    | @frame _ _ _ _ _ _ F B' n h m hf hb req eq saved w bound rest =>
      obtain ⟨enough, fits, moved, consts⟩ :=
        walk_cons w (g := G.sum) (by simp [summaryOf, hg]) eq req
      refine ⟨rfl, .frame c (.rel 0) none hg hB enough (by simp [Holds])
        (fun _ h => by cases h) (entry ok hg hB) (by (try simp only at *); omega) ?_⟩
      intro c' out _
      rcases out with ⟨d, hd, value⟩ | member
      · obtain ⟨h', eq', w'⟩ := moved d hd c' value
        exact .frame n h' m hf hb req eq' saved w' bound rest
      · exact .frame n (.abs c') m hf hb req rfl saved (consts c' member) bound rest
  | @jump c f b v k j F B N hf hB hj hN =>
    cases wf with
    | @frame _ _ _ _ _ _ F' B' n h m hf' hb' req eq saved w bound rest =>
      rw [hf] at hf'; cases hf'
      rw [hB] at hb'; cases hb'
      simp only [walk, done, Bool.and_eq_true, List.all_eq_true] at w
      have target := w.2.2 j hj
      rw [hN] at target
      exact ⟨rfl, .frame n h m hf hN req eq saved
        (enter ok hf hN (by simpa using target)) bound rest⟩
  | @ret c f b v k F B hf hB hr =>
    cases wf with
    | @frame _ _ _ _ _ _ F' B' n h m hf' hb' req eq saved w bound rest =>
      rw [hf] at hf'; cases hf'
      rw [hB] at hb'; cases hb'
      have fits := walk_fits w
      simp only [walk, done, hr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at w
      refine ⟨rfl, rest c ?_ (fits_bound fits eq req)⟩
      have out := w.2.1
      cases h with
      | rel d => exact .inl ⟨d, List.contains_iff_mem.mp out, eq⟩
      | abs x =>
        obtain rfl : c = x := eq
        exact .inr (List.contains_iff_mem.mp out)

/-- Safety of every execution from the entry of a checked function. -/
structure Safe (s : Summary) (c₀ : Nat) (u : State) : Prop where
  noUnderflow : u.failed = false
  bounded : u.count ≤ c₀ + s.peak
  returned : u.stack = [] → s.Outcome c₀ u.count

private theorem Good.safe {c₀ top u} (good : Good t c₀ top u) :
    Safe top c₀ u := by
  obtain ⟨live, wf⟩ := good
  generalize hc : u.count = c at wf
  generalize hk : u.stack = k at wf
  cases wf with
  | done ret le => exact ⟨live, by omega, fun _ => by rw [hc]; exact ret⟩
  | frame n h m hf hb req eq saved w bound rest =>
    have := fits_bound (walk_fits w) eq req
    exact ⟨live, by omega, fun e => by rw [hk] at e; simp at e⟩

def initial (f : Nat) (B : Block) (c₀ : Nat) : State := ⟨c₀, false, [⟨f, 0, B.acts, none⟩]⟩

theorem sound (ok : check t = true) {f : Nat} {F : Fn} {B : Block} (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) {c₀ : Nat} (req : F.sum.req ≤ c₀) {u : State}
    (run : Steps t (initial f B c₀) u) : Safe F.sum c₀ u := by
  refine Good.safe (?_ : Good t c₀ F.sum u)
  induction run with
  | refl =>
    refine ⟨rfl, .frame c₀ (.rel 0) none hf hb req (by simp [initial, Holds]) (fun _ h => by cases h)
      (entry ok hf hb) (Nat.le_refl _) ?_⟩
    intro c' ret le
    exact .done ret le
  | tail _ step ih => exact preserve ok ih step

end Solver.Resource
