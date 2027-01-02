import Solver.Resource.Compose

/-!
# Counter balance without a height bound

Recursion which holds the counter across a recursive call has no finite peak, so
`check` rejects it and, with it, every caller. Underflow freedom and the net
change at return do not depend on the peak. This checker drops the two peak
comparisons and claims nothing about the height of the counter. The machine and
the summaries are those of `Compose`; `Summary.peak` is never read.
-/

namespace Solver.Resource

def walkNet (t : Tree) (s : Summary) (done : Int → Bool) : List Act → Int → Bool
  | [], h => done h
  | a :: rest, h =>
    match summaryOf t a with
    | none => false
    | some c =>
      decide ((c.req : Int) ≤ h + s.req) && c.deltas.all fun d => walkNet t s done rest (h + d)

def checkNetFn (t : Tree) (f : Fn) : Bool :=
  (f.blocks[0]?).any (fun b => b.heights.contains 0) &&
    f.blocks.all fun b => b.heights.all (walkNet t f.sum (done f b) b.acts)

def checkNetPart (t part : Tree) : Bool := part.toList.all (checkNetFn t)

theorem combineNet {t a b : Tree} (k : Nat) (left : checkNetPart t a = true)
    (right : checkNetPart t b = true) : checkNetPart t (.fork k a b) = true := by
  simp only [checkNetPart, Tree.toList, List.all_append, Bool.and_eq_true]
  exact ⟨left, right⟩

def checkNet (t : Tree) : Bool := checkNetPart t t

/-- `c₀` is the counter on entry to the outermost function `top`. -/
private inductive NetWf (t : Tree) (c₀ : Nat) (top : Summary) : Nat → List Frame → Prop where
  | done {c : Nat} : (∃ d ∈ top.deltas, (c : Int) = c₀ + d) → NetWf t c₀ top c []
  | frame {c : Nat} {f b r k F B} (n : Nat) (h : Int) :
      t.lookup f = some F → F.blocks[b]? = some B → F.sum.req ≤ n → (c : Int) = n + h →
      walkNet t F.sum (done F B) r h = true →
      (∀ m : Nat, (∃ d ∈ F.sum.deltas, (m : Int) = n + d) → NetWf t c₀ top m k) →
      NetWf t c₀ top c (⟨f, b, r⟩ :: k)

private theorem walkNet_cons {t s done'} {a : Act} {r : List Act} {h : Int} {c : Summary}
    (w : walkNet t s done' (a :: r) h = true) (sum : summaryOf t a = some c) :
    (c.req : Int) ≤ h + s.req ∧ ∀ d ∈ c.deltas, walkNet t s done' r (h + d) = true := by
  simpa only [walkNet, sum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using w

variable {t : Tree}

private theorem enterNet (ok : checkNet t = true) {f b : Nat} {F : Fn} {B : Block} {h : Int}
    (hf : t.lookup f = some F) (hb : F.blocks[b]? = some B) (mem : B.heights.contains h = true) :
    walkNet t F.sum (done F B) B.acts h = true := by
  have checked : checkNetFn t F = true := List.all_eq_true.mp ok F (Tree.member hf)
  have all := (Bool.and_eq_true_iff.mp checked).2
  exact List.all_eq_true.mp (List.all_eq_true.mp all B (List.mem_of_getElem? hb)) h
    (List.contains_iff_mem.mp mem)

private theorem entryNet (ok : checkNet t = true) {f : Nat} {F : Fn} {B : Block}
    (hf : t.lookup f = some F) (hb : F.blocks[0]? = some B) :
    walkNet t F.sum (done F B) B.acts 0 = true := by
  have checked : checkNetFn t F = true := List.all_eq_true.mp ok F (Tree.member hf)
  have first := (Bool.and_eq_true_iff.mp checked).1
  rw [hb] at first
  exact enterNet ok hf hb (by simpa using first)

private def NetGood (t : Tree) (c₀ : Nat) (top : Summary) (s : State) : Prop :=
  s.failed = false ∧ NetWf t c₀ top s.count s.stack

private theorem preserveNet (ok : checkNet t = true) {c₀ top s u} (good : NetGood t c₀ top s)
    (step : Step t s u) : NetGood t c₀ top u := by
  obtain ⟨_, wf⟩ := good
  cases step with
  | @acq c f b m r k =>
    cases wf with
    | frame n h hf hb req eq w rest =>
      obtain ⟨_, next⟩ := walkNet_cons w (c := ⟨0, m, [(m : Int)]⟩) rfl
      exact ⟨rfl, .frame n (h + m) hf hb req (by (try simp only at *); omega)
        (next m (by simp)) rest⟩
  | @rel c f b m r k le =>
    cases wf with
    | frame n h hf hb req eq w rest =>
      obtain ⟨_, next⟩ := walkNet_cons w (c := ⟨m, 0, [-(m : Int)]⟩) rfl
      exact ⟨rfl, .frame n (h + -m) hf hb req (by (try simp only at *); omega)
        (next (-m) (by simp)) rest⟩
  | @relShort c f b m r k short =>
    cases wf with
    | frame n h hf hb req eq w rest =>
      obtain ⟨enough, _⟩ := walkNet_cons w (c := ⟨m, 0, [-(m : Int)]⟩) rfl
      simp only at enough eq
      omega
  | need =>
    cases wf with
    | frame n h hf hb req eq w rest =>
      obtain ⟨_, next⟩ := walkNet_cons w (c := ⟨1, 0, [0]⟩) rfl
      exact ⟨rfl, .frame n (h + 0) hf hb req (by (try simp only at *); omega)
        (next 0 (by simp)) rest⟩
  | needZero =>
    cases wf with
    | frame n h hf hb req eq w rest =>
      obtain ⟨enough, _⟩ := walkNet_cons w (c := ⟨1, 0, [0]⟩) rfl
      simp only at enough eq
      omega
  | @call c f b r k g G B hg hB =>
    cases wf with
    | @frame _ _ _ _ _ F B' n h hf hb req eq w rest =>
      obtain ⟨enough, next⟩ := walkNet_cons w (c := G.sum) (by simp [summaryOf, hg])
      refine ⟨rfl, .frame c 0 hg hB (by (try simp only at *); omega)
        (by (try simp only at *); omega) (entryNet ok hg hB) ?_⟩
      rintro m ⟨d, hd, hm⟩
      exact .frame n (h + d) hf hb req (by (try simp only at *); omega) (next d hd) rest
  | @jump c f b k j F B N hf hB hj hN =>
    cases wf with
    | @frame _ _ _ _ _ F' B' n h hf' hb' req eq w rest =>
      rw [hf] at hf'; cases hf'
      rw [hB] at hb'; cases hb'
      simp only [walkNet, done, Bool.and_eq_true, List.all_eq_true] at w
      have target := w.2 j hj
      rw [hN] at target
      exact ⟨rfl, .frame n h hf hN req eq (enterNet ok hf hN (by simpa using target)) rest⟩
  | @ret c f b k F B hf hB hr =>
    cases wf with
    | @frame _ _ _ _ _ F' B' n h hf' hb' req eq w rest =>
      rw [hf] at hf'; cases hf'
      rw [hB] at hb'; cases hb'
      simp only [walkNet, done, hr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at w
      exact ⟨rfl, rest c ⟨h, List.contains_iff_mem.mp w.1, eq⟩⟩

/-- `Safe` without the height bound. -/
structure NetSafe (s : Summary) (c₀ : Nat) (u : State) : Prop where
  noUnderflow : u.failed = false
  returned : u.stack = [] → ∃ d ∈ s.deltas, (u.count : Int) = c₀ + d

theorem soundNet (ok : checkNet t = true) {f : Nat} {F : Fn} {B : Block} (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) {c₀ : Nat} (req : F.sum.req ≤ c₀) {u : State}
    (run : Steps t (initial f B c₀) u) : NetSafe F.sum c₀ u := by
  have good : NetGood t c₀ F.sum u := by
    induction run with
    | refl =>
      exact ⟨rfl, .frame c₀ 0 hf hb req (by simp [initial]) (entryNet ok hf hb)
        (fun _ ret => .done ret)⟩
    | tail _ step ih => exact preserveNet ok ih step
  obtain ⟨live, wf⟩ := good
  refine ⟨live, fun empty => ?_⟩
  rw [empty] at wf
  cases wf with
  | done ret => exact ret

end Solver.Resource
