import EnvSpec.Flow

/-!
Replay certificates on graphs whose edges and actions are grouped by source.
Each step checks the next block using only its two prefixes. An out-of-order
or out-of-range source leaves a nonempty suffix, so it cannot be skipped.
-/
namespace EnvSpec.FlowScan
open Klean.Flow

abbrev State := Nat → Option (List String)

/-- Materialize a compact block-state function for the standard certificate. -/
def table (n : Nat) (state : State) : Inv :=
  ((List.range n).map state).toArray

private def bounded (n : Nat) (state : State) (b : Nat) : Option (List String) :=
  if b < n then state b else none

private theorem lookup (n : Nat) (state : State) (b : Nat) :
    invAt (table n state) b = bounded n state b := by
  by_cases h : b < n <;> simp [invAt, table, bounded, h]

private abbrev Guard := List String → List String → Bool

private def blockOK (guard : Guard) (cfg : Cfg) (state : State) (post : List String) (b : Nat) : Bool :=
  boolShape cfg b &&
    match state b with
    | none => true
    | some held =>
      let acts := actionsAt cfg b
      guard held acts && excludesList held acts &&
        match blockEffect held acts with
        | none => false
        | some next =>
          (!isExit cfg b || next == post) &&
          (succs cfg b).all (fun dst => decide (state dst = some next))

private theorem block_ok {guard : Guard} {cfg : Cfg} {state : State} {post : List String} {b : Nat}
    (ok : blockOK guard cfg (bounded cfg.n state) post b = true) :
    let inv := table cfg.n state
    (boolOk cfg inv b && boolExit cfg inv post b && boolSucc cfg inv b &&
      boolShape cfg b) = true ∧
    (match invAt inv b with
     | none => true
     | some held => guard held (actionsAt cfg b)) = true := by
  simp only [blockOK, boolOk, boolExit, boolSucc, lookup, Bool.and_eq_true] at *
  cases h : bounded cfg.n state b with
  | none => simp [ok.1]
  | some held =>
    cases e : blockEffect held (actionsAt cfg b) <;> simp [h, e] at ok ⊢
    obtain ⟨shape, ⟨permitted, safe⟩, exit, succ⟩ := ok
    exact ⟨⟨⟨⟨safe, exit⟩, succ⟩, shape⟩, permitted⟩

private def scan (guard : Guard) (n : Nat) (state : State) (post : List String) (b : Nat) :
    Nat → List (Nat × Nat) → List (Nat × String) → Bool
  | 0, es, acts => es.isEmpty && acts.isEmpty
  | count + 1, es, acts =>
    let here : Cfg := ⟨n, 0, es.takeWhile (·.1 == b), acts.takeWhile (·.1 == b)⟩
    blockOK guard here state post b &&
      scan guard n state post (b+1) count (es.dropWhile (·.1 == b)) (acts.dropWhile (·.1 == b))

private def checkWith (guard : Guard) (cfg : Cfg) (state : State) (entry post : List String) : Bool :=
  decide (bounded cfg.n state cfg.entry = some entry) &&
    scan guard cfg.n (bounded cfg.n state) post 0 cfg.n cfg.edges cfg.actions

private theorem split_at {α : Type} (xs : List (Nat × α)) (i b : Nat) :
    xs.filter (·.1 == b) =
      (if i = b then (xs.takeWhile (·.1 == i)).filter (·.1 == b) else []) ++
        (xs.dropWhile (·.1 == i)).filter (·.1 == b) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x.1 = i
    · by_cases e : i = b <;> simp [List.takeWhile, List.dropWhile, h, ih, e]
    · simp [List.takeWhile, List.dropWhile, beq_eq_false_iff_ne.mpr h]

private theorem same_block {guard : Guard} {cfg other : Cfg} {b : Nat} (state : State) (post : List String)
    (size : cfg.n = other.n) (es : succs cfg b = succs other b)
    (acts : actionsAt cfg b = actionsAt other b) :
    blockOK guard cfg state post b = blockOK guard other state post b := by
  unfold blockOK boolShape isExit
  rw [size, es, acts]

private theorem scan_ok {guard : Guard} {n : Nat} {state : State} {post : List String}
    {i count : Nat} {es : List (Nat × Nat)} {acts : List (Nat × String)}
    (ok : scan guard n state post i count es acts = true) :
    (∀ b, b < i → es.filter (·.1 == b) = [] ∧ acts.filter (·.1 == b) = []) ∧
    (∀ b, i ≤ b → b < i + count → blockOK guard ⟨n, 0, es, acts⟩ state post b = true) := by
  induction count generalizing i es acts with
  | zero =>
    simp only [scan, Bool.and_eq_true, List.isEmpty_iff] at ok
    simp [ok.1, ok.2]
    omega
  | succ count ih =>
    rw [scan, Bool.and_eq_true] at ok
    obtain ⟨empty, later⟩ := ih ok.2
    constructor
    · intro b hb
      obtain ⟨he, ha⟩ := empty b (by omega)
      rw [split_at es i b, split_at acts i b, he, ha]
      simp [Nat.ne_of_gt hb]
    · intro b lo hi
      by_cases eq : i = b
      · subst b
        obtain ⟨he, ha⟩ := empty i (by omega)
        refine Eq.trans (same_block state post ?_ ?_ ?_) ok.1
        · rfl
        · simp only [succs, split_at es i i, he, ite_true, List.append_nil]
        · simp only [actionsAt, split_at acts i i, ha, ite_true, List.append_nil]
      · refine Eq.trans (same_block state post ?_ ?_ ?_) (later b (by omega) (by omega))
        · rfl
        · simp only [succs, split_at es i b, ite_eq_right eq, List.nil_append]
        · simp only [actionsAt, split_at acts i b, ite_eq_right eq, List.nil_append]

private theorem soundWith {guard : Guard} {cfg : Cfg} {state : State} {entry post : List String}
    (ok : checkWith guard cfg state entry post = true) :
    let inv := table cfg.n state
    checkInvE cfg inv entry post = true ∧
    ((List.range cfg.n).all fun b =>
      match invAt inv b with
      | none => true
      | some held => guard held (actionsAt cfg b)) = true := by
  rw [checkWith, Bool.and_eq_true] at ok
  have blocks (b : Nat) (hb : b ∈ List.range cfg.n) :
      blockOK guard cfg (bounded cfg.n state) post b = true := by
    have res := (scan_ok ok.2).2 b (Nat.zero_le b) (by simpa using List.mem_range.mp hb)
    refine Eq.trans (same_block _ post ?_ ?_ ?_) res <;> rfl
  dsimp only
  rw [checkInvE, lookup, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨⟨ok.1, fun b hb => (block_ok (blocks b hb)).1⟩,
         fun b hb => (block_ok (blocks b hb)).2⟩

def check (cfg : Cfg) (state : State) (entry post : List String) : Bool :=
  checkWith (fun _ _ => true) cfg state entry post

/-- Successful sequential replay proves the original flat CFG certificate. -/
theorem sound {cfg : Cfg} {state : State} {entry post : List String}
    (ok : check cfg state entry post = true) : checkInvE cfg (table cfg.n state) entry post = true :=
  (soundWith (guard := fun _ _ => true) ok).1

/-- Check resource guards on the same ordered action prefix as the balance check. -/
def checkGuarded (cfg : Cfg) (state : State) (entry post : List String) : Bool :=
  checkWith EnvSpec.Flow.guardsHold cfg state entry post

/-- A scanned guard certificate supplies the premises of `EnvSpec.Flow.check_sound`. -/
theorem guarded_sound {cfg : Cfg} {state : State} {entry post : List String}
    (ok : checkGuarded cfg state entry post = true) :
    EnvSpec.Flow.check cfg (table cfg.n state) entry post = true := by
  rw [EnvSpec.Flow.check, Bool.and_eq_true]
  exact soundWith (guard := EnvSpec.Flow.guardsHold) ok

end EnvSpec.FlowScan
