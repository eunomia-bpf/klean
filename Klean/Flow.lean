import Lean

/-!
# `Klean.Flow`: CFG resource-guard verification

A function is a finite control-flow graph over `n` blocks (`0 ≤ b < n`), each
block carrying an ordered list of resource actions (`acq:<kind>`, `rel:<kind>`,
`ret`).  The checker verifies an explicit per-block invariant certificate
`inv : Array (Option (List String))`:

* `inv[entry]?` is `some []` (entry starts with no resources held);
* for every block `b` with `inv[b] = some h`, executing the block's actions
  (in order) never releases an unheld kind and never executes an action
  excluded while holding that state (`sleep` while a spinlock or RCU read
  section is held), yielding `some h'`;
* if the block ends in `ret`, then `h' = []` (no leaked resource on any exit);
* for every edge `(b, b')` from a block with `inv[b] = some h`, the
  successor invariant is `inv[b'] = some h'` (exact agreement across all
  converging arms and loop back-edges, with no loop unrolling).

All obligations are `Bool` comparisons over bounded loops (`List.all`,
`Array.all`) over the finite graph, so `checkInv` is **total** and
kernel-checkable by `decide`.
-/

namespace Klean.Flow

/-- A finite CFG. -/
structure Cfg where
  /-- number of blocks (`0..n-1`) -/
  n : Nat
  /-- entry block -/
  entry : Nat
  edges : List (Nat × Nat)
  actions : List (Nat × String)
  deriving Repr, Inhabited, DecidableEq

/-- Actions executed at block `b`, in order. -/
def actionsAt (cfg : Cfg) (b : Nat) : List String :=
  (cfg.actions.filter (fun a => a.1 == b)).map Prod.snd

/-- Outgoing successor blocks of `b`. -/
def succs (cfg : Cfg) (b : Nat) : List Nat :=
  (cfg.edges.filter (fun e => e.1 == b)).map Prod.snd

/-- Kind-coded action: `acq:<k>` / `rel:<k>`; other strings are neutral. -/
def actionKind (a : String) : Option (Bool × String) :=
  match a.toList with
  | 'a' :: 'c' :: 'q' :: ':' :: rest => some (true, String.mk rest)
  | 'r' :: 'e' :: 'l' :: ':' :: rest => some (false, String.mk rest)
  | _ => none

/-- One step of the per-kind resource state. -/
def balanceStepK (held : List String) (a : String) : Option (List String) :=
  match actionKind a with
  | none => some held
  | some (true, k) => some (k :: held)
  | some (false, k) =>
      if held.contains k then some (held.filter (fun x => x != k)) else none

/-- Run a whole action list. -/
def balanceListK (held : List String) (acts : List String) : Option (List String) :=
  match acts with
  | [] => some held
  | a :: rest =>
      match balanceStepK held a with
      | none => none
      | some h => balanceListK h rest

/-- `Excludes`: `sleep` is forbidden while a spinlock or RCU read section is
held. -/
def excludes (held : List String) (a : String) : Bool :=
  (a != "sleep") || (!(held.contains "spinlock") && !(held.contains "rcu"))

/-- All actions are excluded-safe in order from `held`; the state evolves by
`balanceStepK`. -/
def excludesList (held : List String) (acts : List String) : Bool :=
  match acts with
  | [] => true
  | a :: rest =>
      if excludes held a then
        match balanceStepK held a with
        | none => excludesList held rest
        | some h => excludesList h rest
      else false

/-- Run the non-`ret` actions of a block. -/
def blockEffect (held : List String) (acts : List String) : Option (List String) :=
  balanceListK held (acts.filter (fun a => a != "ret"))

/-- Per-block invariant certificate. -/
abbrev Inv := Array (Option (List String))

/-- The invariant at block `b`. -/
def invAt (inv : Inv) (b : Nat) : Option (List String) :=
  match inv[b]? with
  | some v => v
  | none => none

/-- Does block `b` end in `ret`? -/
def isExit (cfg : Cfg) (b : Nat) : Bool :=
  (actionsAt cfg b).contains "ret"

/-- Obligation 1: the actions of `b` never release an unheld kind and never
sleep while atomic. -/
def boolOk (cfg : Cfg) (inv : Inv) (b : Nat) : Bool :=
  match invAt inv b with
  | none => true
  | some h => excludesList h (actionsAt cfg b) &&
      (match blockEffect h (actionsAt cfg b) with
       | none => false
       | some _ => true)

/-- Obligation 2: exits leave nothing held. -/
def boolExit (cfg : Cfg) (inv : Inv) (b : Nat) : Bool :=
  match invAt inv b with
  | none => true
  | some h =>
      (!isExit cfg b) ||
      (match blockEffect h (actionsAt cfg b) with
       | none => false
       | some h' => h' == [])

/-- Obligation 3: every successor's invariant equals the block's result. -/
def boolSucc (cfg : Cfg) (inv : Inv) (b : Nat) : Bool :=
  match invAt inv b with
  | none => true
  | some h =>
      match blockEffect h (actionsAt cfg b) with
      | none => false
      | some h' => (succs cfg b).all (fun b' => decide (invAt inv b' = some h'))

/-- Finite graph structure obligations. -/
def boolShape (cfg : Cfg) (b : Nat) : Bool :=
  (!isExit cfg b || (succs cfg b).isEmpty) &&
  (succs cfg b).all (fun b' => decide (b' < cfg.n)) &&
  decide (b < cfg.n)

/-- The full certificate check.  Total. -/
def checkInv (cfg : Cfg) (inv : Inv) : Bool :=
  decide (invAt inv cfg.entry = some []) &&
  (List.range cfg.n).all (fun b =>
    boolOk cfg inv b && boolExit cfg inv b && boolSucc cfg inv b && boolShape cfg b)

/-! ## Executable replay of a walk -/

/-- Fold block effects of a block list from held state `h`. -/
def foldEffects (cfg : Cfg) : List Nat → List String → Option (List String)
  | [], h => some h
  | b :: rest, h =>
      match blockEffect h (actionsAt cfg b) with
      | none => none
      | some h1 => foldEffects cfg rest h1

/-- Every block of the list is excluded-safe along the replayed state. -/
def foldExcludes (cfg : Cfg) : List Nat → List String → Bool
  | [], _ => true
  | b :: rest, h =>
      if excludesList h (actionsAt cfg b) then
        match blockEffect h (actionsAt cfg b) with
        | none => foldExcludes cfg rest h
        | some h1 => foldExcludes cfg rest h1
      else false

/-- A walk from `b0`: head is `b0`, consecutive blocks follow edges. -/
inductive WalkFrom (cfg : Cfg) : Nat → List Nat → Prop where
  | here (b0 : Nat) : WalkFrom cfg b0 [b0]
  | step {b0 b' rest} : (b0, b') ∈ cfg.edges → WalkFrom cfg b' (b' :: rest) →
      WalkFrom cfg b0 (b0 :: b' :: rest)

/-! ## Lemmas -/

theorem bool_ok_true (h s : Nat) (q : Bool) : (h == s || q) = true →
    h = s ∨ q = true := by
  intro hq
  rw [Bool.or_eq_true, beq_iff_eq] at hq
  exact hq

theorem bool_ok_false (h s : Nat) (q : Bool) : (h == s || q) = true →
    h ≠ s → q = true := by
  intro hq hne
  rcases bool_ok_true h s q hq with rfl | h2
  · exact absurd rfl hne
  · exact h2

theorem foldExcludes_cons (cfg : Cfg) (b : Nat) (rest : List Nat)
    (h : List String) :
    foldExcludes cfg (b :: rest) h =
      if excludesList h (actionsAt cfg b) then
        match blockEffect h (actionsAt cfg b) with
        | none => foldExcludes cfg rest h
        | some h1 => foldExcludes cfg rest h1
      else false := rfl

theorem checkInv_entry (cfg : Cfg) (inv : Inv) (h : checkInv cfg inv = true) :
    invAt inv cfg.entry = some [] := by
  unfold checkInv at h
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

theorem checkInv_mem (cfg : Cfg) (inv : Inv) (h : checkInv cfg inv = true)
    (b : Nat) (hn : b < cfg.n) :
    boolOk cfg inv b = true ∧ boolExit cfg inv b = true ∧
    boolSucc cfg inv b = true ∧ boolShape cfg b = true := by
  unfold checkInv at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hb := h.2 b (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true] at hb
  exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩

theorem shape_bounds (cfg : Cfg) (hsh : boolShape cfg b = true)
    (hedge : (b, b') ∈ cfg.edges) : b' < cfg.n := by
  unfold boolShape at hsh
  simp only [Bool.and_eq_true] at hsh
  have hsucc : b' ∈ succs cfg b := by simp [succs, hedge]
  exact of_decide_eq_true ((List.all_eq_true.mp hsh.1.2) b' hsucc)

theorem blockOk_effect (cfg : Cfg) (inv : Inv) (b : Nat) (h0 : List String)
    (hb : invAt inv b = some h0) (hok : boolOk cfg inv b = true) :
    excludesList h0 (actionsAt cfg b) = true ∧ ∃ h',
      blockEffect h0 (actionsAt cfg b) = some h' := by
  simp only [boolOk, hb] at hok
  rw [Bool.and_eq_true] at hok
  refine ⟨hok.1, ?_⟩
  cases he : blockEffect h0 (actionsAt cfg b) with
  | none => simp [he] at hok
  | some h' => exact ⟨h', rfl⟩

theorem checkInv_step (cfg : Cfg) (inv : Inv) (h : checkInv cfg inv = true)
    (b b' : Nat) (hn : b < cfg.n) (hb : invAt inv b = some h0)
    (hedge : (b, b') ∈ cfg.edges) :
    excludesList h0 (actionsAt cfg b) = true ∧
    ∃ h', blockEffect h0 (actionsAt cfg b) = some h' ∧
      invAt inv b' = some h' := by
  obtain ⟨hok, hexi, hsucc, hsh⟩ := checkInv_mem cfg inv h b hn
  obtain ⟨hex, h'⟩ := blockOk_effect cfg inv b h0 hb hok
  have hnb := shape_bounds cfg hsh hedge
  refine ⟨hex, ?_⟩
  obtain ⟨h', he⟩ := h'
  simp only [boolSucc, hb, he] at hsucc
  have hmem : b' ∈ succs cfg b := by simp [succs, hedge]
  have := (List.all_eq_true.mp hsucc) b' hmem
  exact ⟨h', he, by simpa using of_decide_eq_true this⟩

theorem checkInv_exit (cfg : Cfg) (inv : Inv) (h : checkInv cfg inv = true)
    (b : Nat) (hn : b < cfg.n) (hb : invAt inv b = some h0)
    (hx : isExit cfg b = true) :
    blockEffect h0 (actionsAt cfg b) = some [] := by
  obtain ⟨hok, hexi, _, _⟩ := checkInv_mem cfg inv h b hn
  obtain ⟨_, h'⟩ := blockOk_effect cfg inv b h0 hb hok
  obtain ⟨h', he⟩ := h'
  simp only [boolExit, hb, he] at hexi
  simp [hx] at hexi
  -- hexi : (some h' == []) = true
  have : h' = [] := by simpa using hexi
  rw [he, this]

/-- Soundness along every finite walk: `checkInv` implies that replaying any
walk from the entry never fails, never executes an excluded action, and returns
with the empty held state at every exit block (arbitrary length, loops
included). -/
theorem getLast!_cons_cons {α : Type} [Inhabited α] (a b : α) (l : List α) :
    (a :: b :: l).getLast! = (b :: l).getLast! := by
  simp [List.getLast!]

theorem checkInv_sound (cfg : Cfg) (inv : Inv) (hcheck : checkInv cfg inv = true) :
    ∀ (b0 : Nat) (bs : List Nat) (h0 : List String),
      WalkFrom cfg b0 bs → b0 < cfg.n → invAt inv b0 = some h0 →
      (∃ hf, foldEffects cfg bs h0 = some hf) ∧
      foldExcludes cfg bs h0 = true ∧
      (isExit cfg (bs.getLast!) = true →
        ∃ hf, foldEffects cfg bs h0 = some hf ∧ hf = []) := by
  intro b0 bs h0 hw
  revert h0
  induction hw with
  | here b0 =>
      intro h0 hn hb
      obtain ⟨hok, _, _, _⟩ := checkInv_mem cfg inv hcheck b0 hn
      obtain ⟨hex, h'⟩ := blockOk_effect cfg inv b0 h0 hb hok
      obtain ⟨h', he⟩ := h'
      refine ⟨⟨h', by simp [foldEffects, he]⟩, ?_, ?_⟩
      · rw [foldExcludes_cons]
        simp [hex, he, foldExcludes]
      · intro hx
        have hexit := checkInv_exit cfg inv hcheck b0 hn hb hx
        exact ⟨[], by simp [foldEffects, hexit], rfl⟩
  | @step b0 b' rest hedge hw' ih =>
      intro h0 hn hb
      obtain ⟨hex, h', he, hinv'⟩ := checkInv_step cfg inv hcheck b0 b' hn hb hedge
      have hbn : b' < cfg.n := by
        obtain ⟨_, _, _, hsh⟩ := checkInv_mem cfg inv hcheck b0 hn
        exact shape_bounds cfg hsh hedge
      obtain ⟨hfold, hexcl, hexit⟩ := ih h' hbn hinv'
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨hf, hf'⟩ := hfold
        exact ⟨hf, by show foldEffects cfg (b0 :: b' :: rest) h0 = some hf; simp only [foldEffects, he]; exact hf'⟩
      · rw [foldExcludes_cons]
        simp [hex, he]
        exact hexcl
      · intro hx
        have hlast : (b0 :: b' :: rest).getLast! = (b' :: rest).getLast! :=
          getLast!_cons_cons b0 b' rest
        rw [hlast] at hx
        obtain ⟨hf, hfold', hempty⟩ := hexit hx
        refine ⟨hf, ?_, hempty⟩
        show foldEffects cfg (b0 :: b' :: rest) h0 = some hf
        simp only [foldEffects, he]
        exact hfold' 

end Klean.Flow
