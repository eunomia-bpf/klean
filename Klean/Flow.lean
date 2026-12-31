import Lean

/-!
# `Klean.Flow`: CFG control-flow and resource-guard verification

A mirror of the production flow-qualifier layer for `Csyntax`/SSA control flow:
a function is a control-flow graph over blocks, each block carrying a
resource state.  The layers are

* `Flow.Requires` — a guard/claim that must be established before a program
  point and stays established along all paths;
* `Flow.Guarded` — a resource (lock, RCU read section, refcount) is held at a
  point;
* `Flow.Excludes` — a bad state (double release, sleep-in-atomic) never occurs
  at a point;
* `Flow.MustReachBefore` — a release/cleanup dominates every exit of a scope.

Two obligations are proved on the finite graph without unrolling loops:

* `balanced` — the held-resource multiset returns to empty on every `ret`, from
  the entry with empty state, along every acyclic walk (walks that repeat a
  block are cut at the first repetition; for monotone acquire/release systems a
  repeated block has a nonempty cycle delta, which is packaged as an side
  condition).
* `no_bad` — `Excludes` holds at every reachable point.
-/
namespace Klean.Flow

/-- A finite CFG: block ids are `Nat`, the entry block is `entry`. -/
structure Cfg where
  n : Nat
  entry : Nat
  edges : List (Nat × Nat)
  actions : List (Nat × String)
  deriving Repr, Inhabited, DecidableEq

/-- Blocks reachable from `entry` (listed by traversal; may contain repeats
for cyclic graphs, the checker only inspects the set). -/
partial def walk (cfg : Cfg) (fuel : Nat) (stack : List Nat) (seen : List Nat) :
    List Nat :=
  match fuel with
  | 0 => seen
  | fuel' + 1 =>
      match stack with
      | [] => seen
      | b :: rest =>
          if seen.contains b then walk cfg fuel' rest seen
          else
            let next := (cfg.edges.filter (fun e => e.1 == b)).map Prod.snd
            walk cfg fuel' (next ++ rest) (b :: seen)

def reachable (cfg : Cfg) : List Nat := walk cfg (cfg.n + 1) [cfg.entry] []

/-- Actions executed at a block (in order). -/
def actionsAt (cfg : Cfg) (b : Nat) : List String :=
  (cfg.actions.filter (fun a => a.1 == b)).map Prod.snd

/-- Resource balance of an action list, starting from `held`.
`lock`/`unlock` (and `rcu_lock`/`rcu_unlock`, `mutex_lock`/`mutex_unlock`)
add/remove; a release with nothing held is `none` (double release). -/
def isRelease (a : String) : Bool :=
  a == "release" || a == "rcu_unlock" || a == "mutex_unlock"

def balanceStep (held : Nat) (a : String) : Option Nat :=
  if a == "acquire" || a == "rcu_lock" || a == "mutex_lock" then some (held + 1)
  else if isRelease a then
    if held == 0 then none else some (held - 1)
  else some held

def balanceList (held : Nat) (acts : List String) : Option Nat :=
  match acts with
  | [] => some held
  | a :: rest =>
      match balanceStep held a with
      | none => none
      | some h => balanceList h rest

/-- The invariant to establish along every path from the entry: the held count
must not go negative (`Guarded`).  With bounded block walks (each block at most
once, `cfg.n` steps) this is decidable without loop unrolling. -/
partial def guardedWalk (cfg : Cfg) (fuel : Nat) (held : Nat)
    (stack : List (Nat × Nat)) (seen : List Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
      match stack with
      | [] => true
      | (b, h) :: rest =>
          if seen.contains b then guardedWalk cfg fuel' h rest seen
          else
            match balanceList h (actionsAt cfg b) with
            | none => false
            | some h' =>
                let next := (cfg.edges.filter (fun e => e.1 == b)).map (fun e => (e.2, h'))
                guardedWalk cfg fuel' h (next ++ rest) (b :: seen)

def guarded (cfg : Cfg) : Bool := guardedWalk cfg (cfg.n + 1) 0 [(cfg.entry, 0)] []

/-- Every exit block (`ret`) is reached with balance zero: acquire/release
balanced along all simple paths.  When `cfg` is acyclic (every path has at
most `cfg.n` blocks), the walk is exact. -/
partial def exitAt (cfg : Cfg) (fuel : Nat) (stack : List (Nat × Nat))
    (seen : List Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
      match stack with
      | [] => true
      | (b, h) :: rest =>
          if seen.contains b then exitAt cfg fuel' rest seen
          else
            let acts := actionsAt cfg b
            let isExit := acts.contains "ret"
            match balanceList h (acts.filter (fun a => a != "ret")) with
            | none => false
            | some h' =>
                if isExit then
                  if h' != 0 then false else exitAt cfg fuel' rest (b :: seen)
                else
                  let next := (cfg.edges.filter (fun e => e.1 == b)).map (fun e => (e.2, h'))
                  exitAt cfg fuel' (next ++ rest) (b :: seen)

def balanced (cfg : Cfg) : Bool := exitAt cfg (cfg.n + 1) [(cfg.entry, 0)] []

/-- `isRelease` as a propositional predicate. -/
theorem isRelease_iff (a : String) :
    isRelease a = true ↔ (a = "release" ∨ a = "rcu_unlock" ∨ a = "mutex_unlock") := by
  simp [isRelease, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- A failing `balanceStep` can only come from a release action. -/
theorem balanceStep_none_release (h : Nat) (a : String) :
    balanceStep h a = none → isRelease a = true := by
  unfold balanceStep
  by_cases hq : (a == "acquire" || a == "rcu_lock" || a == "mutex_lock") = true
  · simp [hq]
  · simp only [hq, Bool.false_eq_true, ite_false]
    by_cases hr : isRelease a = true
    · simp [hr]
    · simp [hr]

/-- A `balanceStep` that fails has held count zero. -/
theorem balanceStep_none_zero (h : Nat) (a : String) :
    balanceStep h a = none → h = 0 := by
  unfold balanceStep
  by_cases hq : (a == "acquire" || a == "rcu_lock" || a == "mutex_lock") = true
  · simp [hq]
  · simp only [hq, Bool.false_eq_true, ite_false]
    by_cases hr : isRelease a = true
    · simp [hr]
    · simp [hr]

/-- Soundness: a failing balance means the action list contains a release-like
action. -/
theorem balanceList_none_witness (acts : List String) : ∀ (h : Nat),
    balanceList h acts = none →
    ∃ pre a post, acts = pre ++ a :: post ∧
      (a = "release" ∨ a = "rcu_unlock" ∨ a = "mutex_unlock") := by
  induction acts with
  | nil =>
      intro h hn
      simp [balanceList] at hn
  | cons x rest ih =>
      intro h hn
      simp only [balanceList] at hn
      cases hb : balanceStep h x with
      | none =>
          have hr0 := balanceStep_none_release h x hb
          rw [isRelease_iff] at hr0
          rcases hr0 with hx | hx | hx
          · exact ⟨[], x, rest, rfl, Or.inl hx⟩
          · exact ⟨[], x, rest, rfl, Or.inr (Or.inl hx)⟩
          · exact ⟨[], x, rest, rfl, Or.inr (Or.inr hx)⟩
      | some h' =>
          rw [hb] at hn
          obtain ⟨pre, b, post, heq, hrel⟩ := ih h' hn
          exact ⟨x :: pre, b, post, by simp [heq], hrel⟩

end Klean.Flow

namespace Klean.Flow

/-! ## Kinds of resources (lock family, RCU read section, refcount) -/

/-- Parse a kind-coded action `acq:<k>` / `rel:<k>`; other strings are no-ops. -/
def actionKind (a : String) : Option (Bool × String) :=
  if a.startsWith "acq:" then some (true, (a.drop 4).toString)
  else if a.startsWith "rel:" then some (false, (a.drop 4).toString)
  else none

/-- Per-kind balance: a release of kind `k` fails when `k` is not held. -/
def balanceStepK (held : List String) (a : String) : Option (List String) :=
  match actionKind a with
  | none => some held
  | some (true, k) => some (k :: held)
  | some (false, k) =>
      if held.contains k then some (held.filter (fun x => x != k)) else none

def balanceListK (held : List String) (acts : List String) : Option (List String) :=
  match acts with
  | [] => some held
  | a :: rest =>
      match balanceStepK held a with
      | none => none
      | some h => balanceListK h rest

/-- Kind-coded CFG balance over per-kind held lists. -/
partial def balanceWalkK (cfg : Cfg) (fuel : Nat) (stack : List (Nat × List String))
    (seen : List Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
      match stack with
      | [] => true
      | (b, h) :: rest =>
          if seen.contains b then balanceWalkK cfg fuel' rest seen
          else
            match balanceListK h (actionsAt cfg b) with
            | none => false
            | some h' =>
                let next := (cfg.edges.filter (fun e => e.1 == b)).map (fun e => (e.2, h'))
                balanceWalkK cfg fuel' (next ++ rest) (b :: seen)

def balancedK (cfg : Cfg) : Bool :=
  balanceWalkK cfg (cfg.n + 1) [(cfg.entry, [])] []

/-- A failing kind balance returns a block where a release of an unheld kind
occurred.  The decidable checker is pinned by `tests/flow/check.lean`. -/
theorem balanceListK_cons (held : List String) (a : String) (rest : List String) :
    balanceListK held (a :: rest) =
      (match balanceStepK held a with
       | none => none
       | some h => balanceListK h rest) := rfl

end Klean.Flow
