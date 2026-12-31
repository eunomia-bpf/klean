import Klean.Flow
import Klean.AxiomGate

namespace LinuxIdr
open Klean.Flow

/- Map and program iterators share a graph. The link iterator also checks
whether the link has settled. Both retry while holding the same lock. -/
inductive Shape where
  | removeId
  | iterate
  | iterateLink

def graph : Shape → Cfg
  | .removeId =>
    ⟨3, 0, [(0, 1), (0, 2), (1, 2)],
     [(1, "lock"), (1, "access"), (1, "unlock"), (2, "ret")]⟩
  | .iterate =>
    ⟨7, 0, [(0, 1), (0, 6), (1, 2), (1, 5), (2, 3), (2, 4),
            (3, 2), (3, 5), (4, 5), (4, 6), (5, 1), (5, 6)],
     [(0, "lock"), (0, "access"), (5, "access"), (6, "unlock"), (6, "ret")]⟩
  | .iterateLink =>
    ⟨8, 0, [(0, 1), (0, 7), (1, 2), (1, 6), (2, 3), (2, 6), (3, 4),
            (3, 5), (4, 3), (4, 6), (5, 6), (5, 7), (6, 1), (6, 7)],
     [(0, "lock"), (0, "access"), (6, "access"), (7, "unlock"), (7, "ret")]⟩

/- A raw lock or masked IRQs at entry exclude sleep for the entire call.
In that case reserve Flow's spinlock token for the caller and use a
distinct ID lock token, even on non-RT. Releasing the ID lock must never
discharge the caller's obligation or use it to justify an ID access. -/
def initial (outer : Bool) : List String := if outer then ["spinlock"] else []

def token (rt outer : Bool) := if rt || outer then "plain" else "spinlock"

/- A guarded access consumes and immediately restores the one lock token.
This is a precondition check, with no physical unlock or new sleep site. -/
def effects (rt outer : Bool) (event : String) : List String :=
  let take := "acq:" ++ token rt outer
  let drop := "rel:" ++ token rt outer
  match event with
  | "lock" => (if rt then ["sleep"] else []) ++ [take]
  | "access" => [drop, take]
  | "unlock" => [drop]
  | _ => [event]

theorem access_requires_lock (rt outer : Bool) :
    let held := token rt outer :: initial outer
    balanceListK (initial outer) (effects rt outer "access") = none ∧
    balanceListK held (effects rt outer "access") = some held := by
  cases rt <;> cases outer <;> decide

def lower (rt outer : Bool) (g : Cfg) : Cfg :=
  { g with actions := g.actions.flatMap fun (b, a) =>
      (effects rt outer a).map fun e => (b, e) }

def invariant (rt outer : Bool) (s : Shape) : Inv :=
  Array.ofFn fun i : Fin (graph s).n =>
    some (match s with
      | .removeId => initial outer
      | _ => if i.val == 0 then initial outer else token rt outer :: initial outer)

def Safe (g : Cfg) (entry : List String) : Prop :=
  ∀ bs, WalkFrom g g.entry bs →
    (∃ h, foldEffects g bs entry = some h) ∧ foldExcludes g bs entry = true ∧
    (isExit g bs.getLast! = true → foldEffects g bs entry = some entry)

theorem sound (s : Shape) (rt outer : Bool) (inv : Inv)
    (h : checkInvH (lower rt outer (graph s)) inv (initial outer) = true) :
    Safe (lower rt outer (graph s)) (initial outer) := by
  intro bs walk
  have bound : (graph s).entry < (graph s).n := by cases s <;> decide
  obtain ⟨ok, excl, exit⟩ :=
    checkInvH_sound _ _ _ h _ bs _ walk bound (checkInvH_entry _ _ _ h)
  refine ⟨ok, excl, fun hx => ?_⟩
  obtain ⟨_, hf, rfl⟩ := exit hx
  exact hf

theorem safe (s : Shape) (rt : Bool) : Safe (lower rt false (graph s)) [] := by
  apply sound s rt false (invariant rt false s)
  cases s <;> cases rt <;> decide

/- The early return in free_id bypasses the lock even on RT. The other
branch suffices to refute a universal guarantee for an atomic caller. -/
theorem bypass :
    let g := lower true true (graph .removeId)
    WalkFrom g g.entry [0, 2] ∧ isExit g 2 = true ∧
    foldExcludes g [0, 2] (initial true) = true ∧
    foldEffects g [0, 2] (initial true) = some (initial true) := by
  exact ⟨.step (by decide) (.here 2), by decide⟩

def lockPath : Shape → List Nat
  | .removeId => [0, 1]
  | .iterate | .iterateLink => [0]

def AtomicResult (g : Cfg) (conflict : Option (List Nat)) : Prop :=
  match conflict with
  | none => Safe g (initial true)
  | some bs =>
    WalkFrom g g.entry bs ∧ foldExcludes g bs (initial true) = false ∧
    ¬ ∃ inv, checkInvH g inv (initial true) = true

theorem atomicResult (s : Shape) (rt : Bool) :
    AtomicResult (lower rt true (graph s)) (if rt then some (lockPath s) else none) := by
  cases rt
  · apply sound s false true (invariant false true s)
    cases s <;> decide
  · let g := lower true true (graph s)
    have walk : WalkFrom g g.entry (lockPath s) := by
      cases s
      · exact .step (by decide) (.here 1)
      · exact .here 0
      · exact .here 0
    have bad : foldExcludes g (lockPath s) (initial true) = false := by
      cases s <;> decide
    refine ⟨walk, bad, ?_⟩
    rintro ⟨inv, h⟩
    exact Bool.false_ne_true (bad.symm.trans (sound s true true inv h _ walk).2.1)

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in [``access_requires_lock, ``sound, ``safe, ``bypass, ``atomicResult] do
    unless Klean.constantOk env c do throwError "AxiomGate failed on {c}"

end LinuxIdr
