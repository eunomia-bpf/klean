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

def token (rt : Bool) := if rt then "plain" else "spinlock"

/- A guarded access consumes and immediately restores the one lock token.
This is a precondition check, with no physical unlock or new sleep site. -/
def effects (rt : Bool) (event : String) : List String :=
  let take := "acq:" ++ token rt
  let drop := "rel:" ++ token rt
  match event with
  | "lock" => (if rt then ["sleep"] else []) ++ [take]
  | "access" => [drop, take]
  | "unlock" => [drop]
  | _ => [event]

theorem access_requires_lock (rt : Bool) :
    balanceListK [] (effects rt "access") = none ∧
    balanceListK [token rt] (effects rt "access") = some [token rt] := by
  cases rt <;> decide

def lower (rt : Bool) (g : Cfg) : Cfg :=
  { g with actions := g.actions.flatMap fun (b, a) =>
      (effects rt a).map fun e => (b, e) }

def invariant (rt : Bool) (s : Shape) : Inv :=
  Array.ofFn fun i : Fin (graph s).n =>
    some (match s with
      | .removeId => []
      | _ => if i.val == 0 then [] else [token rt])

theorem checked (s : Shape) (rt : Bool) :
    checkInv (lower rt (graph s)) (invariant rt s) = true := by
  cases s <;> cases rt <;> decide

def Safe (g : Cfg) : Prop :=
  ∀ bs, WalkFrom g g.entry bs →
    (∃ h, foldEffects g bs [] = some h) ∧ foldExcludes g bs [] = true ∧
    (isExit g bs.getLast! = true → foldEffects g bs [] = some [])

theorem safe (s : Shape) (rt : Bool) : Safe (lower rt (graph s)) := by
  intro bs walk
  have h := checked s rt
  have bound : (lower rt (graph s)).entry < (lower rt (graph s)).n := by
    change (graph s).entry < (graph s).n
    cases s <;> decide
  obtain ⟨ok, excl, exit⟩ := checkInv_sound _ _ h _ bs [] walk bound (checkInv_entry _ _ h)
  refine ⟨ok, excl, fun hx => ?_⟩
  obtain ⟨_, hf, rfl⟩ := exit hx
  exact hf

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in [``access_requires_lock, ``checked, ``safe] do
    unless Klean.constantOk env c do throwError "AxiomGate failed on {c}"

end LinuxIdr
