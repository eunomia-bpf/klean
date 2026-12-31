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

theorem sound (g : Cfg) (entry : List String) (inv : Inv)
    (bound : g.entry < g.n) (h : checkInvH g inv entry = true) :
    Safe g entry := by
  intro bs walk
  obtain ⟨ok, excl, exit⟩ :=
    checkInvH_sound _ _ _ h _ bs _ walk bound (checkInvH_entry _ _ _ h)
  refine ⟨ok, excl, fun hx => ?_⟩
  obtain ⟨_, hf, rfl⟩ := exit hx
  exact hf

theorem safe (s : Shape) (rt : Bool) : Safe (lower rt false (graph s)) [] := by
  apply sound _ _ (invariant rt false s) (by cases s <;> cases rt <;> decide)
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
  · apply sound _ _ (invariant false true s) (by cases s <;> decide)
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
    exact Bool.false_ne_true (bad.symm.trans (sound g _ inv (by cases s <;> decide) h _ walk).2.1)

/- bpf_map_get_fd_by_id splits the unlock across two blocks on non-RT
and joins before a single unlock on RT. Keep the actual branches. -/
def mapFdGraph (rt : Bool) : Cfg :=
  ⟨10, 0, [(0, 1), (0, 9), (1, 2), (1, 9), (2, 3), (2, 9), (3, 4), (3, 5),
           (4, if rt then 5 else 6), (5, 6), (5, 7), (6, 9), (7, 8), (7, 9), (8, 9)],
   [(3, "lock"), (3, "access")] ++
   (if rt then [(4, "inc")] else [(4, "unlock"), (5, "inc")]) ++
   [(5, "unlock"), (7, "fd"), (8, "put"), (9, "ret")]⟩

/- For an empty entry, give the ID lock the exclusion token on both
profiles to require fd and put outside the critical section. For an atomic
caller the exclusion token belongs to the caller throughout. -/
def fdEffects (rt outer : Bool) (event : String) : List String :=
  match event with
  | "lock" => (if rt then ["sleep"] else []) ++ effects false outer "lock"
  | "inc" => effects false outer "access"
  | "fd" | "put" => ["sleep"]
  | _ => effects false outer event

theorem fdGuards (rt : Bool) :
    let held := ["spinlock"]
    balanceListK [] (fdEffects rt false "inc") = none ∧
    balanceListK held (fdEffects rt false "inc") = some held ∧
    excludesList held (fdEffects rt false "fd") = false ∧
    excludesList held (fdEffects rt false "put") = false := by
  cases rt <;> decide

def lowerFd (rt outer : Bool) (g : Cfg) : Cfg :=
  { g with actions := g.actions.flatMap fun (b, a) =>
      (fdEffects rt outer a).map fun e => (b, e) }

def fdPrefix (rt : Bool) : List Nat :=
  if rt then [0, 1, 2] else [0, 1, 2, 3, 5]

def FdResult (rt : Bool) (g : Cfg) : Prop :=
  Safe (lowerFd rt false g) [] ∧
  foldExcludes (lowerFd rt true g) (fdPrefix rt) (initial true) = true ∧
  AtomicResult (lowerFd rt true g) (some (fdPrefix rt ++ [if rt then 3 else 7]))

theorem mapFd (rt : Bool) : FdResult rt (mapFdGraph rt) := by
  constructor
  · let inv : Inv := Array.ofFn fun i : Fin 10 =>
      some (if i.val == 4 || i.val == 5 then ["spinlock"] else [])
    apply sound _ _ inv (by cases rt <;> decide)
    cases rt <;> decide
  · let g := lowerFd rt true (mapFdGraph rt)
    let path := fdPrefix rt ++ [if rt then 3 else 7]
    have walk : WalkFrom g g.entry path := by
      cases rt <;> repeat' first | exact .here _ | refine .step (by decide) ?_
    have bad : foldExcludes g path (initial true) = false := by cases rt <;> decide
    refine ⟨by cases rt <;> decide, walk, bad, ?_⟩
    rintro ⟨inv, h⟩
    exact Bool.false_ne_true (bad.symm.trans (sound g _ inv (by cases rt <;> decide) h _ walk).2.1)

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in [``access_requires_lock, ``sound, ``safe, ``bypass, ``atomicResult,
            ``fdGuards, ``mapFd] do
    unless Klean.constantOk env c do throwError "AxiomGate failed on {c}"

end LinuxIdr
