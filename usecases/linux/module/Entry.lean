import Rundown

/-! Registration and removal of the snapshot leaf in fs/proc/generic.c.
    The projection checks the field accesses and the operands of the
    calls and return phis. The tree search may take any number of steps. -/
namespace Entry
open Klean.Flow

structure Route where
  graph : Cfg
  yes : List (Nat × Nat)
  deriving DecidableEq

def register : Route := {
  graph := {
    n := 60, entry := 0
    edges := [(0,1),(0,58),(1,2),(1,39),(2,3),(2,34),(3,4),(3,5),(4,5),(5,6),
      (5,7),(6,9),(7,8),(7,10),(8,9),(9,10),(10,11),(10,13),(11,12),(11,57),
      (12,14),(12,57),(13,14),(13,15),(14,15),(15,16),(15,17),(16,17),(17,18),
      (17,19),(18,19),(19,20),(19,21),(20,21),(21,22),(21,24),(22,23),(22,24),
      (23,24),(24,25),(24,28),(25,26),(25,57),(26,27),(26,28),(27,28),(28,29),
      (28,32),(29,30),(29,57),(30,31),(30,57),(31,34),(32,33),(32,57),(33,34),
      (33,57),(34,35),(34,39),(35,36),(35,37),(36,37),(36,39),(37,38),(37,57),
      (38,39),(39,40),(39,44),(40,41),(40,57),(41,42),(41,43),(42,43),(43,44),
      (44,45),(44,53),(45,49),(46,47),(46,48),(47,48),(48,49),(48,52),(49,47),
      (49,50),(50,48),(50,51),(51,46),(51,55),(52,53),(53,54),(53,56),(54,56),
      (55,57),(56,59),(57,58),(58,59)]
    actions := [(1,"inum"),(14,"seek"),(31,"ioctl"),(37,"auxAlloc"),(40,"auxAlloc"),
      (44,"lock"),(53,"insert"),
      (55,"unlock"),(56,"unlock"),(56,"entry"),(57,"freeInum"),(58,"free"),(58,"null"),
      (59,"ret")] }
  yes := [(1,39),(2,34),(3,5),(5,7),(7,10),(10,13),(13,15),(15,17),(17,19),
          (19,21),(21,24),(24,28),(28,32),(29,57),(30,57),(34,35),(35,36),(36,37),
          (39,44),(44,53),(46,47),(48,52),(49,47),(50,48),(51,55),(53,54)] }

def remove : Route := {
  graph := {
    n := 19, entry := 0
    edges := [(0,1),(0,2),(1,18),(2,3),(2,4),(3,18),(4,5),(4,6),(5,6),(6,7),
      (7,8),(7,15),(8,8),(8,9),(9,10),(9,15),(10,11),(10,12),(11,18),(12,13),
      (12,14),(13,14),(14,7),(15,16),(15,17),(16,14),(17,18)]
    actions := [(1,"unlock"),(3,"unlock"),(4,"erase"),(11,"unlock"),(12,"erase"),
      (15,"unlock"),(15,"rundown"),(16,"put"),(16,"lock"),(17,"put"),(18,"ret")] }
  yes := [(0,1),(2,4),(4,5),(7,15),(15,17)] }

structure Layout where
  inherited : BitVec 16
  seek : BitVec 16
  ioctl : BitVec 16
  dispatch : BitVec 16
  permanent : BitVec 16
  emptyTests : List Nat
  deriving DecidableEq

def bits : Layout := ⟨128, 8, 4096, 4096, 1, [3,5,7,15,17,19,21,24]⟩
def initial (m : Layout) (force : Bool) := if force then m.inherited else 0
def flags (m : Layout) (force : Bool) := initial m force ||| m.seek ||| m.ioctl

theorem dispatch_enabled (force : Bool) :
    flags bits force &&& bits.dispatch ≠ 0 ∧ flags bits force &&& bits.permanent = 0 := by
  cases force <;> decide

/-- A regular file with zero proc_flags, non-null lseek, ioctl and table,
    count one, and no other methods. Leave allocation and search unconstrained. -/
def setup (m : Layout) (force : Bool) (b : Nat) : Option Bool :=
  let base := initial m force
  let f := flags m force
  match b with
  | 1 | 53 => some false
  | 2 => some (base &&& 4 != 0)
  | 3 | 5 | 7 | 13 | 15 | 17 | 19 | 21 | 24 | 28 | 29 | 30 => some (m.emptyTests.contains b)
  | 10 => some (base &&& 48 == 0)
  | 34 => some (f &&& 4 == 0)
  | 35 => some (f &&& 8192 == 0)
  | 36 => some (decide (16383 < f) && (f &&& 1 == 0))
  | 39 => some (f &&& 48 == 0)
  | _ => none

/-- A linked node, no intervening removal or child insertion. The first
    loop phi supplies root, so the comparison after rundown is reflexive. -/
def leaf (m : Layout) (force : Bool) (b : Nat) : Option Bool :=
  match b with
  | 0 | 4 => some false
  | 2 => some (flags m force &&& m.permanent == 0)
  | 7 | 15 => some true
  | _ => none

abbrev Trace := List String
abbrev Guard := Nat → Option Bool

def enabled (r : Route) (g : Guard) (b d : Nat) : Bool :=
  match g b with
  | none => true
  | some test => r.yes.contains (b,d) == test

/-- Execute a finite list of successors. The trace is at block entry. -/
def run (r : Route) (g : Guard) (b : Nat) (t : Trace) : List Nat → Option (Nat × Trace)
  | [] => some (b,t)
  | d :: ds =>
    if (b,d) ∈ r.graph.edges ∧ enabled r g b d then
      run r g d (t ++ actionsAt r.graph b) ds
    else none

def Closed (r : Route) (g : Guard) (inv : Nat → List Trace) : Prop :=
  ∀ e ∈ r.graph.edges, ∀ t ∈ inv e.1, enabled r g e.1 e.2 = true →
    t ++ actionsAt r.graph e.1 ∈ inv e.2

theorem invariant {r g inv} (ok : Closed r g inv) {b t ds last result}
    (start : t ∈ inv b) (path : run r g b t ds = some (last,result)) : result ∈ inv last := by
  induction ds generalizing b t with
  | nil => simp only [run, Option.some.injEq, Prod.mk.injEq] at path
           obtain ⟨rfl,rfl⟩ := path
           exact start
  | cons d ds ih =>
    rw [run] at path
    split at path
    · rename_i step
      exact ih (ok (b,d) step.1 t start step.2) path
    · contradiction

def ready : Trace := ["inum","seek","ioctl"]
def published : Trace := ready ++ ["lock","insert","unlock","entry"]
def duplicate : Trace := ready ++ ["lock","unlock","freeInum","free","null"]
def failed : Trace := ["free","null"]

def registering (b : Nat) : List Trace :=
  match b with
  | 0 | 1 => [[]]
  | 2 | 3 | 5 | 7 | 10 | 13 | 14 => [["inum"]]
  | 15 | 17 | 19 | 21 | 24 | 28 | 29 | 30 | 31 => [["inum","seek"]]
  | 34 | 35 | 36 | 39 | 44 => [ready]
  | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 55 => [ready ++ ["lock"]]
  | 56 => [ready ++ ["lock","insert"]]
  | 57 => [ready ++ ["lock","unlock"]]
  | 58 => [[], ready ++ ["lock","unlock","freeInum"]]
  | 59 => [published, duplicate, failed]
  | _ => []

def removed : Trace := ["erase","unlock","rundown","put"]
def removing (b : Nat) : List Trace :=
  match b with
  | 0 | 2 | 4 => [[]]
  | 6 | 7 | 15 => [["erase"]]
  | 17 => [["erase","unlock","rundown"]]
  | 18 => [removed]
  | _ => []

set_option maxHeartbeats 1800000 in
theorem registration_closed (force : Bool) : Closed register (setup bits force) registering := by
  unfold Closed
  cases force <;> decide

theorem removal_closed (force : Bool) : Closed remove (leaf bits force) removing := by
  unfold Closed
  cases force <;> decide

theorem registered {force ds t} (path : run register (setup bits force) 0 [] ds = some (59,t)) :
    t = published ∨ t = duplicate ∨ t = failed := by
  have h := invariant (registration_closed force) (by decide) path
  simpa [registering] using h

/-- Only require a completed counter walk if the caller executed rundown.
    A bypass of the call would leave the outstanding count unconstrained. -/
def Returned (p : Rundown.Protocol) (t : Trace) (n : Nat) : Prop :=
  "rundown" ∈ t → ∃ b w, Rundown.Reach p b w n ∧ isExit p.graph b = true

theorem drained {force ds t n} (path : run remove (leaf bits force) 0 [] ds = some (18,t))
    (done : Returned Rundown.reviewed t n) : t = removed ∧ n = 0 := by
  have eq : t = removed := by
    simpa [removing] using invariant (removal_closed force) (by decide) path
  obtain ⟨_, _, walk, exit⟩ := done (by rw [eq]; decide)
  exact ⟨eq, (Rundown.returned walk exit).1⟩

def search := [1,2,3,5,7,10,13,14,15,17,19,21,24,28,29,30,31,34,35,36,39,44]

theorem examples :
    run register (setup bits false) 0 [] (search ++ [53,56,59]) = some (59,published) ∧
    run register (setup bits true) 0 [] (search ++ [45,49,50,51,55,57,58,59]) =
      some (59,duplicate) ∧
    run register (setup bits true) 0 [] [58,59] = some (59,failed) ∧
    run remove (leaf bits false) 0 [] [2,4,6,7,15,17,18] = some (18,removed) ∧
    Returned Rundown.reviewed removed 0 := by
  exact ⟨by decide, by decide, by decide, by decide,
    fun _ => ⟨_, _, Rundown.contended, by decide⟩⟩

theorem reversed_empty :
    run {remove with yes := remove.yes.set 0 (0,2)} (leaf bits false) 0 [] [1,18] =
      some (18,["unlock"]) ∧ Returned Rundown.reviewed ["unlock"] 1 := by
  exact ⟨by decide, fun h => absurd h (by decide)⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``dispatch_enabled, ``invariant, ``registration_closed, ``removal_closed,
    ``registered, ``drained, ``examples, ``reversed_empty]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} entry statements)"

end Entry
