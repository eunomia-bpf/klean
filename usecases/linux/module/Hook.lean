import Entry
import Snapshot

/-! Blocking reboot notifications after boot. The first head test can race
    with unregistration. Only the second load supplies the traversal. -/
namespace Hook
open Entry Klean.Flow

structure Protocol where
  add : Route
  drop : Route
  read : Route
  deriving DecidableEq

def reviewed : Protocol := {
  add := {
    graph := {
      n := 11, entry := 0
      edges := [(0,1),(0,2),(1,10),(2,3),(2,8),(3,4),(4,5),(4,9),(5,6),(5,8),
                (6,7),(6,9),(7,4),(7,8),(8,9),(9,10)]
      actions := [(2,"write"),(8,"saveNext"),(8,"publish"),(9,"unlock")] }
    yes := [(0,1),(2,8),(4,9),(6,9),(7,8)] }
  drop := {
    graph := {
      n := 15, entry := 0
      edges := [(0,1),(0,7),(1,2),(1,14),(2,3),(2,6),(3,4),(3,14),(4,3),(4,5),
                (5,6),(6,14),(7,8),(7,13),(8,9),(8,12),(9,10),(9,13),(10,9),
                (10,11),(11,12),(12,13),(13,14)]
      actions := [(7,"write"),(12,"unlink"),(13,"unlock")] }
    yes := [(0,1),(7,13),(8,12),(9,13),(10,11)] }
  read := {
    graph := {
      n := 6, entry := 0
      edges := [(0,1),(0,5),(1,3),(1,4),(2,3),(2,4),(3,2),(3,4),(4,5)]
      actions := [(0,"peek"),(1,"acq:read"),(1,"reload"),(3,"invoke"),(4,"rel:read"),(5,"ret")] }
    yes := [(0,5),(1,4)] } }

/-- Exclude SYSTEM_BOOTING, an existing copy of this node and the
    unique-priority option. Leave priority ordering unconstrained. -/
def fresh : Guard
  | 0 | 4 | 6 => some false
  | _ => none

def published : Trace := ["write","saveNext","publish","unlock"]
def removed : Trace := ["write","unlink","unlock"]

def adding : Nat → List Trace
  | 0 | 2 => [[]]
  | 3 | 4 | 5 | 6 | 7 | 8 => [["write"]]
  | 9 => [["write","saveNext","publish"]]
  | 10 => [published]
  | _ => []

theorem registered {ds t} (path : run reviewed.add fresh 0 [] ds = some (10,t)) :
    t = published := by
  have closed : Closed reviewed.add fresh adding := by
    unfold Closed
    decide
  simpa [adding] using invariant closed (by simp [adding]) path

/-- Distance to the unique linked node determines the comparisons.
    Blocks 7 and 9 see non-null pointers until the match. Block 8 tests
    the head. Block 10 tests each subsequent node. -/
def compareNode (same : Bool) : Guard
  | 0 | 7 | 9 => some false
  | 8 | 10 => some same
  | _ => none

def tailSearch (p : Protocol) : Nat → Option (Nat × Trace)
  | 0 => run p.drop (compareNode true) 9 ["write"] [10,11,12,13,14]
  | n+1 => if run p.drop (compareNode false) 9 ["write"] [10,9] = some (9,["write"])
           then tailSearch p n else none

def search (p : Protocol) : Nat → Option (Nat × Trace)
  | 0 => run p.drop (compareNode true) 0 [] [7,8,12,13,14]
  | n+1 => if run p.drop (compareNode false) 0 [] [7,8,9] = some (9,["write"])
           then tailSearch p n else none

theorem unlinked (ahead : Nat) : search reviewed ahead = some (14,removed) := by
  cases ahead with
  | zero => decide
  | succ n =>
    rw [search, ite_eq_left (by decide)]
    induction n with
    | zero => decide
    | succ n ih => rw [tailSearch, ite_eq_left (by decide), ih]

def readers : Inv :=
  #[some [],some [],some ["read"],some ["read"],some ["read"],some []]

theorem locked : checkInv reviewed.read.graph readers = true := by decide

theorem during_call {bs} (walk : WalkFrom reviewed.read.graph 0 bs)
    (call : bs.getLast! = 3) :
    foldEffects reviewed.read.graph bs.dropLast [] = some ["read"] := by
  rw [Snapshot.before_last locked walk (by decide) (by decide), call]
  decide

/-- A stale successful peek may survive until after the writer returns.
    In that case a fresh head load under the read lock is essential. -/
def visible (p : Protocol) (linked : Bool) :=
  if "reload" ∈ actionsAt p.read.graph 1 then linked else true

/-- Count idle readers separately from readers in this callback. The write
    semaphore excludes both. An unlocked peek grants no reference, so a
    delayed reader may acquire even after the splice and must reload. -/
inductive Reach (p : Protocol) : Bool → Nat → Nat → Prop where
  | start {ds} : run p.add fresh 0 [] ds = some (10,published) → Reach p true 0 0
  | enter {linked n active} : Reach p linked n active → Reach p linked (n+1) active
  | invoke {linked n active bs} : Reach p linked (n+1) active →
      WalkFrom p.read.graph 0 bs → bs.getLast! = 3 →
      visible p linked = true → Reach p linked n (active+1)
  | finish {linked n active} : Reach p linked n (active+1) → Reach p linked (n+1) active
  | leave {linked n active} : Reach p linked (n+1) active → Reach p linked n active
  | splice {ahead} : Reach p true 0 0 → search p ahead = some (14,removed) →
      Reach p false 0 0

theorem drained {linked n active} (r : Reach reviewed linked n active) :
    linked = false → active = 0 := by
  have reload : "reload" ∈ actionsAt reviewed.read.graph 1 := by decide
  induction r <;> simp_all [visible]

theorem stale_peek : Reach reviewed false 1 0 := by
  have registeredHead : Reach reviewed true 0 0 := .start (ds := [2,8,9,10]) (by decide)
  have call : Reach reviewed true 0 1 := .invoke (.enter registeredHead)
    (bs := [0,1,3]) (.step (by decide) (.step (by decide) (.here _))) rfl (by decide)
  exact .enter (.splice (.leave (.finish call)) (unlinked 0))

theorem stale_call :
    let bad := {reviewed with read := {reviewed.read with graph :=
      {reviewed.read.graph with actions := reviewed.read.graph.actions.erase (1,"reload")}}}
    Reach bad false 0 1 := by
  intro bad
  have init : Reach bad true 0 0 := .start (ds := [2,8,9,10]) (by decide)
  have stale : Reach bad false 1 0 := .enter (.splice init (ahead := 0) (by decide))
  exact .invoke stale (bs := [0,1,3]) (.step (by decide) (.step (by decide) (.here _)))
    rfl (by decide)

theorem reversed_test :
    search {reviewed with drop := {reviewed.drop with
      yes := [(0,1),(7,13),(8,9),(9,13),(10,11)]}} 0 = none := by decide

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``registered, ``unlinked, ``locked, ``during_call, ``drained, ``stale_peek,
                ``stale_call, ``reversed_test]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} notifier statements)"

end Hook
