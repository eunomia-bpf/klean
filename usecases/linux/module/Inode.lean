import Reclaim

/-! A successful lookup acquires a reference under the tree lock. Allocation
    failure consumes it immediately. A regular inode keeps it until destruction,
    independently of whether the procfs leaf is still linked. -/
namespace Inode
open Entry Klean.Flow Rundown

structure Protocol where
  find : Route
  install : Route
  destroy : Route
  delta : Int
  regular : Nat
  deriving DecidableEq

def reviewed : Protocol := {
  find := {
    graph := {
      n := 12, entry := 0
      edges := [(0,1),(0,10),(1,2),(1,3),(2,3),(2,4),(3,4),(4,5),(4,11),
                (5,6),(5,7),(6,11),(7,8),(7,9),(8,11),(9,11),(10,11)]
      actions := [(0,"readLock"),(0,"find"),(1,"get"),(3,"warn"),(4,"readUnlock"),
                  (4,"getInode"),(6,"splice"),(8,"splice"),(9,"splice"),
                  (10,"readUnlock"),(11,"ret")] }
    yes := [(0,10),(1,3),(2,4),(4,11)] }
  install := {
    graph := {
      n := 19, entry := 0
      edges := [(0,1),(0,2),(1,18),(2,3),(2,5),(3,4),(3,6),(4,18),(5,6),(5,7),
                (6,7),(7,8),(7,9),(8,9),(9,10),(9,11),(10,11),(11,12),(11,15),
                (11,16),(11,17),(12,13),(12,14),(13,18),(14,18),(15,18),(16,18)]
      actions := [(0,"newInode"),(1,"put"),(2,"save"),(6,"mode"),(14,"fops"),(18,"ret")] }
    yes := [(0,1),(2,3),(5,7),(12,14)] }
  destroy := {
    graph := {
      n := 5, entry := 0
      edges := [(0,1),(0,2),(1,2),(2,3),(2,4),(3,4)]
      actions := [(3,"put"),(4,"cache"),(4,"ret")] }
    yes := [(2,4)] }
  delta := 1, regular := 12 }

/-- The inlined refcount check tests the sign of (old + 1) | old. -/
def signOK (p : Protocol) (w : Int) : Bool :=
  let old := BitVec.ofInt 32 w
  decide (-1 < ((old + BitVec.ofInt 32 p.delta) ||| old).toInt)

theorem increment {w : Int} (lo : 0 < w) (hi : w + 1 < 2147483648) :
    signOK reviewed w = true ∧ add32 w reviewed.delta = w + 1 := by
  have next : add32 w 1 = w + 1 := add_exact (by omega) hi
  have old := BitVec.toInt_ofInt_eq_self (w := 32) (n := w)
    (by decide) (by omega) (by omega)
  refine ⟨?_, next⟩
  unfold add32 at next
  have h : ((BitVec.ofInt 32 w + BitVec.ofInt 32 1) ||| BitVec.ofInt 32 w).msb = false := by
    rw [BitVec.msb_or, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, next, old]
    simp [show ¬ w + 1 < 0 by omega, show ¬ w < 0 by omega]
  have := BitVec.toInt_nonneg_of_msb_false h
  change decide (-1 < ((BitVec.ofInt 32 w + BitVec.ofInt 32 1) ||| BitVec.ofInt 32 w).toInt) = true
  exact decide_eq_true (by omega)

def lookup (hit zero ok allocated : Bool) : Guard
  | 0 => some (!hit)
  | 1 => some zero
  | 2 => some ok
  | 4 => some (!allocated)
  | _ => none

def locked : Trace := ["readLock","find"]
def miss := locked ++ ["readUnlock"]
def acquired := locked ++ ["get","readUnlock","getInode"]
def result (allocated : Bool) := if allocated then acquired ++ ["splice"] else acquired

def finding (hit allocated : Bool) : Nat → List Trace
  | 0 => [[]]
  | 1 => if hit then [locked] else []
  | 2 | 4 => if hit then [locked ++ ["get"]] else []
  | 5 | 6 | 7 | 8 | 9 => if hit && allocated then [acquired] else []
  | 10 => if hit then [] else [locked]
  | 11 => [if hit then result allocated else miss]
  | _ => []

theorem missed {zero ok allocated ds t}
    (path : run reviewed.find (lookup false zero ok allocated) 0 [] ds = some (11,t)) :
    t = miss := by
  have closed : Closed reviewed.find (lookup false zero ok allocated) (finding false allocated) := by
    unfold Closed
    cases zero <;> cases ok <;> cases allocated <;> decide
  simpa [finding] using invariant closed (by simp [finding]) path

/-- A live tree reference and room for one more reference exclude both
    saturation branches. The read lock is gone before the inode allocation. -/
theorem found {w n prior allocated ds t}
    (live : Reclaim.History Reclaim.reviewed w (n+1) prior) (room : n+2 < 2147483648)
    (path : run reviewed.find (lookup true (w == 0) (signOK reviewed w) allocated)
      0 [] ds = some (11,t)) :
    t = result allocated ∧ Reclaim.History Reclaim.reviewed (add32 w reviewed.delta) (n+2) prior := by
  have eq := (Reclaim.lifetime live).2.1
  have step := increment (w := w) (by omega) (by omega)
  rw [show (w == 0) = false by simp [show w ≠ 0 by omega], step.1] at path
  have closed : Closed reviewed.find (lookup true false true allocated) (finding true allocated) := by
    unfold Closed
    cases allocated <;> decide
  exact ⟨by simpa [finding] using invariant closed (by simp [finding]) path, .get live room⟩

/-- Keep all switch successors, enabling only the extracted S_IFREG case.
    The creation guard establishes a nonzero mode with those high bits. -/
def regularFile (p : Protocol) : Route :=
  { p.install with yes := (11,p.regular) :: p.install.yes }

def building (m : Layout) (force allocated : Bool) : Guard
  | 0 => some (!allocated)
  | 2 | 5 => some false
  | 11 => some true
  | 12 => some (flags m force &&& 4 == 0)
  | _ => none

def bound : Trace := ["newInode","save","mode","fops"]
def failed : Trace := ["newInode","put"]

def installing (allocated : Bool) : Nat → List Trace
  | 0 => [[]]
  | 1 => if allocated then [] else [["newInode"]]
  | 2 => if allocated then [["newInode"]] else []
  | 5 | 6 => if allocated then [["newInode","save"]] else []
  | 7 | 8 | 9 | 10 | 11 | 12 | 14 => if allocated then [["newInode","save","mode"]] else []
  | 18 => [if allocated then bound else failed]
  | _ => []

theorem installed {force allocated ds t}
    (path : run (regularFile reviewed) (building bits force allocated) 0 [] ds = some (18,t)) :
    t = if allocated then bound else failed := by
  have closed : Closed (regularFile reviewed) (building bits force allocated) (installing allocated) := by
    unfold Closed
    cases force <;> cases allocated <;> decide
  simpa [installing] using invariant closed (by simp [installing]) path

def destroying (saved : Bool) : Guard
  | 2 => some (!saved)
  | _ => none

def freeing (saved : Bool) : Nat → List Trace
  | 0 | 1 | 2 => [[]]
  | 3 => if saved then [[]] else []
  | 4 => [if saved then ["put"] else []]
  | _ => []

theorem destroyed {saved ds t}
    (path : run reviewed.destroy (destroying saved) 0 [] ds = some (4,t)) :
    t ++ actionsAt reviewed.destroy.graph 4 =
      if saved then ["put","cache","ret"] else ["cache","ret"] := by
  have closed : Closed reviewed.destroy (destroying saved) (freeing saved) := by
    unfold Closed
    cases saved <;> decide
  have eq : t = if saved then ["put"] else [] := by
    simpa [freeing] using invariant closed (by simp [freeing]) path
  rw [eq]
  cases saved <;> decide

theorem examples :
    run reviewed.find (lookup true false (signOK reviewed 1) true) 0 [] [1,2,4,5,7,9,11] =
      some (11,result true) ∧
    run (regularFile reviewed) (building bits false true) 0 [] [2,5,6,7,9,11,12,14,18] =
      some (18,bound) ∧
    run reviewed.find (lookup true false (signOK reviewed 1) false) 0 [] [1,2,4,11] =
      some (11,result false) ∧
    run (regularFile reviewed) (building bits true false) 0 [] [1,18] = some (18,failed) ∧
    run reviewed.destroy (destroying true) 0 [] [2,3,4] = some (4,["put"]) := by decide

theorem reversed_null :
    run {reviewed.destroy with yes := [(2,3)]} (destroying true) 0 [] [2,4] =
      some (4,[]) := by decide

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``increment, ``missed, ``found, ``installed, ``destroyed, ``examples, ``reversed_null]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} inode statements)"

end Inode
