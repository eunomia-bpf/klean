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

/-! The name lookup preceding the reference increment. The two loops use
    different integer widths and test the memcmp result in different orders.
    Child offsets and the return phi are checked against the IR by replay. -/
namespace ProcTree
open Entry

def search : Route := {
  graph := {
    n := 9, entry := 0
    edges := [(0,1),(0,8),(1,2),(2,3),(2,6),(3,4),(3,6),(4,5),(4,6),(5,6),
              (5,7),(6,2),(6,8),(7,8)]
    actions := [(4,"compare"),(6,"child"),(7,"entry"),(8,"ret")] }
  yes := [(0,8),(2,6),(3,6),(4,6),(5,7),(6,8)] }

structure Key where
  bytes : List UInt8
  fits : bytes.length < 256
  deriving DecidableEq

def target : Key := ⟨"snapshot".toUTF8.data.toList, by decide⟩
def size (k : Key) := BitVec.ofNat 8 k.bytes.length

theorem lengths (k : Key) :
    (size k).toNat = k.bytes.length ∧ ((size k).setWidth 32).toNat = k.bytes.length ∧
    (size target).toNat = 8 ∧ ((size target).setWidth 64).toNat = 8 := by
  have h := k.fits
  simp only [size, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact ⟨by omega, by omega, by decide, by decide⟩

/-- Unsigned length first, then unsigned bytes in address order. -/
def order (a b : Key) : Ordering :=
  if a.bytes.length < b.bytes.length then .lt
  else if b.bytes.length < a.bytes.length then .gt
  else compare a.bytes b.bytes

theorem same (a b : Key) : order a b = .eq ↔ a = b := by
  constructor
  · unfold order
    split
    · intro h; contradiction
    split
    · intro h; contradiction
    intro h
    have eq := Std.compare_eq_iff_eq.mp h
    cases a; cases b
    simp_all
  · rintro rfl
    simp [order, Std.compare_self]

/-- Edges to the left child (offset 16), right child (offset 8) and
    duplicate or hit. The signs of defined memcmp results suffice. -/
def branch (r : Route) (b d : Nat) (test : Bool) :=
  enabled r (fun _ => some test) b d

def writer (r : Route) (longer shorter : Bool) (sign : Ordering) : Ordering :=
  if branch r 49 47 longer then .lt
  else if branch r 50 48 shorter then .gt
  else if branch r 51 55 (sign == .eq) then .eq
  else if branch r 46 47 (sign == .lt) then .lt else .gt

def reader (r : Route) (longer shorter : Bool) (sign : Ordering) : Ordering :=
  if branch r 2 6 longer then .lt
  else if branch r 3 6 shorter then .gt
  else if branch r 4 6 (sign == .lt) then .lt
  else if branch r 5 7 (sign == .eq) then .eq else .gt

def insertDir (r : Route) (k : Key) :=
  writer r (decide ((size target).toNat < (size k).toNat))
    (decide ((size k).toNat < (size target).toNat)) (compare target.bytes k.bytes)

def lookupDir (r : Route) (k : Key) :=
  reader r (decide (8 < ((size k).setWidth 32).toNat))
    (decide (((size k).setWidth 32).toNat < 8)) (compare target.bytes k.bytes)

theorem directions (k : Key) :
    insertDir register k = order target k ∧ lookupDir search k = order target k := by
  have steps (a b : Bool) (s : Ordering) :
      writer register a b s = (if a then .lt else if b then .gt else s) ∧
      reader search a b s = (if a then .lt else if b then .gt else s) := by
    cases a <;> cases b <;> cases s <;> decide
  obtain ⟨byte, wide, eight, _⟩ := lengths k
  unfold insertDir lookupDir order
  rw [byte, wide, eight, show target.bytes.length = 8 by decide]
  simpa only [decide_eq_true_eq] using steps (decide (8 < k.bytes.length))
    (decide (k.bytes.length < 8)) (compare target.bytes k.bytes)

/-- Replay the path to the child phi, duplicate cleanup or hit. Only
    equal lengths execute memcmp. Each list starts after the current node phi. -/
def segment (longer shorter : Bool) (sign : Ordering) : Prop :=
  let tests : Guard
    | 49 | 2 => some longer
    | 50 | 3 => some shorter
    | 46 | 4 => some (sign == .lt)
    | 51 | 5 => some (sign == .eq)
    | _ => none
  let writePath := if longer then [47,48] else if shorter then [50,48] else
    match sign with
    | .lt => [50,51,46,47,48]
    | .gt => [50,51,46,48]
    | .eq => [50,51,55]
  let readPath := if longer then [6] else if shorter then [3,6] else
    match sign with
    | .lt => [3,4,6]
    | .gt => [3,4,5,6]
    | .eq => [3,4,5,7]
  run register tests 49 [] writePath =
    some (if writer register longer shorter sign == .eq then 55 else 48, []) ∧
  run search tests 2 [] readPath =
    some (if reader search longer shorter sign == .eq then 7 else 6,
          if longer || shorter then [] else ["compare"])

set_option maxHeartbeats 1200000 in
theorem segments (longer shorter : Bool) (sign : Ordering) : segment longer shorter sign := by
  unfold segment
  cases longer <;> cases shorter <;> cases sign <;> decide

/-- Both empty tests distinguish the root from the loop back edge.
    At a null slot the writer links the new node and the reader returns null. -/
theorem slots :
    run register (fun _ => some true) 44 ready [53] = some (53,ready ++ ["lock"]) ∧
    run register (fun b => if b == 44 then some false else none) 44 ready [45,49] =
      some (49,ready ++ ["lock"]) ∧
    run register (fun b => if b == 48 then some true else none) 48 [] [52,53] =
      some (53,[]) ∧
    run register (fun _ => some false) 48 [] [49] = some (49,[]) ∧
    run search (fun _ => some true) 0 [] [8] = some (8,[]) ∧
    run search (fun b => if b == 0 then some false else none) 0 [] [1,2] = some (2,[]) ∧
    run search (fun _ => some true) 6 [] [8] = some (8,["child"]) ∧
    run search (fun _ => some false) 6 [] [2] = some (2,["child"]) ∧
    run search (fun _ => none) 7 [] [8] = some (8,["entry"]) := by decide

inductive Tree where
  | empty
  | node (left : Tree) (key : Key) (ptr : Nat) (right : Tree)
  deriving DecidableEq

/-- Structural membership, independent of either traversal. -/
def Has (q : Key) (p : Nat) : Tree → Prop
  | .empty => False
  | .node l k a r => (q = k ∧ p = a) ∨ Has q p l ∨ Has q p r

def Ordered : Tree → Prop
  | .empty => True
  | .node l k _ r => Ordered l ∧ Ordered r ∧
      (∀ q p, Has q p l → order q k = .lt) ∧ (∀ q p, Has q p r → order q k = .gt)

def find (s : Route) : Tree → Option Nat
  | .empty => none
  | .node l k p r =>
    match lookupDir s k with
    | .lt => find s l
    | .gt => find s r
    | .eq => some p

/-- Before rb_insert_color. A duplicate leaves no new tree. -/
def link (s : Route) (p : Nat) : Tree → Option Tree
  | .empty => some (.node .empty target p .empty)
  | .node l k a r =>
    match insertDir s k with
    | .lt => (link s p l).map fun l' => .node l' k a r
    | .gt => (link s p r).map fun r' => .node l k a r'
    | .eq => none

theorem exact_lookup {t : Tree} (ok : Ordered t) (p : Nat) :
    find search t = some p ↔ Has target p t := by
  induction t with
  | empty => simp [find, Has]
  | node l k a r ihl ihr =>
    obtain ⟨ol, orr, left, right⟩ := ok
    rw [find, (directions k).2, Has, ← same]
    have hl := left target p
    have hr := right target p
    cases h : order target k <;> simp only [ihl ol, ihr orr, Option.some.injEq] <;> grind

/-- The link adds precisely one binding before any rebalancing. -/
theorem contents {t u : Tree} {p} (success : link register p t = some u) (q : Key) (a : Nat) :
    Has q a u ↔ (q = target ∧ a = p) ∨ Has q a t := by
  induction t generalizing u with
  | empty =>
    simp only [link, Option.some.injEq] at success
    subst u
    simp [Has]
  | node l k ptr r ihl ihr =>
    rw [link] at success
    split at success
    · obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp success
      rw [Has, ihl h, Has]
      grind
    · obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp success
      rw [Has, ihr h, Has]
      grind
    · contradiction

theorem ordered_link {t u : Tree} {p} (ok : Ordered t) (success : link register p t = some u) :
    Ordered u := by
  induction t generalizing u with
  | empty =>
    simp only [link, Option.some.injEq] at success
    subst u
    simp [Ordered, Has]
  | node l k ptr r ihl ihr =>
    obtain ⟨ol, orr, left, right⟩ := ok
    rw [link, (directions k).1] at success
    split at success
    · rename_i lt
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp success
      refine ⟨ihl ol h, orr, ?_, right⟩
      intro q a present
      rcases (contents h q a).mp present with ⟨rfl,rfl⟩ | old
      · exact lt
      · exact left q a old
    · rename_i gt
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp success
      refine ⟨ol, ihr orr h, left, ?_⟩
      intro q a present
      rcases (contents h q a).mp present with ⟨rfl,rfl⟩ | old
      · exact gt
      · exact right q a old
    · contradiction

theorem duplicate (t : Tree) (p : Nat) :
    link register p t = none ↔ (find search t).isSome := by
  induction t with
  | empty => simp [link, find]
  | node l k a r ihl ihr =>
    rw [link, find, (directions k).1, (directions k).2]
    cases order target k <;> simp [ihl, ihr]

/-- Rebalancing and intervening updates may change every ancestor. -/
theorem published {t u v : Tree} {p}
    (success : link register p t = some u)
    (kept : Has target p u → Has target p v) (ok : Ordered v) :
    find search t = none ∧ find search v = some p := by
  refine ⟨?_, (exact_lookup ok p).mpr (kept ((contents success target p).mpr (.inl ⟨rfl,rfl⟩)))⟩
  have h := duplicate t p
  rw [success] at h
  cases e : find search t <;> simp_all

def peer : Key := ⟨"snapshou".toUTF8.data.toList, by decide⟩
def earlier : Key := ⟨"snapshos".toUTF8.data.toList, by decide⟩
def short : Key := ⟨"z".toUTF8.data.toList, by decide⟩
def original := Tree.node .empty short 10 (.node .empty peer 20 .empty)
def inserted := Tree.node .empty short 10
  (.node (.node .empty target 30 .empty) peer 20 .empty)

/-- Length takes precedence over byte order. The second step compares
    equal-length strings that differ only in the last byte. -/
theorem examples :
    find search original = none ∧ link register 30 original = some inserted ∧
    find search inserted = some 30 ∧ link register 40 inserted = none := by decide

theorem reversed_tests :
    find {search with yes := search.yes.set 3 (4,5)} inserted = none ∧
    find {search with yes := search.yes.set 4 (5,6)} (.node .empty earlier 40 .empty) = some 40 ∧
    find {search with yes := search.yes.set 4 (5,6)} (.node .empty target 30 .empty) = none := by
  decide

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``lengths, ``same, ``directions, ``segments, ``slots, ``exact_lookup,
    ``contents, ``ordered_link,
    ``duplicate, ``published, ``examples, ``reversed_tests]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} directory statements)"

end ProcTree
