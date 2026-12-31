import Entry

/-! The snapshot reserves one minor at zero. Follow the 32-bit dev_t
    through the two exported wrappers and the locked bucket traversal. -/
namespace Device
open Entry Klean.Flow

abbrev Word := BitVec 32

structure Key where
  major : Word
  first : Word
  count : Word
  deriving DecidableEq

structure Node where
  addr : Nat
  key : Key
  deriving DecidableEq

structure Protocol where
  reserve : Route
  alloc : Route
  release : Route
  find : Route
  deriving DecidableEq

def reviewed : Protocol := {
  reserve := {
    graph := {
      n := 26, entry := 0
      edges := [(0,1),(0,2),(1,25),(2,3),(2,4),(3,25),(4,5),(4,25),(5,6),(5,14),
                (6,7),(6,12),(7,6),(7,8),(8,9),(9,10),(9,12),(10,9),(10,11),(11,8),
                (11,13),(12,13),(12,14),(13,23),(14,15),(14,20),(15,16),(15,19),
                (16,17),(16,20),(17,18),(17,19),(18,20),(18,23),(19,15),(19,20),
                (20,21),(20,22),(21,23),(22,23),(23,24),(23,25),(24,25)]
      actions := [(5,"alloc"),(5,"lock"),(20,"init"),(21,"saveNext"),(21,"publish"),
                  (22,"saveNext"),(22,"publish"),(23,"unlock"),(24,"free")] }
    yes := [(0,1),(2,3),(4,25),(5,6),(6,12),(7,6),(9,12),(10,11),(11,8),(12,13),
            (14,20),(15,19),(16,20),(17,18),(18,23),(19,20),(20,21),(23,25)] }
  alloc := {
    graph := {
      n := 4, entry := 0, edges := [(0,1),(0,2),(1,3),(2,3)]
      actions := [(0,"register"),(1,"errno"),(2,"save")] }
    yes := [(0,1)] }
  release := {
    graph := {
      n := 3, entry := 0, edges := [(0,1),(0,2),(1,1),(1,2)]
      actions := [(1,"unregister"),(1,"free")] }
    yes := [(0,1),(1,1)] }
  find := {
    graph := {
      n := 7, entry := 0
      edges := [(0,1),(0,6),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(4,1),(4,6),(5,6)]
      actions := [(0,"lock"),(5,"splice"),(6,"unlock")] }
    yes := [(0,6),(1,2),(2,3),(3,5),(4,6)] } }

def number (m : Word) : Word := (m <<< 20) ||| 0#32
def boundary (n : Word) : Word := (n &&& 0xfff00000) + 1048576

/-- Check the initial unsigned range test, umin and strict back edge.
    A second iteration would invalidate this single-minor certificate. -/
def single (p : Protocol) (n count : Word) : Option Key :=
  let stop := count + n
  let top := boundary n
  let guards : Guard := fun b => some (if b == 0 then decide (stop > n) else decide (top < stop))
  if run p.release guards 0 [] [1,2] = some (2,["unregister","free"]) then
    some ⟨n >>> 20, n &&& 1048575, (if top < stop then top else stop) - n⟩
  else none

theorem aligned (m : Word) :
    number m &&& 0xfff00000 = number m ∧ number m &&& 1048575 = 0 := by
  have high : number m &&& 0xfff00000 = number m := by
    simp only [number, BitVec.or_zero]
    rw [BitVec.and_comm]
    exact BitVec.allOnes_shiftLeft_and_shiftLeft (x := m) (n := 20)
  refine ⟨high, ?_⟩
  rw [← high, BitVec.and_assoc]
  change number m &&& 0 = 0
  exact BitVec.and_zero

theorem recovered {m : Word} (limit : m.toNat ≤ 511) :
    single reviewed (number m) 1 = some ⟨m,0,1⟩ := by
  have size : (number m).toNat = m.toNat * 1048576 := by
    simp only [number, BitVec.or_zero, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have major : number m >>> 20 = m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, size, Nat.shiftRight_eq_div_pow]
    omega
  have enter : 1 + number m > number m := by
    rw [gt_iff_lt, BitVec.lt_def, BitVec.toNat_add, size, show (1 : Word).toNat = 1 from rfl]
    omega
  have last : 1 + number m ≤ boundary (number m) := by
    rw [boundary, (aligned m).1, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_add, size,
      show (1 : Word).toNat = 1 from rfl, show (1048576 : Word).toNat = 1048576 from rfl]
    omega
  have noRetry : ¬ boundary (number m) < 1 + number m := by
    rw [BitVec.lt_def]
    exact Nat.not_lt_of_ge last
  unfold single
  simp only [decide_eq_true enter, decide_eq_false noRetry, major,
    (aligned m).2, ite_eq_right noRetry, BitVec.add_sub_cancel]
  rfl

/-- Short-circuit tests in __unregister_chrdev_region. A skip must
    reach another non-null node. A hit must splice before unlock. -/
def step (p : Protocol) (major first count : Bool) : Option Bool :=
  let guard : Guard
    | 1 => some major
    | 2 => some first
    | 3 => some count
    | _ => some false
  let ds := if !major then [4,1] else if !first then [2,4,1] else
            if !count then [2,3,4,1] else [2,3,5,6]
  match run p.find guard 1 ["lock"] ds with
  | some (6,t) => if t ++ actionsAt p.find.graph 6 = ["lock","splice","unlock"]
                  then some true else none
  | some (1,["lock"]) => some false
  | _ => none

def compareKey (p : Protocol) (x y : Key) :=
  step p (decide (x.major = y.major)) (decide (x.first = y.first)) (decide (x.count = y.count))

theorem tests (x y : Key) : compareKey reviewed x y = some (decide (x = y)) := by
  have check : ∀ a b c : Bool, step reviewed a b c = some (a && b && c) := by decide
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp [compareKey, check, Bool.and_assoc]

/-- Return the node passed to kfree and the remaining bucket. A null
    link before the match fails the certificate. -/
def scan (p : Protocol) (key : Key) : List Node → Option (Node × List Node)
  | [] => none
  | n :: ns => do
    if ← compareKey p n.key key then return (n,ns)
    let (found, rest) ← scan p key ns
    return (found,n :: rest)

theorem splice (n : Node) (before after : List Node)
    (fresh : ∀ a ∈ before, a.key ≠ n.key) :
    scan reviewed n.key (before ++ n :: after) = some (n,before ++ after) := by
  induction before with
  | nil => simp [scan, tests]
  | cons a rest ih =>
    have skip := fresh a (by simp)
    have tail := ih (fun b hb => fresh b (by simp [hb]))
    simp [scan, tests, skip, tail]

def release (p : Protocol) (n : Word) (buckets : Nat → List Node) :=
  do
    let k ← single p n 1
    if run p.find (fun _ => some false) 0 [] [1] = some (1,["lock"]) then
      scan p k (buckets (k.major.toNat % 255))
    else none

theorem released {m : Word} (limit : m.toNat ≤ 511) (addr : Nat)
    (before after : List Node) (buckets : Nat → List Node)
    (linked : buckets (m.toNat % 255) = before ++ ⟨addr,⟨m,0,1⟩⟩ :: after)
    (unique : ∀ a ∈ before, a.key ≠ ⟨m,0,1⟩) :
    release reviewed (number m) buckets = some (⟨addr,⟨m,0,1⟩⟩,before ++ after) := by
  unfold release
  rw [recovered limit]
  change scan reviewed ⟨m,0,1⟩ (buckets (m.toNat % 255)) = _
  rw [linked]
  exact splice ⟨addr,⟨m,0,1⟩⟩ before after unique

theorem wrong_count :
    scan reviewed ⟨254,0,2⟩ [⟨1,⟨254,0,1⟩⟩] = none := by decide

theorem wrapped_boundary : single reviewed (number 4095) 1 = none := by decide

theorem reversed_count :
    let bad := { reviewed with find := { reviewed.find with
      yes := [(0,6),(1,2),(2,3),(3,4),(4,6)] } }
    scan bad ⟨254,0,1⟩ [⟨1,⟨254,0,1⟩⟩] = none := by decide

def allocating (err : Bool) : Nat → List Trace
  | 0 => [[]]
  | 1 => if err then [["register"]] else []
  | 2 => if err then [] else [["register"]]
  | 3 => [["register", if err then "errno" else "save"]]
  | _ => []

theorem allocated {err ds t}
    (path : run reviewed.alloc (fun _ => some err) 0 [] ds = some (3,t)) :
    t = ["register", if err then "errno" else "save"] := by
  have closed : Closed reviewed.alloc (fun _ => some err) (allocating err) := by
    unfold Closed
    cases err <;> decide
  simpa [allocating] using invariant closed (by simp [allocating]) path

/-- The only successful incoming edges to cleanup are 21 and 22.
    Their cleanup phi supplies null. On the two failure edges it
    supplies the non-null, non-error allocation. -/
def guards (t : Trace) : Guard
  | 0 | 2 | 12 => some false
  | 5 => some true
  | 23 => some (t.contains "publish")
  | _ => none

/-- First search 254 through 234, then 511 through 384. The unsigned
    comparisons use the candidate before the decrement. -/
def advance (b d : Nat) (m : Word) : Option Word :=
  if b = 5 then some 254
  else if b = 7 then
    if 234 < m.toNat then (if d = 6 then some (m - 1) else none)
    else if d = 8 then some 511 else none
  else if b = 11 then
    if 384 < m.toNat then (if d = 8 then some (m - 1) else none)
    else if d = 13 then some m else none
  else some m

theorem bounded {b d} {m k : Word} (limit : m.toNat ≤ 511)
    (h : advance b d m = some k) : k.toNat ≤ 511 := by
  unfold advance at h
  split at h <;> repeat' first | split at h | contradiction
  all_goals
    cases h
    first
    | exact limit
    | decide
    | rw [BitVec.toNat_sub, show (1 : Word).toNat = 1 from rfl]; omega

def register (r : Route) (b : Nat) (t : Trace) (m : Word) :
    List Nat → Option (Nat × Trace × Word)
  | [] => some (b,t,m)
  | d :: ds =>
    if (b,d) ∈ r.graph.edges ∧ enabled r (guards t) b d then
      match advance b d m with
      | some k => register r d (t ++ actionsAt r.graph b) k ds
      | none => none
    else none

def held : Trace := ["alloc","lock"]
def linked : Trace := held ++ ["init","saveNext","publish"]
def published : Trace := linked ++ ["unlock"]
def failed : Trace := held ++ ["unlock","free"]

def states : Nat → List Trace
  | 0 | 2 | 4 | 5 => [[]]
  | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => [held]
  | 21 | 22 => [held ++ ["init"]]
  | 23 => [held,linked]
  | 24 => [held ++ ["unlock"]]
  | 25 => [[],failed,published]
  | _ => []

theorem preserved {b t ds u} {m k : Word} (start : t ∈ states b) (limit : m.toNat ≤ 511)
    (path : register reviewed.reserve b t m ds = some (25,u,k)) :
    u ∈ states 25 ∧ k.toNat ≤ 511 := by
  have closed : ∀ e ∈ reviewed.reserve.graph.edges, ∀ a ∈ states e.1,
      enabled reviewed.reserve (guards a) e.1 e.2 = true →
      a ++ actionsAt reviewed.reserve.graph e.1 ∈ states e.2 := by decide
  induction ds generalizing b t m with
  | nil =>
    simp only [register, Option.some.injEq, Prod.mk.injEq] at path
    obtain ⟨rfl,rfl,rfl⟩ := path
    exact ⟨start,limit⟩
  | cons d ds ih =>
    rw [register] at path
    split at path
    · rename_i edge
      split at path
      · rename_i next
        exact ih (closed (b,d) edge.1 t start edge.2) (bounded limit next) path
      · contradiction
    · contradiction

theorem registered {ds t m} (path : register reviewed.reserve 0 [] 0 ds = some (25,t,m)) :
    (t = [] ∨ t = failed ∨ t = published) ∧ m.toNat ≤ 511 := by
  simpa [states] using preserved (by simp [states]) (by decide) path

theorem retry :
    register reviewed.reserve 0 [] 0 [2,4,5,6,7,6,12,14,20,21,23,25] =
      some (25,published,253) := by decide

theorem no_memory :
    register reviewed.reserve 0 [] 0 [2,4,25] = some (25,[],0) := by decide

theorem reversed_cleanup :
    let bad := {reviewed.reserve with yes := reviewed.reserve.yes.set 17 (23,24)}
    register reviewed.reserve 11 held 384 [13,23,24,25] = some (25,failed,384) ∧
    register bad 11 held 384 [13,23,25] = some (25,held ++ ["unlock"],384) := by decide

/-- The allocation failure returns -ENOMEM. After taking the lock,
    exhaustion and overlap both return -EBUSY. The wrapper compares the
    unsigned pointer with -4096 and truncates errors to i32. -/
def result (t : Trace) (ptr : BitVec 64) :=
  if t = [] then 0xfffffffffffffff4 else if t = failed then 0xfffffffffffffff0 else ptr

def isError (ptr : BitVec 64) := decide (ptr.toNat > 2^64 - 4096)

theorem outcome {ds t m us u ptr}
    (valid : isError ptr = false)
    (path : register reviewed.reserve 0 [] 0 ds = some (25,t,m))
    (wrap : run reviewed.alloc (fun _ => some (isError (result t ptr))) 0 [] us = some (3,u)) :
    ((t = [] ∨ t = failed) ∧ u = ["register","errno"] ∧ (result t ptr).setWidth 32 ≠ 0) ∨
    (t = published ∧ u = ["register","save"] ∧ m.toNat ≤ 511) := by
  obtain ⟨cases, bound⟩ := registered path
  have action := allocated wrap
  rcases cases with rfl | rfl | rfl
  · exact .inl ⟨.inl rfl, action, by rw [show result [] ptr = 0xfffffffffffffff4 from rfl]; decide⟩
  · exact .inl ⟨.inr rfl, action, by rw [show result failed ptr = 0xfffffffffffffff0 from rfl]; decide⟩
  · have ok : result published ptr = ptr := by
      unfold result
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [ok, valid] at action
    exact .inr ⟨rfl, action, bound⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``aligned, ``recovered, ``tests, ``splice, ``released, ``wrong_count,
                ``wrapped_boundary, ``reversed_count, ``allocated, ``bounded, ``preserved,
                ``registered, ``outcome, ``retry, ``no_memory, ``reversed_cleanup]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} device statements)"

end Device
