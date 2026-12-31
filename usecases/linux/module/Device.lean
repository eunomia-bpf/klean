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
  alloc : Route
  release : Route
  find : Route
  deriving DecidableEq

def reviewed : Protocol := {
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

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``aligned, ``recovered, ``tests, ``splice, ``released, ``wrong_count,
                ``wrapped_boundary, ``reversed_count, ``allocated]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} device statements)"

end Device
