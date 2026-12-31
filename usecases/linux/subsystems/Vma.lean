import Core

/-!
The maps iterator in fs/proc/task_mmu.c. Keep the cleanup state across
seq_operations calls, including the retry that changes the locking protocol.
The operation and guard operands are checked against the IR by vma.py.
-/
namespace Linux.Vma
open Linux.Core Klean.Flow

/-- In IR order, true before false and switch default before cases. -/
structure Routes where
  start : List (List Nat)
  next : List (List Nat)
  lookup : List (List Nat)
  drop : List (List Nat)
  stop : List (List Nat)
  deriving DecidableEq

def reviewed : Routes where
  start := [[18,1],[18,2],[7,3],[7,4],[12,5],[6,4],[7],[10,8],[9,11],[11],[11],
            [18],[13,14,14],[14],[15,16],[18],[17,18],[18],[]]
  next := [[1,2],[4],[3,4],[4],[]]
  lookup := [[1,2],[4],[4,3],[4],[5,11],[6,10],[10,7],[8,9],[9],[1],[13],[14,12],
             [13],[14],[]]
  drop := [[8,1],[4,2],[3,5],[7],[7],[6,7],[7],[8],[]]
  stop := [[10,1],[2,3],[5],[4,5],[5],[8,6],[7,9],[9],[9],[10],[]]

inductive Mode where
  | idle | task | refs | rcu | vma | mmap
  deriving DecidableEq

open Mode

def held : Mode → List String
  | idle => []
  | task => ["task"]
  | refs => ["mm","task"]
  | rcu => ["rcu","mm","task"]
  | vma => ["vma","rcu","mm","task"]
  | mmap => ["rwsem","mm","task"]

/-- Each unlock call has its own continuation. After the stop-side
unlock, the rest of block 3 still has to leave the RCU section. -/
inductive Site where
  | start | next | lookup | dropNext | dropStop | leave | stop
  deriving DecidableEq

open Site
abbrev Node := Site × Nat × Mode

def active := [rcu,vma,mmap]
def entries (s : Site) (bs : List Nat) (ms : List Mode) : List Node :=
  bs.flatMap fun b => ms.map (s,b,·)

def unlockNodes (s : Site) :=
  entries s [0] [rcu,vma] ++ [(s,1,vma)] ++ entries s [2,3,4,5,6,7,8] [rcu]

/-- Block-entry invariants. A missing destination has index nodes.length
and fails the Flow shape check. -/
def nodes : List Node :=
  entries start [0,1,2] [idle] ++ entries start [3,4,5,6,7] [task] ++
  entries start [8,9,10,11] [idle] ++ [(start,12,task)] ++
  entries start [13,14,15,16] [rcu] ++ entries start [17] active ++
  entries start [18] (idle :: active) ++ entries next [0,1,2,3,4] active ++
  entries lookup [0,4,11,12,13,14] active ++ [(lookup,1,mmap)] ++
  entries lookup [2] [rcu,vma] ++ [(lookup,3,rcu)] ++
  entries lookup [5,6,10] [rcu,mmap] ++ [(lookup,7,rcu)] ++
  entries lookup [8,9] [refs] ++ unlockNodes dropNext ++ unlockNodes dropStop ++
  [(leave,3,rcu)] ++ entries stop [0] (idle :: active) ++ entries stop [1] active ++
  [(stop,2,mmap)] ++ entries stop [3] [rcu,vma] ++ entries stop [4,5] [refs] ++
  entries stop [6,7,8,9,10] [idle]

/-- The caller may stop after any result. Only a live iterator can
advance. Shared lookup returns to either caller's post-call branch,
an overapproximation that preserves the current cleanup obligations. -/
def resume (m : Mode) : List Node :=
  (stop,0,m) :: (if m == idle then [] else [(next,0,m)])

def selectEdge (test : Bool) (ds : List Nat) : List Nat :=
  if test then ds.take 1 else ds.drop 1

def successors (r : Routes) (n : Node) : List Node :=
  let (s,b,m) := n
  let follow := fun (ds : List Nat) (k : Mode) => entries s ds [k]
  match s with
  | start =>
    let ds := r.start[b]?.getD []
    match b with
    | 2 => follow ds task
    | 7 => follow ds idle
    | 12 => follow ds rcu
    | 16 => [(lookup,0,m)]
    | 18 => resume m
    | _ => follow ds m
  | next =>
    match b with
    | 2 => [(lookup,0,m)]
    | 4 => resume m
    | _ => follow (r.next[b]?.getD []) m
  | lookup =>
    let ds := r.lookup[b]?.getD []
    match b with
    | 0 | 6 => follow (selectEdge (m == mmap) ds) m
    | 2 => [(dropNext,0,m)]
    | 3 => follow ds vma
    -- A saved pointer is neither null nor an error. Without a saved
    -- pointer outside mmap mode, the lookup returned null or an error.
    | 4 => follow (if m == vma then ds.drop 1 else ds) m
    | 7 => follow ds refs
    | 9 => follow ds mmap
    | 11 => follow (if m == mmap then ds else selectEdge (m == rcu) ds) m
    | 14 => entries start (r.start[16]?.getD []) [m] ++ entries next (r.next[2]?.getD []) [m]
    | _ => follow ds m
  | dropNext | dropStop =>
    let ds := r.drop[b]?.getD []
    match b with
    | 0 => follow (selectEdge (m == rcu) ds) m
    | 1 => follow ds rcu
    | 8 => if s == dropNext then entries lookup (r.lookup[2]?.getD []) [m] else [(leave,3,m)]
    | _ => follow ds m
  | leave => entries stop (r.stop[3]?.getD []) [refs]
  | stop =>
    let ds := r.stop[b]?.getD []
    match b with
    | 0 => follow (selectEdge (m == idle) ds) m
    | 1 => follow (selectEdge (m == mmap) ds) m
    | 2 => follow ds refs
    | 3 => [(dropStop,0,m)]
    | 5 => follow ds idle
    | _ => follow ds m

/-- get_pid_task and mmget_not_zero have unique success successors.
lock_next_vma returns with RCU held. Only its valid result acquires a
VMA read reference. The decrement in unlock_ctx_vma consumes it. -/
def effects : Site → Nat → List String
  | start, 2 => getTask.effects
  | start, 7 => putTask.effects
  | start, 12 => ["acq:mm","acq:rcu"]
  | lookup, 3 => ["acq:vma"]
  | dropNext, 1 | dropStop, 1 => ["rel:vma"]
  | lookup, 7 | leave, 3 => ["rel:rcu"]
  | lookup, 8 | stop, 4 => ["sleep"]
  | lookup, 9 => ["sleep","acq:rwsem"]
  | stop, 2 => ["rel:rwsem"]
  | stop, 5 => putMM.effects ++ putTask.effects
  | stop, 10 => ["ret"]
  | _, _ => []

def iterator (r : Routes) : Cfg :=
  let numbered := nodes.zipIdx
  ⟨nodes.length, 0,
   numbered.flatMap fun (n,i) => (successors r n).map fun d => (i,nodes.idxOf d),
   numbered.flatMap fun ((s,b,_),i) => (effects s b).map (i,·)⟩

def inv : Inv := (nodes.map fun (_,_,m) => some (held m)).toArray

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem iterator_checked : checked (iterator reviewed) inv [] [] = true := by decide

/-- Covers arbitrary finite compare-exchange retries and seq_file iterations.
Only the final return from m_stop ends a session. -/
theorem session (bs : List Nat) (walk : WalkFrom (iterator reviewed) 0 bs) :
    strictAlong (iterator reviewed) bs [] = true ∧
    foldExcludes (iterator reviewed) bs [] = true ∧
    (isExit (iterator reviewed) bs.getLast! = true →
      foldEffects (iterator reviewed) bs [] = some []) :=
  ⟨strict_walk iterator_checked walk, checked_walk iterator_checked walk⟩

/-- The same pointer reaches the error and null tests through the phi.
For every possible 64-bit value, the filtered edges retain the branch
selected by each test after lock_next_vma. -/
theorem lookup_result (p : BitVec 64) :
    let err := decide (2^64 - 4096 < p.toNat)
    let null := p == 0
    let m := if null || err then rcu else vma
    (lookup, if null || err then 4 else 3, rcu) ∈ successors reviewed (dropNext,8,rcu) ∧
    (lookup, if err then 5 else 11, m) ∈ successors reviewed (lookup,4,m) ∧
    (err = false → (lookup, if null then 14 else 12, m) ∈ successors reviewed (lookup,11,m)) := by
  generalize decide (2^64 - 4096 < p.toNat) = err
  generalize (p == 0) = null
  cases err <;> cases null <;> decide

open Klean.Llvm

/-- The phi in m_start block 4 takes the initial load from 3 or a failed
compare-exchange result from 5. Both incoming edges require a nonzero
observation. Assume the next count fits in a positive signed atomic_t. -/
theorem mm_increment (src dst : String) (r : Rt) (n pred : Nat)
    (load : r.get src = some n) (incoming : pred = 3 ∨ pred = 5)
    (attempt : 4 ∈ selectEdge (n == 0) (reviewed.start[pred]?.getD []))
    (room : n + 1 < 2^31) :
    0 < n ∧ applyInstr r (some dst) (.binop .add {} 32 (.reg src) (.int 32 1)) =
      some (r.set dst (n + 1)) := by
  constructor
  · by_cases hz : n = 0
    · subst n
      rcases incoming with rfl | rfl <;> revert attempt <;> decide
    · omega
  · have h : maskU 32 (n + mask 32 1) = n + 1 := by
      change (n + 1) % 4294967296 = n + 1
      exact Nat.mod_eq_of_lt (by omega)
    simp [applyInstr, evalVal, load, h]

/-- Restore caller-local edges at the four call sites from the continuation
blocks that actually branch on return. Ignore interprocedural transfers. -/
def localEdges (s : Site) (b : Nat) : List Nat :=
  if s == next && b == 4 then [] else
  let (src,i) := match s,b with
    | start,16 | next,2 => (lookup,14)
    | lookup,2 => (dropNext,8)
    | stop,3 => (leave,3)
    | _,_ => (s,b)
  let callers := nodes.filter fun (t,j,_) => src == t && i == j
  let ds := callers.flatMap (successors reviewed)
  (ds.filterMap fun (t,j,_) => if s == t then some j else none).eraseDups

def covers (s : Site) (body : List (List Nat)) : Bool :=
  body.zipIdx.all fun (ds,b) =>
    let actual := localEdges s b
    ds.all actual.contains && actual.all ds.contains

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem projection :
    (covers start reviewed.start && covers next reviewed.next &&
    covers lookup reviewed.lookup && covers dropNext reviewed.drop &&
    covers dropStop reviewed.drop && covers stop reviewed.stop) = true := by decide

set_option maxRecDepth 4096 in
theorem flipped_stop_rejected :
    let bad := { reviewed with stop := reviewed.stop.set 1 [3,2] }
    boolSucc (iterator bad) inv (nodes.idxOf (stop,1,rcu)) = false := by decide

set_option maxRecDepth 4096 in
theorem flipped_retry_rejected :
    let bad := { reviewed with lookup := reviewed.lookup.set 6 [7,10] }
    boolSucc (iterator bad) inv (nodes.idxOf (lookup,6,mmap)) = false := by decide

set_option maxRecDepth 4096 in
theorem missing_vma_put_rejected :
    let i := nodes.idxOf (dropStop,1,vma)
    let cfg := iterator reviewed
    boolSucc { cfg with actions := cfg.actions.filter (fun a => a.1 != i) } inv i = false := by decide

theorem locked_down_read_rejected :
    strictBlock (held rcu) (effects lookup 9) = false := by decide

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let proofs := [``iterator_checked, ``session, ``lookup_result, ``mm_increment, ``projection, ``flipped_stop_rejected,
                 ``flipped_retry_rejected, ``missing_vma_put_rejected, ``locked_down_read_rejected]
  for p in proofs do
    unless Klean.constantOk env p do throwError "AxiomGate failed for {p}"
  IO.println s!"AxiomGate ok ({proofs.length} VMA statements, {nodes.length} states)"

end Linux.Vma
