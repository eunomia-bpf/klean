import EnvSpec.Provenance
import Klean.Flow
import Klean.Llvm.Semantics
import Klean.AxiomGate

/-!
Resource projections for Linux 7.4.0+ on x86-64. Block numbers follow
kernel_extract in textual order. The correspondence of calls to effects is
assumed. The proofs check the resulting graphs, including their back edges.
-/
namespace Linux.Core
open Klean.Flow

/-- A helper's effects in order, restricted to the resources of its caller. -/
structure Helper where
  contract : EnvSpec.Contract
  effects : List String

def helper (name summary : String) (effects : List String) : Helper :=
  ⟨⟨name, summary, .assumed "Linux helper semantics at the selected call sites"⟩, effects⟩

def lock := helper "_raw_spin_lock" "take the spinlock" ["acq:spinlock"]
def unlock := helper "_raw_spin_unlock" "drop the spinlock" ["rel:spinlock"]
def lockIrq := helper "_raw_spin_lock_irq" "disable IRQs and take the lock"
  ["acq:irq", "acq:spinlock"]
def unlockIrq := helper "_raw_spin_unlock_irq" "drop the lock and enable IRQs"
  ["rel:spinlock", "rel:irq"]
def lockSave := helper "_raw_spin_lock_irqsave" "save flags, disable IRQs and take the lock"
  ["acq:saved", "acq:spinlock"]
def unlockRestore := helper "_raw_spin_unlock_irqrestore" "drop the lock and restore saved flags"
  ["rel:spinlock", "rel:saved"]
def maySleep (name : String) := helper name "may block at this site" ["sleep"]
def closeOpener := helper "close_pdeo" "consume the caller's unload lock before any wait"
  ["rel:spinlock", "sleep"]
def putMM := helper "mmput" "may sleep before consuming one mm_users reference"
  ["sleep", "rel:mm"]

/-- The successful return of each conditional helper has its own effect. -/
def tryLock := helper "_raw_spin_trylock" "take the lock only on nonzero return" ["acq:spinlock"]
def getMM := helper "get_task_mm" "transfer one mm_users reference on non-null return" ["acq:mm"]
def lockSighand := helper "lock_task_sighand" "save flags and hold siglock on non-null return"
  ["acq:saved", "acq:spinlock"]
def readSuccess := helper "down_read_killable" "take exec_update_lock only on zero return"
  ["acq:rwsem"]
def readUnlock := helper "up_read" "release the read side of exec_update_lock" ["rel:rwsem"]

abbrev Sites := List (Nat × List String)

def atBlock (b : Nat) (h : Helper) : Nat × List String := (b, h.effects)

/-- All selected functions have a single return block, last in the IR.
Extra blocks used for edge effects follow that block. -/
def graph (blocks : Nat) (edges : List (Nat × Nat)) (sites : Sites)
    (extra : Nat := 0) : Cfg :=
  ⟨blocks + extra, 0, edges,
    sites.flatMap (fun (b, acts) => acts.map (b, ·)) ++ [(blocks - 1, "ret")]⟩

/-- A block-entry invariant with one explicit state per block. -/
def states (n : Nat) (held : List Nat) (resources : List String) : Inv :=
  ((List.range n).map fun b => some (if held.contains b then resources else [])).toArray

/-- Strengthen Flow's per-kind check for these single-owner examples.
No repeated acquisition of the same kind. References may span a sleep.
The permission check may also block while holding just the read semaphore. -/
def strictBlock (held : List String) : List String → Bool
  | [] => true
  | a :: rest =>
    let fresh := match actionKind a with
      | some (true, k) => !held.contains k
      | _ => true
    fresh && (a != "sleep" || held == ["rwsem"] || held.all (fun k => k == "mm" || k == "task")) &&
      match balanceStepK held a with
      | none => false
      | some next => strictBlock next rest

def checked (cfg : Cfg) (inv : Inv) (start finish : List String) : Bool :=
  decide (cfg.entry < cfg.n) && checkInvE cfg inv start finish &&
    (List.range cfg.n).all fun b =>
      match invAt inv b with
      | none => false
      | some held => strictBlock held (actionsAt cfg b)

/-- Check the stronger sleep and acquisition rules along a walk using
the actual state from each preceding block, without consulting the invariant. -/
def strictAlong (cfg : Cfg) : List Nat → List String → Bool
  | [], _ => true
  | b :: rest, held =>
    let acts := actionsAt cfg b
    strictBlock held acts &&
      match blockEffect held acts with
      | none => false
      | some next => strictAlong cfg rest next

theorem strict_walk {cfg : Cfg} {inv : Inv} {start finish : List String}
    (h : checked cfg inv start finish = true) {bs : List Nat}
    (hw : WalkFrom cfg cfg.entry bs) : strictAlong cfg bs start = true := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨entry, valid⟩, blocks⟩ := h
  have localRule (b : Nat) (held : List String) (hn : b < cfg.n) (hb : invAt inv b = some held) :
      strictBlock held (actionsAt cfg b) = true := by
    simpa only [hb] using (List.all_eq_true.mp blocks b (List.mem_range.mpr hn))
  suffices ∀ b path held, WalkFrom cfg b path → b < cfg.n → invAt inv b = some held →
      strictAlong cfg path held = true from
    this _ _ _ hw entry (checkInvE_entry _ _ _ _ valid)
  intro b path held walk
  induction walk generalizing held with
  | here b =>
    intro hn hb
    obtain ⟨_, _, he⟩ := blockOk_effect cfg inv b held hb
      (checkInvE_mem _ _ _ _ valid b hn).1
    simp [strictAlong, localRule b held hn hb, he]
  | @step b b' rest edge _ ih =>
    intro hn hb
    obtain ⟨_, next, he, hb'⟩ := checkInvE_step _ _ _ _ valid b b' hn hb edge
    have hn' := shape_bounds cfg (checkInvE_mem _ _ _ _ valid b hn).2.2.2 edge
    rw [strictAlong]
    simp only [localRule b held hn hb, he, Bool.true_and]
    exact ih next hn' hb'

/-- For every finite walk from entry, Flow excludes sleeping under spinlock
or RCU, and every normal return establishes the prescribed resource state. -/
theorem checked_walk {cfg : Cfg} {inv : Inv} {start finish : List String}
    (h : checked cfg inv start finish = true) {bs : List Nat}
    (hw : WalkFrom cfg cfg.entry bs) :
    foldExcludes cfg bs start = true ∧
    (isExit cfg bs.getLast! = true → foldEffects cfg bs start = some finish) := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, safe, exits⟩ := checkInvE_sound cfg inv start finish h.1.2
    cfg.entry bs start hw h.1.1 (checkInvE_entry _ _ _ _ h.1.2)
  refine ⟨safe, fun hx => ?_⟩
  obtain ⟨_, result, rfl⟩ := exits hx
  exact result

def spin := ["spinlock"]
def irqHeld := ["spinlock", "irq"]

/- kernel/seccomp.c, seccomp_set_mode_strict inlined into do_seccomp.
Blocks 3 and 6 trap. Only block 16 returns. -/
def seccomp := graph 17
  [(0,1),(0,9),(0,14),(0,16),(1,2),(1,16),(2,3),(2,4),(4,5),(4,8),
   (5,6),(5,7),(7,8),(8,16),(9,10),(9,16),(10,11),(10,13),(11,12),
   (11,13),(12,13),(13,16),(14,15),(14,16),(15,16)]
  [atBlock 2 lockIrq, atBlock 8 unlockIrq,
   atBlock 10 (maySleep "_copy_from_user"), atBlock 15 (maySleep "_copy_to_user")]

theorem seccomp_checked :
    checked seccomp (states 17 [3,4,5,6,7,8] irqHeld) [] [] = true := by decide

/- kernel/futex/core.c, futex_q_lockptr_lock. The RCU guard spans
the retry loop. A changed pointer causes unlock and reacquisition. -/
def futex := graph 5 [(0,1),(0,2),(1,1),(1,2),(2,3),(2,4),(3,4)]
  [(0, ["acq:rcu"]), atBlock 0 lock, atBlock 1 unlock, atBlock 1 lock,
   (2, ["rel:rcu"])]

def futexInv : Inv :=
  #[some [], some ["spinlock","rcu"], some ["spinlock","rcu"], some spin, some spin]

theorem futex_checked : checked futex futexInv [] spin = true := by decide

/- mm/slub.c, barn_get_empty_sheaf and barn_replace_empty_sheaf.
Split edge 3 → 6 with block 10.
The failure path consumes the saved flags obligation at the restore
decision in block 4, including the case where IRQs were already off. -/
def barn := graph 10
  [(0,1),(0,9),(1,2),(1,3),(2,6),(3,4),(3,10),(4,5),(4,9),(5,9),
   (6,7),(6,8),(7,8),(8,9),(10,6)]
  [atBlock 2 lockSave, (3, ["acq:saved"]), (4, ["rel:saved"]),
   atBlock 8 unlockRestore, atBlock 10 tryLock] 1

def barnInv : Inv :=
  let both := some ["spinlock", "saved"]
  #[some [], some [], some [], some [], some ["saved"], some [], both, both, both,
    some [], some ["saved"]]

theorem barn_checked : checked barn barnInv [] [] = true := by decide

/- barn_replace_full_sheaf also has an early capacity rejection.
The successful trylock edge now goes through block 11. -/
def replaceFull := graph 11
  [(0,1),(0,10),(1,2),(1,10),(2,3),(2,4),(3,7),(4,5),(4,11),
   (5,6),(5,10),(6,10),(7,8),(7,9),(8,9),(9,10),(11,7)]
  [atBlock 3 lockSave, (4, ["acq:saved"]), (5, ["rel:saved"]),
   atBlock 9 unlockRestore, atBlock 11 tryLock] 1

theorem replace_full_checked :
    checked replaceFull (#[some []] ++ barnInv) [] [] = true := by decide

/- fs/proc/inode.c. Treat the indirect release callback as potentially
blocking. The completion wait and the callback both follow an unlock. -/
def closePdeo := graph 11
  [(0,1),(0,2),(1,10),(2,3),(2,5),(3,4),(3,5),(4,5),(5,6),(5,7),
   (6,7),(7,8),(7,9),(8,9),(9,10)]
  [atBlock 1 unlock, atBlock 1 (maySleep "wait_for_completion"), atBlock 2 unlock,
   atBlock 4 (maySleep "unmap_mapping_range"), atBlock 6 (maySleep "proc_release"),
   atBlock 7 lock, atBlock 7 unlock]

theorem close_checked : checked closePdeo (states 11 [0,1,2] spin) spin [] = true := by decide

def rundown := graph 13
  [(0,1),(0,5),(1,2),(1,5),(2,3),(2,4),(3,3),(3,4),(4,5),(5,6),
   (5,12),(6,7),(6,8),(7,8),(8,9),(8,12),(9,10),(9,11),(10,10),(10,11),(11,12)]
  [atBlock 3 (maySleep "schedule"), atBlock 9 lock, atBlock 10 closeOpener,
   atBlock 10 lock, atBlock 11 unlock]

theorem rundown_checked : checked rundown (states 13 [10,11] spin) [] [] = true := by decide

def regRelease := graph 12
  [(0,1),(0,3),(1,2),(1,9),(2,9),(3,4),(3,9),(4,5),(5,6),(5,8),
   (6,5),(6,7),(7,9),(8,9),(9,10),(9,11),(10,11)]
  [atBlock 2 (maySleep "proc_release"), atBlock 4 lock, atBlock 7 closeOpener,
   atBlock 8 unlock, atBlock 10 (maySleep "pde_seq_release")]

theorem release_checked :
    checked regRelease (states 12 [5,6,7,8] spin) [] [] = true := by decide

/- fs/proc/array.c, proc_pid_statm. Split the non-null edge 0 → 1.
The reference returned in %9 is the argument to mmput. -/
def statm := graph 4 [(0,2),(0,4),(1,3),(2,3),(4,1)]
  [atBlock 1 putMM, atBlock 4 getMM] 1

theorem statm_checked : checked statm (states 5 [1] ["mm"]) [] [] = true := by decide

/- proc_pid_status delays the null test of get_task_mm until block 23.
Track its optional result through task_state, then refine it on the
non-null edge via 56. The independent siglock success edge goes via 57.
The loop over signal handlers runs entirely inside that critical section. -/
def status := graph 56
  [(0,1),(0,3),(1,2),(1,3),(2,3),(3,4),(3,5),(4,5),(5,6),(5,7),(6,7),
   (7,8),(7,9),(8,9),(9,10),(9,11),(10,11),(11,12),(11,13),(12,13),
   (13,14),(13,15),(14,15),(15,16),(15,17),(16,17),(16,18),(17,18),
   (18,19),(18,20),(19,19),(19,20),(20,21),(20,23),(21,22),(21,23),
   (22,23),(23,25),(23,56),(24,25),(25,36),(25,57),(26,27),(27,28),
   (27,29),(27,30),(28,29),(29,30),(30,27),(30,31),(31,32),(31,33),
   (32,33),(33,34),(33,35),(34,35),(35,36),(36,37),(36,38),(37,38),
   (38,39),(38,40),(38,41),(38,42),(38,43),(38,44),(38,45),(39,46),
   (40,46),(41,46),(42,46),(43,46),(44,46),(45,46),(46,47),(46,48),
   (46,49),(46,50),(46,51),(46,52),(46,53),(46,54),(47,55),(48,55),
   (49,55),(50,55),(51,55),(52,55),(53,55),(54,55),(56,24),(57,26)]
  [(0, ["acq:optional_mm"]), atBlock 7 lock, atBlock 11 unlock,
   (23, ["rel:optional_mm"]), atBlock 24 putMM, atBlock 35 unlockRestore,
   atBlock 56 getMM, atBlock 57 lockSighand] 2

def statusInv : Inv :=
  ((List.range 58).map fun b => some (
    if 8 ≤ b ∧ b ≤ 11 then ["spinlock", "optional_mm"]
    else if 1 ≤ b ∧ b ≤ 23 then ["optional_mm"]
    else if b = 24 then ["mm"]
    else if 26 ≤ b ∧ b ≤ 35 then ["spinlock", "saved"]
    else [])).toArray

set_option maxHeartbeats 3000000 in
theorem status_checked : checked status statusInv [] [] = true := by decide

/- fs/proc/base.c and fs/proc/namespaces.c. down_read_killable can
sleep before either outcome. Only the zero edge carries a read lock. -/
def execOpen := graph 13
  [(0,1),(0,12),(1,2),(1,12),(2,3),(2,4),(3,8),(4,6),(4,13),(5,6),
   (5,8),(6,7),(6,8),(7,8),(8,9),(8,11),(9,10),(9,12),(10,12),(11,12),(13,5)]
  [atBlock 4 (maySleep "down_read_killable"), atBlock 5 (maySleep "proc_exec_id_permission"),
   atBlock 5 readUnlock, atBlock 13 readSuccess] 1

theorem exec_open_checked : checked execOpen (states 14 [5] ["rwsem"]) [] [] = true := by decide

/- fs/proc/base.c. The inlined unlock on permission failure tests
the same two signal slots as the entry test. Assume their values stay
stable. The return phi selects zero from 2 and 6, the interrupted
down_read result from 1 and the denied permission result from 4 and 5. -/
def execLockBase := graph 8
  [(0,1),(0,2),(1,7),(1,8),(2,3),(2,7),(3,4),(3,6),(4,5),(4,7),
   (5,7),(6,7),(8,2)]
  [atBlock 1 (maySleep "down_read_killable"), atBlock 3 (maySleep "proc_exec_id_permission"),
   atBlock 5 readUnlock, atBlock 8 readSuccess] 1

def execUnlockBase := graph 3 [(0,1),(0,2),(1,2)] [atBlock 1 readUnlock]

def execHeld (same : Bool) : List String := if same then [] else ["rwsem"]

/-- Specialize only the group tests and the incoming edges of the return phi. -/
def execLock (same ok : Bool) : Cfg :=
  { execLockBase with edges := execLockBase.edges.filter fun (a,b) =>
      (a != 0 || (b == 2) == same) &&
      (a != 4 || (b == 7) == same) &&
      (b != 7 || (a == 2 || a == 6) == ok) }

def execUnlock (same : Bool) : Cfg :=
  { execUnlockBase with edges := execUnlockBase.edges.filter fun (a,b) =>
      a != 0 || (b == 2) == same }

def execLockInv (same ok : Bool) : Inv :=
  let other := if same then none else some []
  let held := some (execHeld same)
  #[some [], other, held, held, held, (if same then none else held), held,
    (if ok then held else some []), other]

def execUnlockInv (same : Bool) : Inv :=
  #[some (execHeld same), (if same then none else some ["rwsem"]), some []]

theorem exec_lock_checked (same ok : Bool) :
    checkInvE (execLock same ok) (execLockInv same ok) [] (if ok then execHeld same else []) =
      true := by cases same <;> cases ok <;> decide

theorem exec_unlock_checked (same : Bool) :
    checkInvE (execUnlock same) (execUnlockInv same) (execHeld same) [] = true := by
  cases same <;> decide

/-- Each projected edge occurs in at least one specialization. -/
theorem exec_projection :
    execLockBase.edges.all (fun e => [false,true].any fun same =>
      [false,true].any fun ok => (execLock same ok).edges.contains e) = true ∧
    execUnlockBase.edges.all (fun e => [false,true].any fun same =>
      (execUnlock same).edges.contains e) = true := by decide

theorem fold_same_actions (a b : Cfg) (h : a.actions = b.actions)
    (path : List Nat) (held : List String) : foldEffects a path held = foldEffects b path held := by
  induction path generalizing held with
  | nil => rfl
  | cons i rest ih =>
    rw [foldEffects, foldEffects, show actionsAt a i = actionsAt b i by simp [actionsAt, h]]
    cases blockEffect held (actionsAt b i) with
    | none => rfl
    | some next => exact ih next

/-- A successful walk hands precisely the required resources to the matching
unlock. Both functions use their original actions in every specialization. -/
theorem exec_handoff (same : Bool) (xs ys : List Nat)
    (acquire : WalkFrom (execLock same true) 0 xs) (release : WalkFrom (execUnlock same) 0 ys)
    (hx : xs.getLast! = 7) (hy : ys.getLast! = 2) :
    foldEffects execLockBase xs [] = some (execHeld same) ∧
    foldEffects execUnlockBase ys (execHeld same) = some [] := by
  have take := exec_lock_checked same true
  have drop := exec_unlock_checked same
  obtain ⟨_, _, exitA⟩ := checkInvE_sound _ _ _ _ take 0 xs [] acquire
    (Nat.zero_lt_succ _) (checkInvE_entry _ _ _ _ take)
  obtain ⟨_, _, exitB⟩ := checkInvE_sound _ _ _ _ drop 0 ys (execHeld same) release
    (Nat.zero_lt_succ _) (checkInvE_entry _ _ _ _ drop)
  obtain ⟨_, ha, rfl⟩ := exitA (by rw [hx]; rfl)
  obtain ⟨_, hb, rfl⟩ := exitB (by rw [hy]; rfl)
  rw [fold_same_actions execLockBase (execLock same true) rfl,
      fold_same_actions execUnlockBase (execUnlock same) rfl]
  exact ⟨ha, hb⟩

/- fs/proc/fd.c. The caller owes one matching unlock even when the
same-group implementation has no physical lock. Track this obligation
separately from task->alloc_lock and files->file_lock. -/
def execEnter := helper "proc_exec_id_lock" "zero returns require one matching unlock" ["acq:exec"]
def execLeave := helper "proc_exec_id_unlock" "discharge the successful call" ["rel:exec"]
def getTask := helper "get_pid_task" "non-null returns transfer a task reference" ["acq:task"]
def putTask := helper "put_task_struct" "consume the caller's task reference" ["rel:task"]
def filesLock := helper "_raw_spin_lock" "take files->file_lock" ["acq:files"]
def filesUnlock := helper "_raw_spin_unlock" "release files->file_lock" ["rel:files"]

def fdInfo := graph 20
  [(0,19),(0,20),(1,2),(1,21),(2,3),(2,5),(3,4),(3,19),(4,19),(5,19),(6,7),
   (6,10),(7,8),(7,9),(8,9),(9,10),(10,11),(10,13),(11,12),(11,14),(12,14),
   (13,14),(14,15),(14,19),(15,16),(15,18),(16,17),(16,18),(17,18),(18,19),
   (20,1),(21,6)]
  [atBlock 1 (maySleep "proc_exec_id_lock"), atBlock 2 putTask, atBlock 6 lock,
   atBlock 7 filesLock, atBlock 9 filesUnlock, atBlock 10 unlock, atBlock 10 execLeave,
   atBlock 10 putTask, atBlock 17 (maySleep "show_fdinfo"), atBlock 20 getTask,
   atBlock 21 execEnter] 2

def fdInfoInv : Inv :=
  let protectedTask := ["exec","task"]
  ((List.range 22).map fun b => some (
    if [1,2,21].contains b then ["task"]
    else if b = 6 then protectedTask
    else if b = 7 ∨ b = 10 then "spinlock" :: protectedTask
    else if b = 8 ∨ b = 9 then ["files","spinlock"] ++ protectedTask
    else [])).toArray

theorem fd_info_checked : checked fdInfo fdInfoInv [] [] = true := by decide

def readFd := graph 23
  [(0,1),(0,23),(1,22),(2,3),(2,5),(2,7),(3,4),(3,16),(4,5),(5,6),(5,16),
   (6,7),(7,8),(8,9),(8,24),(9,11),(10,11),(11,12),(11,13),(12,17),(13,14),
   (13,17),(14,15),(14,17),(15,8),(16,18),(17,18),(18,19),(18,21),(19,20),
   (19,22),(20,22),(21,22),(23,2),(24,10)]
  [atBlock 3 (maySleep "dir_emit"), atBlock 5 (maySleep "dir_emit"),
   atBlock 8 (maySleep "proc_exec_id_lock"), atBlock 10 execLeave,
   atBlock 14 (maySleep "proc_fill_cache"), atBlock 18 putTask, atBlock 23 getTask,
   atBlock 24 execEnter] 2

def readFdInv : Inv :=
  ((List.range 25).map fun b => some (
    if b = 10 then ["exec","task"]
    else if (2 ≤ b ∧ b ≤ 18) ∨ b = 24 then ["task"]
    else [])).toArray

theorem read_fd_checked : checked readFd readFdInv [] [] = true := by decide

theorem denied_handoff_rejected :
    checkInvE (execLock false false) (execLockInv false false) [] ["rwsem"] = false := by decide

theorem missing_task_put_rejected :
    checked { fdInfo with actions := fdInfo.actions.filter (fun a => a.1 != 2) }
      fdInfoInv [] [] = false := by decide

theorem copy_before_exec_unlock_rejected :
    strictBlock ["exec","task"] (maySleep "proc_fill_cache").effects = false := by decide

def nsGet := graph 13
  [(0,1),(0,12),(1,2),(1,12),(2,7),(2,13),(3,4),(3,6),(4,5),(4,6),
   (5,6),(6,7),(7,8),(7,10),(8,9),(8,11),(9,11),(10,11),(11,12),(13,3)]
  [atBlock 2 (maySleep "down_read_killable"), atBlock 6 readUnlock, atBlock 13 readSuccess] 1

theorem ns_get_checked :
    checked nsGet (states 14 [3,4,5,6] ["rwsem"]) [] [] = true := by decide

def nsRead := graph 11
  [(0,1),(0,10),(1,6),(1,11),(2,3),(2,4),(3,6),(4,5),(4,6),(5,6),
   (6,7),(6,9),(7,8),(7,10),(8,10),(9,10),(11,2)]
  [atBlock 1 (maySleep "down_read_killable"), atBlock 3 readUnlock, atBlock 4 readUnlock,
   atBlock 5 (maySleep "readlink_copy"), atBlock 11 readSuccess] 1

theorem ns_read_checked :
    checked nsRead (states 12 [2,3,4] ["rwsem"]) [] [] = true := by decide

/- fs/proc/array.c, do_task_stat. Replay compares the unspecialized
graph, with edge effects for the read lock (66), non-null mm (67)
and siglock (68). Block 63 reuses the null test from block 4. -/
def taskStatBase := graph 66
  [(0,65),(0,66),(1,2),(1,3),(2,3),(2,4),(3,4),(4,5),(4,15),(5,6),
   (5,15),(6,7),(6,15),(7,8),(7,10),(8,9),(8,10),(9,8),(9,10),(10,11),
   (10,12),(11,12),(12,13),(12,15),(13,14),(13,15),(14,15),(15,31),(15,68),
   (16,17),(16,18),(17,18),(18,19),(19,20),(19,21),(19,22),(20,21),(21,22),
   (22,19),(22,23),(23,24),(23,26),(24,25),(24,26),(25,26),(26,27),(26,28),
   (27,28),(28,29),(28,30),(29,30),(30,31),(31,32),(31,34),(32,33),(32,34),
   (33,34),(34,35),(34,36),(35,35),(35,36),(36,42),(37,38),(37,39),(38,39),
   (39,40),(39,41),(40,41),(41,48),(41,49),(42,43),(42,45),(43,44),(43,45),
   (44,44),(44,45),(45,37),(45,46),(46,37),(46,47),(47,42),(48,50),(49,50),
   (50,51),(50,52),(51,53),(51,54),(52,53),(53,55),(54,55),(55,56),(55,57),
   (56,57),(57,58),(57,59),(58,60),(59,60),(60,61),(60,62),(61,63),(62,63),
   (63,65),(63,67),(64,65),(66,1),(67,64),(68,16)]
  [atBlock 0 (maySleep "down_read_killable"), (4, ["acq:optional_mm"]),
   atBlock 30 unlockRestore, (34, ["acq:rcu"]), atBlock 38 unlockRestore,
   (39, ["rel:rcu"]), atBlock 47 lockSave, atBlock 63 readUnlock,
   (63, ["rel:optional_mm"]), atBlock 64 putMM, atBlock 66 readSuccess,
   atBlock 67 getMM, atBlock 68 lockSighand] 3

/-- The mode phi at 42 selects sequence validation (45 → 46) on
the first pass. After 47, the locked copies of 42–45 and 37 are
69–72 and 73. Their mode bypasses validation and their non-null
lock pointer selects cleanup. Both passes keep the thread loop. -/
def statsEdges : Nat × Nat → List (Nat × Nat)
  | (47,42) => [(47,69)]
  | (45,37) => [(72,73)]
  | (37,38) => [(73,38)]
  | (a,b) => if 42 ≤ a ∧ a ≤ 44 then [(a,b),(a+27,b+27)] else [(a,b)]

def taskStat : Cfg :=
  { taskStatBase with n := 74, edges := taskStatBase.edges.flatMap statsEdges }

def originalBlock (b : Nat) := if b = 73 then 37 else if 69 ≤ b then b - 27 else b

theorem stats_projection :
    (taskStat.edges.map fun (a,b) => (originalBlock a, originalBlock b)).eraseDups =
      taskStatBase.edges ∧
    (List.range 74).all (fun b =>
      actionsAt taskStat b == actionsAt taskStatBase (originalBlock b)) = true := by decide

def taskStatInv : Inv :=
  let pending := ["optional_mm", "rwsem"]
  let reading := "rcu" :: pending
  ((List.range 74).map fun b => some (
    if 1 ≤ b ∧ b ≤ 4 then ["rwsem"]
    else if 16 ≤ b ∧ b ≤ 30 then ["spinlock", "saved"] ++ pending
    else if b = 38 ∨ 69 ≤ b then ["spinlock", "saved"] ++ reading
    else if (35 ≤ b ∧ b ≤ 39) ∨ (42 ≤ b ∧ b ≤ 47) then reading
    else if (5 ≤ b ∧ b ≤ 63) ∨ b = 68 then pending
    else if b = 64 then ["mm"]
    else [])).toArray

set_option maxHeartbeats 3000000 in
theorem task_stat_checked : checked taskStat taskStatInv [] [] = true := by decide

/- fs/proc/task_mmu.c. The successful map edge goes through block n.
The last three original blocks perform cleanup, optionally preempt,
and return. The null edge bypasses the map and cleanup entirely. -/
def pteMap := helper "pte_offset_map_lock" "non-null transfers RCU and the page table lock"
  ["acq:rcu", "acq:spinlock"]
def pteUnmap := helper "pte_unmap" "end the mapping's RCU read section" ["rel:rcu"]

def pteGraph (n : Nat) (edges : List (Nat × Nat)) := graph n edges
  [atBlock (n-3) unlock, atBlock (n-3) pteUnmap,
   atBlock (n-2) (maySleep "preempt_schedule_thunk"), atBlock n pteMap] 1

def pteInv (n failure : Nat) :=
  states (n+1) ((List.range (n-2)).filter fun i => i != 0 && i != failure) ["spinlock","rcu"]

def clearRefs := pteGraph 11
  [(0,2),(0,11),(1,3),(1,8),(2,10),(3,4),(3,7),(4,5),(4,7),(5,6),(5,7),(6,7),
   (7,3),(7,8),(8,9),(8,10),(9,10),(11,1)]

def smaps := pteGraph 31
  [(0,3),(0,31),(1,2),(1,28),(2,4),(3,30),(4,5),(4,12),(5,6),(5,8),(6,7),
   (6,27),(7,27),(8,9),(8,11),(9,10),(9,11),(10,27),(11,27),(12,13),(12,27),
   (13,14),(13,17),(14,15),(14,17),(15,16),(15,17),(16,17),(17,18),(17,19),
   (18,19),(18,20),(19,20),(20,21),(20,22),(21,23),(21,24),(22,27),(23,24),
   (24,25),(24,26),(25,26),(26,27),(27,4),(27,28),(28,29),(28,30),(29,30),(31,1)]

def pagemap := pteGraph 24
  [(0,3),(0,24),(1,2),(1,21),(2,4),(3,23),(4,5),(4,19),(5,6),(5,8),(6,7),
   (6,15),(7,15),(8,9),(8,10),(9,10),(10,11),(10,13),(11,12),(12,13),(13,14),
   (14,19),(15,16),(15,19),(16,17),(16,18),(17,18),(18,19),(19,20),(19,21),
   (20,4),(20,21),(21,22),(21,23),(22,23),(24,1)]

def pagemapScan := pteGraph 30
  [(0,1),(0,30),(1,29),(2,3),(2,6),(3,4),(3,6),(4,5),(4,27),(5,5),(5,25),(6,7),
   (6,27),(7,8),(8,9),(8,18),(9,10),(9,14),(10,11),(10,13),(11,12),(11,13),
   (12,13),(13,18),(14,15),(14,16),(15,16),(15,18),(16,17),(16,18),(17,18),
   (18,19),(18,24),(19,20),(19,24),(20,21),(20,23),(21,22),(21,24),(22,24),
   (23,25),(24,8),(24,25),(25,26),(25,27),(26,27),(27,28),(27,29),(28,29),(30,2)]

theorem clear_refs_checked : checked clearRefs (pteInv 11 2) [] [] = true := by decide
theorem smaps_checked : checked smaps (pteInv 31 3) [] [] = true := by decide
theorem pagemap_checked : checked pagemap (pteInv 24 3) [] [] = true := by decide
theorem pagemap_scan_checked : checked pagemapScan (pteInv 30 1) [] [] = true := by decide

theorem missing_unmap_rejected :
    checked { pagemap with actions := pagemap.actions.filter (fun a => a.2 != "rel:rcu") }
      (pteInv 24 3) [] [] = false := by decide

/- kernel/sched/wait.c and kernel/locking/semaphore.c. The caller
owns the lock on both entry and return, including interrupted waits. -/
def waitSites (b : Nat) (sleepName : String) (irq : Bool) : Sites :=
  [atBlock b (if irq then unlockIrq else unlock), atBlock b (maySleep sleepName),
   atBlock b (if irq then lockIrq else lock)]

def waitIntr (irq : Bool) := graph 7
  [(0,1),(0,2),(1,2),(2,3),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6)]
  (waitSites 5 "schedule" irq)

def throughout (n : Nat) (held : List String) : Inv := Array.replicate n (some held)

theorem wait_checked :
    checked (waitIntr false) (throughout 7 spin) spin spin = true := by decide

theorem wait_irq_checked :
    checked (waitIntr true) (throughout 7 irqHeld) irqHeld irqHeld = true := by decide

/-- Shared projection of __down and __down_timeout. -/
def down := graph 12
  [(0,1),(0,2),(1,3),(2,3),(3,4),(4,5),(4,6),(5,4),(5,11),(6,7),
   (6,8),(7,11),(8,9),(8,10),(9,10),(10,11)]
  (waitSites 5 "schedule_timeout" true)

theorem down_checked :
    checked down (throughout 12 irqHeld) irqHeld irqHeld = true := by decide

def downCommon := graph 23
  [(0,1),(0,2),(1,3),(2,3),(3,4),(4,5),(4,10),(5,6),(5,7),(6,7),
   (6,8),(7,8),(7,10),(8,9),(8,17),(9,10),(9,17),(10,11),(10,12),
   (11,4),(11,22),(12,13),(12,14),(13,22),(14,15),(14,16),(15,16),
   (16,22),(17,18),(17,19),(18,22),(19,20),(19,21),(20,21),(21,22)]
  (waitSites 11 "schedule_timeout" true)

theorem common_checked :
    checked downCommon (throughout 23 irqHeld) irqHeld irqHeld = true := by decide

/- Regression cases isolate incorrect postconditions and action order. -/
theorem futex_empty_rejected : checked futex futexInv [] [] = false := by decide

theorem sleeping_with_irqs_off_rejected :
    strictBlock irqHeld ["rel:spinlock", "sleep", "rel:irq"] = false := by decide

theorem locked_put_rejected : strictBlock ["mm", "spinlock"] putMM.effects = false := by decide

theorem interrupted_read_rejected :
    checked { nsRead with edges := (11,6) :: nsRead.edges }
      (states 12 [2,3,4] ["rwsem"]) [] [] = false := by decide

theorem optimistic_restore_rejected : boolSucc taskStatBase taskStatInv 37 = false := by decide

theorem locked_retry_rejected :
    boolSucc { taskStat with edges := (72,46) :: taskStat.edges } taskStatInv 72 = false := by decide

theorem failed_trylock_without_restore_rejected :
    checked { barn with actions := barn.actions.filter (fun a => a.1 != 4) }
      barnInv [] [] = false := by decide

theorem missing_put_rejected :
    checked { statm with actions := [(4,"acq:mm"), (3,"ret")] }
      (states 5 [1] ["mm"]) [] [] = false := by decide

open Klean.Llvm

/-- barn_get_empty_sheaf, block 7. Assuming the locked recheck remains
valid across list removal, the i32 decrement has no unsigned underflow. -/
theorem barn_decrement (src dst : String) (r : Rt) (n : Nat) (load : r.get src = some n)
    (positive : 0 < n) (bounded : n < 2^32) :
    applyInstr r (some dst) (.binop .add {} 32 (.reg src) (.int 32 (-1))) =
      some (r.set dst (n - 1)) ∧ n - 1 < 2^32 := by
  have h : maskU 32 (n + mask 32 (-1)) = n - 1 := by
    change (n + 4294967295) % 4294967296 = n - 1
    rw [show n + 4294967295 = n - 1 + 4294967296 by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · simp [applyInstr, evalVal, load, h]
  · omega

/-- Both replacement helpers exchange one sheaf. The two snapshots
are taken at their respective adds, after the corresponding loads.
The combined bound is a premise about the locked barn. The earlier
unlocked capacity test alone cannot supply it. -/
theorem barn_exchange (src dec other inc : String) (r s : Rt) (n m : Nat)
    (take : r.get src = some n) (give : s.get other = some m)
    (positive : 0 < n) (total : n + m < 2^32) :
    applyInstr r (some dec) (.binop .add {} 32 (.reg src) (.int 32 (-1))) =
      some (r.set dec (n - 1)) ∧
    applyInstr s (some inc) (.binop .add {} 32 (.reg other) (.int 32 1)) =
      some (s.set inc (m + 1)) ∧
    n - 1 < 2^32 ∧ m + 1 < 2^32 ∧ n - 1 + (m + 1) = n + m := by
  obtain ⟨decEq, bound⟩ := barn_decrement src dec r n take positive (by omega)
  refine ⟨decEq, ?_, bound, by omega, by omega⟩
  have h : maskU 32 (m + mask 32 1) = m + 1 := by
    change (m + 1) % 4294967296 = m + 1
    exact Nat.mod_eq_of_lt (by omega)
  simp [applyInstr, evalVal, give, h]

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let proofs := [``checked_walk, ``strict_walk, ``seccomp_checked, ``futex_checked, ``barn_checked,
    ``close_checked, ``rundown_checked, ``release_checked, ``statm_checked,
    ``clear_refs_checked, ``smaps_checked, ``pagemap_checked, ``pagemap_scan_checked, ``missing_unmap_rejected,
    ``wait_checked, ``wait_irq_checked, ``down_checked, ``common_checked,
    ``futex_empty_rejected, ``sleeping_with_irqs_off_rejected, ``missing_put_rejected,
    ``replace_full_checked, ``status_checked, ``locked_put_rejected,
    ``exec_lock_checked, ``exec_unlock_checked, ``exec_projection, ``fold_same_actions, ``exec_handoff,
    ``fd_info_checked, ``read_fd_checked, ``denied_handoff_rejected,
    ``missing_task_put_rejected, ``copy_before_exec_unlock_rejected,
    ``exec_open_checked, ``ns_get_checked, ``ns_read_checked, ``stats_projection,
    ``task_stat_checked, ``interrupted_read_rejected, ``optimistic_restore_rejected, ``locked_retry_rejected,
    ``failed_trylock_without_restore_rejected, ``barn_decrement, ``barn_exchange]
  for p in proofs do
    unless Klean.constantOk env p do throwError "AxiomGate failed for {p}"
  IO.println s!"AxiomGate ok ({proofs.length} subsystem statements)"

end Linux.Core
