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
No repeated acquisition of the same kind. Only a live mm reference
may span a blocking operation, including the might_sleep in mmput. -/
def strictBlock (held : List String) : List String → Bool
  | [] => true
  | a :: rest =>
    let fresh := match actionKind a with
      | some (true, k) => !held.contains k
      | _ => true
    fresh && (a != "sleep" || held.all (· == "mm")) &&
      match balanceStepK held a with
      | none => false
      | some next => strictBlock next rest

def checked (cfg : Cfg) (inv : Inv) (start finish : List String) : Bool :=
  decide (cfg.entry < cfg.n) && checkInvE cfg inv start finish &&
    (List.range cfg.n).all fun b =>
      match invAt inv b with
      | none => false
      | some held => strictBlock held (actionsAt cfg b)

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
  let proofs := [``checked_walk, ``seccomp_checked, ``futex_checked, ``barn_checked,
    ``close_checked, ``rundown_checked, ``release_checked, ``statm_checked,
    ``wait_checked, ``wait_irq_checked, ``down_checked, ``common_checked,
    ``futex_empty_rejected, ``sleeping_with_irqs_off_rejected, ``missing_put_rejected,
    ``replace_full_checked, ``status_checked, ``locked_put_rejected,
    ``failed_trylock_without_restore_rejected, ``barn_decrement, ``barn_exchange]
  for p in proofs do
    unless Klean.constantOk env p do throwError "AxiomGate failed for {p}"
  IO.println s!"AxiomGate ok ({proofs.length} subsystem statements)"

end Linux.Core
