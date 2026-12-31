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
def putMM := helper "mmput" "consume one mm_users reference" ["rel:mm"]

/-- The successful return of each conditional helper has its own effect. -/
def tryLock := helper "_raw_spin_trylock" "take the lock only on nonzero return" ["acq:spinlock"]
def getMM := helper "get_task_mm" "transfer one mm_users reference on non-null return" ["acq:mm"]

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
No repeated acquisition of the same kind, and every annotated blocking
operation requires an empty state, including IRQ obligations. -/
def strictBlock (held : List String) : List String → Bool
  | [] => true
  | a :: rest =>
    let fresh := match actionKind a with
      | some (true, k) => !held.contains k
      | _ => true
    fresh && (a != "sleep" || held.isEmpty) &&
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

/- mm/slub.c, barn_get_empty_sheaf. Split edge 3 → 6 with block 10.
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

/- fs/proc/inode.c. Model the indirect release callback as potentially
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

theorem missing_put_rejected :
    checked { statm with actions := [(4,"acq:mm"), (3,"ret")] }
      (states 5 [1] ["mm"]) [] [] = false := by decide

open Klean.Llvm

/-- barn_get_empty_sheaf, block 7. Assuming the locked recheck remains
valid across list removal, the i32 decrement has no unsigned underflow. -/
theorem barn_decrement (r : Rt) (n : Nat) (load : r.get "%28" = some n)
    (positive : 0 < n) (bounded : n < 2^32) :
    applyInstr r (some "%29") (.binop .add {} 32 (.reg "%28") (.int 32 (-1))) =
      some (r.set "%29" (n - 1)) ∧ n - 1 < 2^32 := by
  have h : maskU 32 (n + mask 32 (-1)) = n - 1 := by
    change (n + 4294967295) % 4294967296 = n - 1
    rw [show n + 4294967295 = n - 1 + 4294967296 by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · simp [applyInstr, evalVal, load, h]
  · omega

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let proofs := [``checked_walk, ``seccomp_checked, ``futex_checked, ``barn_checked,
    ``close_checked, ``rundown_checked, ``release_checked, ``statm_checked,
    ``wait_checked, ``wait_irq_checked, ``down_checked, ``common_checked,
    ``futex_empty_rejected, ``sleeping_with_irqs_off_rejected, ``missing_put_rejected,
    ``barn_decrement]
  for p in proofs do
    unless Klean.constantOk env p do throwError "AxiomGate failed for {p}"
  IO.println s!"AxiomGate ok ({proofs.length} subsystem statements)"

end Linux.Core
