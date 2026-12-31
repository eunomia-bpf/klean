import Klean.Flow
import Klean.AxiomGate

/-!
The projection in replay.py supplies the init paths, unload path, callback
paths, output writes and procfs graph. These small certificates also replay
independently of the compiler and kernel build.
-/
namespace Snapshot
open Klean.Flow

abbrev Trace := List String

def live : Trace := ["proc", "hook", "timer", "dev", "label"]

def acquire (held : Trace) : Trace := held.reverse.map ("acq:" ++ ·)
def drain (held : Trace) : Trace := held.map ("rel:" ++ ·)

/-- Failures of kstrdup, device allocation, notifier registration and proc_create.
    The timer is already armed when notifier registration fails. -/
def failed : List Trace :=
  [[], ["label"], ["timer", "dev", "label"], live.tail].map
    (fun h => acquire h ++ drain h)

def initOK := acquire live
def unload := drain live
def leak := drain live.dropLast

/-- Flow's per-kind balance drops every occurrence of a released kind. Require
    unique acquisitions and reverse teardown as well, including on failures. -/
def lifecycle (errors : List Trace) (success exit : Trace) : Bool :=
  live.Nodup && errors == failed && success == acquire live && exit == drain live &&
  (errors ++ [success ++ exit]).all (fun t => balanceListK [] t == some [])

theorem symmetric : lifecycle failed initOK unload = true := by decide
theorem teardown : balanceListK [] initOK = some live ∧
    balanceListK live unload = some [] ∧
    ∀ t ∈ failed, balanceListK [] t = some [] := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [failed, List.mem_map]
  rintro t ⟨h, hh, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl <;> decide

/-- Interpret the synchronous unregister operations as draining callbacks.
    Whenever kfree is reached, only the allocation itself remains live. -/
def drainedBeforeFree (t : Trace) : Bool :=
  !t.contains "rel:label" ||
    (t.getLast? == some "rel:label" && !t.dropLast.contains "rel:label" &&
      balanceListK [] t.dropLast == some ["label"])

theorem callbacks_drained :
    (failed ++ [initOK ++ unload]).all drainedBeforeFree = true := by decide

theorem leak_rejected : lifecycle failed initOK leak = false ∧
    balanceListK live leak = some ["label"] := by decide

theorem early_free_rejected :
    lifecycle failed initOK ("rel:label" :: leak) = false := by decide

theorem error_leak_rejected :
    lifecycle (failed.set 1 ["acq:label"]) initOK unload = false := by decide

def lock : Trace := ["acq:irq", "acq:spinlock"]
def unlock : Trace := ["rel:spinlock", "rel:irq"]
def reset : Trace := lock ++ unlock
def readSection := "acq:rcu" :: reset ++ ["rel:rcu"]
def ioctl := [readSection ++ ["sleep", "sleep"], readSection ++ ["sleep"]]
def badSection := "acq:rcu" :: lock ++ ["sleep"] ++ unlock ++ ["rel:rcu"]
def misplaced := [badSection ++ ["sleep"], badSection]

/-- Also check IRQ exclusion independently by projecting just IRQ masking and
    sleep onto Flow's spinlock policy. The timer enters with IRQ-context duties. -/
def irqView (t : Trace) : Trace :=
  t.filterMap fun a => match a with
    | "acq:irq" => some "acq:spinlock"
    | "rel:irq" => some "rel:spinlock"
    | "sleep" => some "sleep"
    | _ => none

def callback (t : Trace) : Bool :=
  balanceListK [] t == some [] && excludesList [] t && excludesList [] (irqView t)

def handlers (timer hook : Trace) (paths : List Trace) : Bool :=
  !timer.contains "sleep" && callback timer && callback hook &&
  !paths.isEmpty && paths.all callback

theorem callbacks_safe : handlers reset reset ioctl = true := by decide
theorem sleep_rejected : handlers reset reset misplaced = false ∧
    excludesList [] badSection = false := by decide
theorem contexts : callback ["acq:rcu", "sleep", "rel:rcu"] = false ∧
    callback ["acq:irq", "sleep", "rel:irq"] = false ∧
    callback (lock ++ ["sleep"] ++ unlock) = false := by decide

abbrev Writes := List (Nat × Nat)
def fields : Writes := [(0, 4), (4, 4)]

/-- procfs allocates max(in, out). Demand explicit initialization even though
    kvzalloc also clears the allocation. Each interval is half open. -/
def copyOK (cmd input output : Nat) (writes : Writes) : Bool :=
  input == 0 && output != 0 && cmd / 2^30 == 2 && (cmd / 2^16) % 2^14 == output &&
  writes.all (fun w => decide (w.1 + w.2 ≤ max input output)) &&
  (List.range output).all (fun i =>
    writes.any (fun w => decide (w.1 ≤ i ∧ i < w.1 + w.2)))

structure Evidence where
  errors : List Trace
  success : Trace
  exitTrace : Trace
  timer : Trace
  hook : Trace
  reads : List Trace
  cmd : Nat
  input : Nat
  output : Nat
  writes : Writes
  deriving DecidableEq

def accept (e : Evidence) : Bool :=
  lifecycle e.errors e.success e.exitTrace && handlers e.timer e.hook e.reads &&
  copyOK e.cmd e.input e.output e.writes

theorem output_safe : copyOK 0x80087301 0 8 fields = true := by decide

theorem all_bytes {cmd input output : Nat} {writes : Writes}
    (ok : copyOK cmd input output writes = true) :
    (∀ w ∈ writes, w.1 + w.2 ≤ max input output) ∧
    ∀ i < output, ∃ w ∈ writes, w.1 ≤ i ∧ i < w.1 + w.2 := by
  simp only [copyOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq] at ok
  exact ⟨ok.1.2, ok.2⟩

theorem gap_rejected : copyOK 0x80087301 0 8 [(0, 4)] = false := by decide
theorem overrun_rejected : copyOK 0x80047301 0 4 fields = false := by decide

/-- fs/proc/inode.c, proc_reg_unlocked_ioctl. A pin is permission to use
    the entry, including the permanent-entry fast path. Blocks 5 and 22
    join successful pin paths. All failed attempts bypass the corresponding
    acquisition. Block 22 invokes the callback before dropping its pin. -/
def dispatch : Cfg := {
  n := 29, entry := 0
  edges := [(0,1), (0,28), (1,2), (1,5), (2,3), (2,28), (3,4), (3,5),
    (4,3), (4,28), (5,6), (5,7), (6,28), (7,8), (7,9), (8,13), (9,10),
    (9,12), (10,9), (10,11), (11,13), (11,28), (12,28), (13,14), (13,18),
    (14,15), (14,28), (15,16), (15,18), (16,17), (16,26), (17,18), (17,26),
    (18,19), (18,22), (19,20), (19,26), (20,21), (20,22), (21,20), (21,26),
    (22,23), (22,25), (23,24), (23,26), (24,25), (24,26), (25,26), (26,27),
    (26,28), (27,28)]
  actions := [(5,"acq:pin"), (6,"rel:pin"), (8,"rel:pin"), (11,"rel:pin"),
    (12,"rel:pin"), (17,"copyIn"), (22,"acq:pin"), (22,"invoke"),
    (22,"rel:pin"), (24,"copyOut"), (28,"ret")] }

def pins : Inv := ((List.range 29).map fun i =>
  some (if [6,7,8,9,10,11,12].contains i then ["pin"] else [])).toArray

set_option maxHeartbeats 4000000 in
theorem dispatch_checked : checkInv dispatch pins = true := by decide

theorem dispatch_balanced (bs : List Nat) (walk : WalkFrom dispatch 0 bs)
    (exit : isExit dispatch bs.getLast! = true) :
    foldEffects dispatch bs [] = some [] := by
  obtain ⟨_, _, h⟩ := checkInv_sound dispatch pins dispatch_checked 0 bs [] walk
    (by decide) (by decide)
  obtain ⟨_, he, rfl⟩ := h exit
  exact he

theorem copies_unpinned : invAt pins 17 = some [] ∧ invAt pins 24 = some [] ∧
    actionsAt dispatch 22 = ["acq:pin", "invoke", "rel:pin"] := by decide

/-- Replay the prefix ending immediately before the last block, including
    arbitrarily many retries in either pin loop or the command-table scan. -/
theorem before_last {cfg : Cfg} {inv : Inv} (ok : checkInv cfg inv = true)
    {b : Nat} {bs : List Nat} (walk : WalkFrom cfg b bs)
    (bound : b < cfg.n) {h : Trace} (start : invAt inv b = some h) :
    foldEffects cfg bs.dropLast h = invAt inv bs.getLast! := by
  induction walk generalizing h with
  | here b => simpa [foldEffects, List.getLast!] using start.symm
  | @step b next rest edge _ ih =>
    obtain ⟨_, h', effect, state⟩ := checkInv_step cfg inv ok b next bound start edge
    obtain ⟨_, _, _, shape⟩ := checkInv_mem cfg inv ok b bound
    rw [getLast!_cons_cons, List.dropLast_cons_cons, foldEffects, effect]
    exact ih (shape_bounds cfg shape edge) state

theorem copy_walk (bs : List Nat) (walk : WalkFrom dispatch 0 bs)
    (copy : bs.getLast! = 17 ∨ bs.getLast! = 24) :
    foldEffects dispatch bs.dropLast [] = some [] := by
  rw [before_last dispatch_checked walk (by decide) (by decide)]
  rcases copy with hin | hout
  · rw [hin]; exact copies_unpinned.1
  · rw [hout]; exact copies_unpinned.2.1

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``symmetric, ``teardown, ``callbacks_drained, ``leak_rejected, ``early_free_rejected,
    ``error_leak_rejected, ``callbacks_safe, ``sleep_rejected, ``contexts,
    ``output_safe, ``all_bytes, ``gap_rejected, ``overrun_rejected, ``dispatch_checked,
    ``dispatch_balanced, ``copies_unpinned, ``before_last, ``copy_walk]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} snapshot statements)"

end Snapshot
