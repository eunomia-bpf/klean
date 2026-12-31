import Klean.BPF
/-!
M2 runtime showcase models and 2026 UAF CVE-class invariants.

* `Wq`: `bpf_wq` async callback reference discipline (`__bpf_async_init`,
  `bpf_wq_start`, `bpf_async_refcount_put`): the owner holds one reference,
  `start` takes a reference while the count is nonzero, the callback drops its
  reference on completion, and the owner drops its reference on map cleanup.
* `Tramp`: `bpf_trampoline` attach/detach reference count
  (`bpf_trampoline_get`, `bpf_trampoline_put`): each linked program holds a
  reference and a trampoline is freed only with no linked programs.
* Safe variants preserve their invariants over arbitrary interleavings; buggy
  variants exhibit the class violating them.
-/
namespace Klean.Showcase

open Klean.BPF

/-! ## `bpf_wq` async callback reference counting -/

/-- A queue object: `rc` references, `pending` queued work items, and whether
the map owner still holds its reference. -/
structure WqObj where
  rc : Nat
  pending : Nat
  owner : Bool

/-- The safe reference discipline: each pending item plus the live owner holds
one reference. -/
def WqSafe (o : WqObj) : Prop :=
  o.rc = o.pending + (if o.owner then 1 else 0)

/-- The buggy variant: pending work with no reference left. -/
def WqBug : Prop := ∃ o : WqObj, o.pending > 0 ∧ o.rc = 0

/-- `__bpf_async_init` with one owner reference. -/
def wqInit (o : WqObj) : WqObj := { o with rc := 1, pending := 0, owner := true }

/-- `bpf_wq_start`: take a reference if the count is nonzero, then queue. -/
def wqStart (o : WqObj) : Option WqObj :=
  if o.rc = 0 then none else some { o with rc := o.rc + 1, pending := o.pending + 1 }

/-- Buggy `start`: queues work without taking a reference. -/
def wqStartBug (o : WqObj) : Option WqObj :=
  if o.rc = 0 then none else some { o with pending := o.pending + 1 }

/-- `bpf_async_refcount_put` after a callback completes. -/
def wqComplete (o : WqObj) : WqObj :=
  if o.pending = 0 then o else { o with rc := o.rc - 1, pending := o.pending - 1 }

/-- Map cleanup drops the owner's reference. -/
def wqFreeOwner (o : WqObj) : WqObj :=
  if o.owner then { o with rc := o.rc - 1, owner := false } else o

/-- A fresh object is live (`rc = 1`). -/
theorem wqInit_live (o : WqObj) : (wqInit o).rc = 1 := rfl

theorem wqInit_safe (o : WqObj) : WqSafe (wqInit o) := by
  simp [WqSafe, wqInit]

/-- `wqStart` preserves the safe invariant. -/
theorem wqStart_safe {o : WqObj} (h : WqSafe o) {o' : WqObj} (hs : wqStart o = some o') :
    WqSafe o' := by
  unfold wqStart at hs
  split at hs
  · cases hs
  · cases hs
    unfold WqSafe at h ⊢
    simp only [WqObj.rc, WqObj.pending, WqObj.owner]
    omega

/-- The owner-free step keeps the safe invariant. -/
theorem wqFreeOwner_safe {o : WqObj} (h : WqSafe o) : WqSafe (wqFreeOwner o) := by
  cases ho : o.owner with
  | true =>
      have h1 : o.rc = o.pending + 1 := by simpa [WqSafe, ho] using h
      simp [WqSafe, wqFreeOwner, ho]
      omega
  | false =>
      have h1 : o.rc = o.pending := by simpa [WqSafe, ho] using h
      simp [WqSafe, wqFreeOwner, ho]
      omega

/-- Completion keeps the safe invariant. -/
theorem wqComplete_safe {o : WqObj} (h : WqSafe o) : WqSafe (wqComplete o) := by
  unfold wqComplete
  split
  · exact h
  · rename_i hp
    unfold WqSafe at h ⊢
    simp only [WqObj.rc, WqObj.pending, WqObj.owner] at *
    have hpos : o.pending > 0 := by omega
    omega

/-- A safe object with a pending item has a reference. -/
theorem wq_pending_live {o : WqObj} (h : WqSafe o) (hp : 0 < o.pending) : 0 < o.rc := by
  unfold WqSafe at h
  split at h <;> omega

/-- The safe sequence never reaches the buggy state. -/
theorem wq_safe_no_bug {o : WqObj} (h : WqSafe o) {o1 : WqObj} (hs : wqStart o = some o1) :
    ¬ (o1.pending > 0 ∧ o1.rc = 0) := by
  intro ⟨hp, hr⟩
  have := wqStart_safe h hs
  unfold WqSafe at this
  omega

/-- A safe object with zero references has no pending work. -/
theorem wq_safe_no_pending {o : WqObj} (h : WqSafe o) (hr : o.rc = 0) : o.pending = 0 := by
  unfold WqSafe at h
  split at h <;> omega

/-- After `freeOwner`, the remaining references are exactly the pending
work items. -/
theorem wq_freeowner_rc {o : WqObj} (h : WqSafe o) (ho : o.owner = true) :
    (wqFreeOwner o).rc = o.pending := by
  simp only [WqSafe, wqFreeOwner, ho, ite_true, WqObj.rc, WqObj.pending, WqObj.owner] at h ⊢
  omega

/-- The buggy `start` then owner-free reaches `(pending > 0, rc = 0)`. -/
theorem wq_bug_repro {o : WqObj} (h : o.rc = 1) (hp : o.pending = 0)
    (ho : o.owner = true) :
    ∃ o1 o2, wqStartBug o = some o1 ∧ wqFreeOwner o1 = o2 ∧ o2.pending > 0 ∧ o2.rc = 0 := by
  refine ⟨{ o with pending := o.pending + 1 },
    { o with pending := o.pending + 1, rc := o.rc - 1, owner := false }, ?_, ?_, ?_, ?_⟩
  · unfold wqStartBug; simp [h]
  · unfold wqFreeOwner; simp [ho]
  · simp [hp]
  · simp [h]

/-- Reachability over the safe `wq` transitions. -/
inductive WqReach : WqObj → Prop where
  | init (o : WqObj) : WqReach (wqInit o)
  | start {o o' : WqObj} : WqReach o → wqStart o = some o' → WqReach o'
  | complete {o : WqObj} : WqReach o → WqReach (wqComplete o)
  | freeOwner {o : WqObj} : WqReach o → WqReach (wqFreeOwner o)

theorem wqReach_safe {o : WqObj} (h : WqReach o) : WqSafe o := by
  induction h with
  | init o => exact wqInit_safe o
  | start _ hs ih => exact wqStart_safe ih hs
  | complete _ ih => exact wqComplete_safe ih
  | freeOwner _ ih => exact wqFreeOwner_safe ih

/-- No reachable state has pending work with zero references (no callback UAF). -/
theorem wqReach_no_uaf {o : WqObj} (h : WqReach o) (hp : o.pending > 0) : 0 < o.rc :=
  wq_pending_live (wqReach_safe h) hp

/-! ## `bpf_trampoline` attach/detach reference count -/

/-- A trampoline: `refs` references and `progs` linked programs. -/
structure Tramp where
  refs : Nat
  progs : Nat

/-- Invariant: each linked program holds one reference and the object itself
holds one (`refs ≥ progs + 1`). -/
def TrampInv (t : Tramp) : Prop := t.progs + 1 ≤ t.refs

def trGet (t : Tramp) : Tramp := { t with refs := t.refs + 1 }

def trPut (t : Tramp) : Tramp := { t with refs := t.refs - 1 }

/-- `__bpf_trampoline_link_prog` with a held reference. -/
def trLink (t : Tramp) : Tramp := { t with progs := t.progs + 1 }

/-- `__bpf_trampoline_unlink_prog` followed by the program's put. -/
def trUnlink (t : Tramp) : Tramp := { t with progs := t.progs - 1, refs := t.refs - 1 }

theorem trLink_inv {t : Tramp} (h : TrampInv t) : TrampInv (trLink (trGet t)) := by
  simp only [TrampInv, trLink, trGet] at h ⊢
  omega

theorem trUnlink_inv {t : Tramp} (h : TrampInv t) (hp : 0 < t.progs) :
    TrampInv (trUnlink t) := by
  simp only [TrampInv, trUnlink] at h ⊢
  have hpp : t.progs = t.progs - 1 + 1 := by omega
  have hrp : t.refs = t.refs - 1 + 1 := by omega
  omega

/-- With all programs unlinked, the last `put` frees the trampoline at zero. -/
theorem tr_put_zero_frees {t : Tramp} (h : t.refs = 1) (hp : t.progs = 0) :
    trPut t = { t with refs := 0 } ∧ (trPut t).refs = 0 := by
  simp [trPut, h]

/-- A linked program never exists with zero trampoline references. -/
theorem tr_linked_live {t : Tramp} (h : TrampInv t) (hp : 0 < t.progs) : 0 < t.refs := by
  simp only [TrampInv] at h; omega

/-- Buggy variant: `put` runs once per unlink *and* once more, dropping the
base reference while another program remains linked. -/
def trPutBug (t : Tramp) : Tramp := { t with refs := t.refs - 2 }

theorem tr_bug_repro {t : Tramp} (h : t.refs = 2) (hp : t.progs = 2) :
    (trPutBug t).refs = 0 ∧ (trPutBug t).progs = 2 := by
  refine ⟨?_, ?_⟩
  · simp [trPutBug, h]
  · simpa [trPutBug] using hp

/-! ## 2026 UAF CVE classes -/

/-- Class A (async refcount): pending work with no reference. -/
def cveClassAsyncRefcount : Prop := WqBug

/-- Class B (trampoline detach/RCU): linked program with no reference. -/
def cveClassTrampDetach : Prop := ∃ t : Tramp, t.progs > 0 ∧ t.refs = 0

/-- Class C (ringbuf record publication): a record header that is both busy and
published committed (the busy bit is cleared when the commit store lands). -/
def cveClassRingbufBusy : Prop := ∃ h : RecHdr, h.busy = true ∧ (commitHdr h false).busy = true

/-- Committing clears the busy bit, so a committed record is never still busy. -/
theorem cveClassRingbufBusy_false : ¬ cveClassRingbufBusy := by
  rintro ⟨h, _, hc⟩
  simpa [commitHdr] using hc

theorem tramp_no_classB {t : Tramp} (h : TrampInv t) (hp : 0 < t.progs) : ¬ (t.refs = 0) := by
  intro hr
  simp only [TrampInv] at h
  omega

theorem wq_no_classA {o : WqObj} (h : WqSafe o) (hp : 0 < o.pending) : ¬ (o.rc = 0) := by
  intro hr
  have := wq_pending_live h hp
  omega

/-- Both safe showcase machines avoid their class invariant violations. -/
theorem showcase_safe_classes :
    (∀ o, WqReach o → ¬ (o.pending > 0 ∧ o.rc = 0)) ∧
      (∀ t, TrampInv t → ∀ hp : 0 < t.progs, t.refs ≠ 0) := by
  constructor
  · intro o h ⟨hp, hr⟩
    have := wqReach_no_uaf h hp
    omega
  · intro t h hp
    exact tramp_no_classB h hp

end Klean.Showcase
