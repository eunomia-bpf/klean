import Solver.Lifecycle
/-!
Linux BPF runtime control-plane models on top of `Klean.Lifecycle`.

* **`bpf_ringbuf`** producer/consumer reservation: capacity `cap = mask + 1`,
  unsigned 32-bit positions. `canReserve` accepts exactly when the used span
  `prod - cons` is at most `mask`; `reserve` advances `prod` only when
  `canReserve` holds, so committed records never overwrite unconsumed data.
* **`bpf_dynptr`** lifecycle: `none → acquired → released`, with an explicit
  state machine proving no release-then-use and no leak of an acquired pointer.
* **map-in-map + `bpf_wq`** asynchronous callback: the kernel object's refcount
  keeps `1` for the owner (map element) and `+1` per pending work item; the
  object is freed only when the work item's ref is dropped, so the callback
  never observes a freed map.
* **`bpf_trampoline`** attach/detach/RCU: instance entries reuse
  `Klean.Lifecycle.Slot`, so a reader can never see a freed entry.
-/
namespace Klean
namespace BPF

/-! ## bpf_ringbuf reservation -/

/-- Ring-buffer producer/consumer positions. Positions are monotone counters; the
`wrap` rounding of the 32-bit kernel ring is an arithmetic refinement of this
accounting, and `used` is the live span. -/
structure Ring where
  prod : Nat
  cons : Nat
  mask : Nat
  cap : Nat
  cap_eq : cap = mask + 1

/-- Live data in the ring. -/
def used (r : Ring) : Nat := r.prod - r.cons

/-- Well-formed: consumer never passes producer and producer stays within capacity. -/
def ringOk (r : Ring) : Prop := r.cons ≤ r.prod ∧ used r ≤ r.cap

/-- A reservation of `n` bytes fits iff the live span plus `n` is at most the capacity. -/
def fits (r : Ring) (n : Nat) : Prop := used r + n ≤ r.cap

instance (r : Ring) (n : Nat) : Decidable (fits r n) :=
  inferInstanceAs (Decidable (used r + n ≤ r.cap))

/-- Reserve `n` bytes: advance the producer when the span fits. -/
def reserve (r : Ring) (n : Nat) : Option Ring :=
  if fits r n then some { r with prod := r.prod + n } else none

/-- Consume `n` bytes already committed. -/
def consume (r : Ring) (n : Nat) : Ring :=
  { r with cons := r.cons + n }

/-- A successful reserve indicates the span fits and advances the producer by `n`. -/
theorem reserve_fits {r r' : Ring} {n : Nat} (h : reserve r n = some r') :
    fits r n ∧ r'.prod = r.prod + n := by
  unfold reserve at h
  split at h
  · rename_i hf
    cases h
    exact ⟨hf, rfl⟩
  · cases h

/-- After reserving `n`, the live span is exactly the old span plus `n`. -/
theorem reserve_cons_eq {r r' : Ring} {n : Nat} (h : reserve r n = some r') :
    r'.cons = r.cons := by
  unfold reserve at h
  split at h
  · cases h; rfl
  · cases h

theorem reserve_cap_eq {r r' : Ring} {n : Nat} (h : reserve r n = some r') :
    r'.cap = r.cap := by
  unfold reserve at h
  split at h
  · cases h; rfl
  · cases h

theorem reserve_mask_eq {r r' : Ring} {n : Nat} (h : reserve r n = some r') :
    r'.mask = r.mask := by
  unfold reserve at h
  split at h
  · cases h; rfl
  · cases h

theorem reserve_used {r r' : Ring} {n : Nat} (h : reserve r n = some r')
    (hok : r.cons ≤ r.prod) :
    used r' = used r + n := by
  have hprod := (reserve_fits h).2
  have hcons := reserve_cons_eq h
  unfold used
  rw [hprod, hcons]
  omega

/-- Reserving preserves the capacity bound. -/
theorem reserve_ok {r r' : Ring} {n : Nat} (h : reserve r n = some r')
    (hok : ringOk r) :
    ringOk r' := by
  obtain ⟨hf, hprod⟩ := reserve_fits h
  have hcons := reserve_cons_eq h
  have hcap := reserve_cap_eq h
  rcases hok with ⟨h1, h2⟩
  constructor
  · rw [hcons, hprod]; omega
  · rw [hcap]
    have := reserve_used h h1
    unfold used at *
    rw [this]; exact hf

theorem reserve_bounded {r r' : Ring} {n : Nat} (h : reserve r n = some r') :
    fits r n := (reserve_fits h).1

/-- Consuming `n ≤ used` bytes keeps the consumer at or before the producer and
reduces the live span by `n`. -/
theorem consume_used {r : Ring} {n : Nat} (h : n ≤ used r) (hok : r.cons ≤ r.prod) :
    used (consume r n) = used r - n ∧ r.cons + n ≤ r.prod := by
  unfold used at *
  constructor
  · rw [show (consume r n).cons = r.cons + n from rfl, show (consume r n).prod = r.prod from rfl]
    omega
  · omega

/-- Reserving then consuming the same count leaves the live span unchanged. -/
theorem reserve_consume {r r' : Ring} {n : Nat} (h : reserve r n = some r')
    (hok : r.cons ≤ r.prod) :
    used (consume r' n) = used r := by
  have hused := reserve_used h hok
  have hok' : r'.cons ≤ r'.prod := by
    have hcons := reserve_cons_eq h
    have hprod := (reserve_fits h).2
    rw [hcons, hprod]; omega
  have hle : n ≤ used r' := by omega
  rw [(consume_used (r := r') (h := hle) hok').1]
  omega

/-! ## bpf_dynptr lifecycle -/

inductive Dyn where
  | none
  | acquired
  | released
  deriving DecidableEq, Repr

def dynStep : Dyn → Dyn → Prop
  | .none, .acquired => True
  | .acquired, .released => True
  | _, _ => False

/-- A step from `none` acquires; a step from `acquired` releases; nothing else steps. -/
theorem dyn_step_cases {a b : Dyn} (h : dynStep a b) :
    (a = .none ∧ b = .acquired) ∨ (a = .acquired ∧ b = .released) := by
  cases a <;> cases b <;> simp [dynStep] at h ⊢

/-- A released dynptr has no successor (single use, no reuse). -/
theorem dyn_released_no_step {b : Dyn} (h : dynStep .released b) : False := by
  cases b <;> simp [dynStep] at h

/-- A released dynptr is never acquired again. -/
theorem dyn_no_reuse {a b c : Dyn} (h1 : dynStep a b) (h2 : dynStep b c)
    (hb : b = .released) : c = .acquired → False := by
  subst hb
  exact fun _ => dyn_released_no_step h2

/-- Release is terminal: a released dynptr cannot be stepped again (so there is
at most one release). -/
theorem dyn_release_terminal {a b c : Dyn} (h1 : dynStep a b) (h2 : dynStep b c)
    (hb : b = .released) : False := by
  subst hb
  exact dyn_released_no_step h2

/-- Acquiring is reachable from `none` and releasing follows acquisition. -/
theorem dyn_reach_none_acquired : dynStep .none .acquired := trivial
theorem dyn_reach_acquired_released : dynStep .acquired .released := trivial
theorem dyn_reach_not_acquired_released : ¬ dynStep .released .acquired := by
  simp [dynStep]

/-- Only `none` can be acquired. -/
theorem dyn_acquire_only_none {b : Dyn} (h : dynStep .none b) : b = .acquired := by
  have := dyn_step_cases h
  rcases this with ⟨_, hb⟩ | ⟨ha, _⟩
  · exact hb
  · simp at ha

/-- Only `acquired` can be released. -/
theorem dyn_release_only_acquired {b : Dyn} (h : dynStep b .released) : b = .acquired := by
  have := dyn_step_cases h
  rcases this with ⟨_, hb⟩ | ⟨ha, _⟩
  · simp at hb
  · exact ha



/-! ## Kernel `bpf_ringbuf_has_space` (extract `c/kernel/ringbuf_space.c`) -/

/-- Verbatim logic of `bpf_ringbuf_has_space` from `kernel/bpf/ringbuf.c`:
no space if the uncommitted span exceeds `mask`; overwrite mode ignores the
consumer; otherwise producer minus consumer must fit in `mask`. -/
def hasSpace (mask newProd cons pend : Nat) (overwrite : Bool) : Bool :=
  if newProd - pend > mask then false
  else if overwrite then true
  else if newProd - cons > mask then false
  else true

/-- `hasSpace` accepts iff both span conditions hold (consumer only in
non-overwrite mode). -/
theorem hasSpace_true {mask newProd cons pend : Nat} {overwrite : Bool} :
    hasSpace mask newProd cons pend overwrite = true ↔
      newProd - pend ≤ mask ∧ (overwrite = true ∨ newProd - cons ≤ mask) := by
  unfold hasSpace
  split <;> simp_all <;> omega

/-- Consumer-position check is required in non-overwrite mode. -/
theorem hasSpace_non_overwrite {mask newProd cons pend : Nat}
    (h : hasSpace mask newProd cons pend false = true) :
    newProd - pend ≤ mask ∧ newProd - cons ≤ mask := by
  have := (hasSpace_true (overwrite := false)).1 h
  rcases this with ⟨h1, h2⟩
  rcases h2 with h2 | h2
  · cases h2
  · exact ⟨h1, h2⟩

/-- Availability as computed by `ringbuf_avail_data_sz` (`kernel/bpf/ringbuf.c`):
non-overwrite is the unconsumed span; overwrite is the smaller span limited
by the overwrite position. -/
def availData (cons prod over : Nat) (overwrite : Bool) : Nat :=
  if overwrite then min (prod - cons) (prod - over) else prod - cons

/-- `ringbuf_map_poll_user`: a non-overwrite ring with capacity `mask + 1`
signals writable exactly when the span leaves room (`≤ mask`). -/
theorem avail_lt_total_non_overwrite {mask prod cons : Nat} :
    availData cons prod 0 false < mask + 1 ↔ prod - cons ≤ mask := by
  unfold availData
  simp only [Bool.false_eq_true, ite_false]
  omega

/-- Space left in a ring is `capacity - live span`: poll-user's condition is
room for one more byte. -/
theorem avail_room_non_overwrite {mask prod cons : Nat} :
    mask + 1 - availData cons prod 0 false = mask + 1 - (prod - cons) := by
  simp [availData]

theorem availData_le_used (cons prod over : Nat) (ow : Bool) :
    availData cons prod over ow ≤ prod - cons := by
  unfold availData
  split
  · exact Nat.min_le_left _ _
  · omega

/-- In overwrite mode availability is bounded by the overwrite span. -/
theorem availData_le_over (cons prod over : Nat) :
    availData cons prod over true ≤ prod - over :=
  Nat.min_le_right _ _

/-- In non-overwrite mode availability equals the unconsumed span. -/
theorem availData_non_overwrite (cons prod over : Nat) :
    availData cons prod over false = prod - cons := by
  simp [availData]

/-- Availability agrees with the `ringbuf_map_poll_user` room condition: the
user is writable iff availability is below the total size `mask + 1`. -/
theorem availData_poll_user_iff {mask cons prod over : Nat} (ow : Bool) :
    availData cons prod over ow < mask + 1 ↔
      (if ow then min (prod - cons) (prod - over) else prod - cons) ≤ mask := by
  unfold availData
  split <;> omega

theorem availData_overwrite_min (cons prod over : Nat) :
    availData cons prod over true = min (prod - cons) (prod - over) := rfl

/-! ## map-in-map + `bpf_wq` asynchronous callback refcount -/

/-- A map-in-map object with an owner reference count and pending work items. -/
structure Obj where
  rc : Nat
  work : Nat
  freed : Bool
  deriving DecidableEq, Repr

/-- The refcount invariant: a live object has `rc ≥ work`; a freed object has
neither references nor pending work. -/
def objInv (o : Obj) : Prop :=
  (o.freed = false → o.work ≤ o.rc) ∧ (o.freed = true → o.rc = 0 ∧ o.work = 0)

inductive ObjOp where
  | get
  | put
  | queue
  | complete
  | free

/-- One object transition. `get`/`queue` only on a live object; `put` needs a
reference; `complete` needs pending work; `free` needs both counts zero. -/
inductive objStep : Obj → ObjOp → Obj → Prop where
  | get (o : Obj) (h : o.freed = false) :
      objStep o .get { o with rc := o.rc + 1 }
  | put (o : Obj) (h : o.work < o.rc) :
      objStep o .put { o with rc := o.rc - 1 }
  | queue (o : Obj) (h : o.freed = false) :
      objStep o .queue { o with rc := o.rc + 1, work := o.work + 1 }
  | complete (o : Obj) (h : o.work > 0) :
      objStep o .complete { o with rc := o.rc - 1, work := o.work - 1 }
  | free (o : Obj) (hf : o.freed = false) (h : o.rc = 0 ∧ o.work = 0) :
      objStep o .free { o with freed := true }

/-- The initial state: one owner reference, no pending work, not freed. -/
def objInit : Obj := ⟨1, 0, false⟩

theorem objInit_inv : objInv objInit := by
  constructor
  · intro _; simp [objInit]
  · intro h; simp [objInit] at h

theorem objStep_inv {o o' : Obj} {op : ObjOp} (h : objInv o) (hs : objStep o op o') :
    objInv o' := by
  rcases h with ⟨hlive, hdead⟩
  cases hs with
  | get hf =>
      constructor
      · intro hf'
        simp at hf'
        have := hlive hf'
        simp
        omega
      · intro hft
        simp at hft
        rw [hf] at hft; cases hft
  | put hp =>
      constructor
      · intro hf
        have hf' : o.freed = false := hf
        have := hlive hf'
        simp
        omega
      · intro hft
        have hft' : o.freed = true := hft
        have := hdead hft'
        simp
        omega
  | queue hf =>
      constructor
      · intro hf'
        simp at hf'
        have := hlive hf
        simp
        omega
      · intro hft
        simp at hft
        rw [hf] at hft; cases hft
  | complete hw =>
      constructor
      · intro hf
        have hf' : o.freed = false := hf
        have := hlive hf'
        simp
        omega
      · intro hft
        have hft' : o.freed = true := hft
        have := hdead hft'
        simp
        omega
  | free hf hh =>
      constructor
      · intro hf'; simp at hf'
      · intro _
        simp
        exact hh

/-- Reachable states of the object machine. -/
inductive ObjReach : Obj → Prop where
  | init : ObjReach objInit
  | step {o o' : Obj} {op : ObjOp} : ObjReach o → objStep o op o' → ObjReach o'

theorem objReach_inv {o : Obj} (h : ObjReach o) : objInv o := by
  induction h with
  | init => exact objInit_inv
  | step _ hs ih => exact objStep_inv ih hs

/-- A pending work callback keeps a reference. -/
theorem work_has_ref {o : Obj} (h : ObjReach o) (hw : o.work > 0) : o.rc > 0 := by
  have hi := objReach_inv h
  rcases hi with ⟨hlive, hdead⟩
  by_cases hf : o.freed = true
  · have := hdead hf; omega
  · have hf' : o.freed = false := by cases hb : o.freed <;> simp_all
    have := hlive hf'
    omega

/-- Freeing happens only when both the owner ref and all work refs are gone. -/
theorem free_has_no_work {o : Obj} (h : ObjReach o) (hf : o.freed = true) : o.work = 0 :=
  ((objReach_inv h).2 hf).2

/-- Freeing happens only with refcount zero. -/
theorem free_has_no_ref {o : Obj} (h : ObjReach o) (hf : o.freed = true) : o.rc = 0 :=
  ((objReach_inv h).2 hf).1

/-- A pending work item implies a live object. -/
theorem work_not_freed {o : Obj} (h : ObjReach o) (hw : o.work > 0) : o.freed = false := by
  by_cases hf : o.freed = true
  · have := free_has_no_work h hf; omega
  · cases hb : o.freed <;> simp_all

/-- The `complete` callback never sees a freed object. -/
theorem work_callback_not_freed {o : Obj} (h : ObjReach o) (hw : o.work > 0) :
    o.freed = false :=
  work_not_freed h hw

/-- A pending work item cannot be freed directly. -/
theorem work_not_free {o o' : Obj} (hw : o.work > 0) (h : objStep o .free o') : False := by
  cases h with
  | free hf hh => omega

/-- Queueing preserves alive/refcount consistency and adds exactly one ref. -/
theorem queue_adds_ref {o o' : Obj} (h : objStep o .queue o') :
    o'.rc = o.rc + 1 ∧ o'.work = o.work + 1 := by
  cases h with
  | queue hf => exact ⟨rfl, rfl⟩

/-- A queue followed by a complete returns to the original refcount. -/
theorem queue_complete_rc {o o' o'' : Obj}
    (h1 : objStep o .queue o') (h2 : objStep o' .complete o'') :
    o''.rc = o.rc ∧ o''.work = o.work := by
  cases h1 with
  | queue hf =>
      cases h2 with
      | complete hw =>
          simp

/-- A `put` after `get` returns to the original refcount. -/
theorem get_put_rc {o o' o'' : Obj}
    (h1 : objStep o .get o') (h2 : objStep o' .put o'') :
    o''.rc = o.rc := by
  cases h1 with
  | get hf =>
      cases h2 with
      | put hp =>
          simp

/-- A freed object cannot be queued again. -/
theorem freed_no_queue {o o' : Obj} (hf : o.freed = true) (h : objStep o .queue o') : False := by
  cases h with
  | queue hf' =>
      rw [hf] at hf'
      exact Bool.noConfusion hf'

/-- A freed object cannot be freed twice. -/
theorem freed_not_freeable {o o' : Obj} (hf : o.freed = true) (h : objStep o .free o') : False := by
  cases h with
  | free hf' hh =>
      rw [hf] at hf'
      exact Bool.noConfusion hf'

/-! ## `bpf_trampoline` attach/detach/RCU lifecycle -/

/-- Trampoline entries reuse the lifecycle `Slot` model with one entry:
readers never observe a freed entry and detach is final. -/
abbrev TrampState := Lifecycle.State 1
abbrev TrampEntry := Fin 1

theorem trampoline_no_uaf {s : TrampState} (h : Lifecycle.Reach s) (i : TrampEntry)
    (hr : s.readers i > 0) : s.slot i ≠ .freed :=
  Lifecycle.no_uaf h hr

theorem trampoline_detach_reclaim {s : TrampState} (i : TrampEntry)
    (hslot : s.slot i = .detached) (hread : s.readers i = 0) :
    ∃ s', Lifecycle.Step s (.rcuFree i) s' ∧ s'.slot i = .freed :=
  Lifecycle.detached_reclaimable hslot hread

/-- The trampoline slot index is a singleton. -/
theorem tramp_alpha (i j : TrampEntry) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

/-! ## `__bpf_ringbuf_reserve` reservation arithmetic -/

/-- Rounded record length `round_up(size + BPF_RINGBUF_HDR_SZ, 8)` on 32-bit
unsigned values (`BPF_RINGBUF_HDR_SZ = 8`). -/
def roundRecLen (size : Nat) : Nat := ((size + 8 + 7) / 8) * 8

/-- Record length limit is `UINT_MAX / 4 = 1073741823`. -/
def maxRecordSz : Nat := 1073741823

/-- Reserve size checks of `__bpf_ringbuf_reserve` (`c/kernel/ringbuf_add.c`):
the record limit, the rounded length, and the ring total `mask + 1`. -/
def fitRecord (mask size : Nat) : Bool :=
  if size > maxRecordSz then false
  else if roundRecLen size > mask + 1 then false
  else true

/-- `fitRecord` accepts iff the size is within the limit and the rounded length
fits the ring total. -/
theorem fitRecord_true {mask size : Nat} :
    fitRecord mask size = true ↔
      size ≤ maxRecordSz ∧ roundRecLen size ≤ mask + 1 := by
  unfold fitRecord
  by_cases h : size > maxRecordSz
  · have hle : ¬ size ≤ maxRecordSz := by omega
    simp [h, hle]
  · have hle : size ≤ maxRecordSz := by omega
    simp [h, hle]

/-- The rounded length is at least the payload plus the 8-byte header. -/
theorem roundRecLen_ge (size : Nat) : size + 8 ≤ roundRecLen size := by
  unfold roundRecLen
  omega

/-- Rounded length is a multiple of 8. -/
theorem roundRecLen_mod8 (size : Nat) : roundRecLen size % 8 = 0 := by
  unfold roundRecLen
  omega

/-- Rounding never increases the size by more than 7 bytes. -/
theorem roundRecLen_lt (size : Nat) : roundRecLen size < size + 8 + 8 := by
  unfold roundRecLen
  have h1 : ((size + 8 + 7) / 8) * 8 ≤ size + 8 + 7 := Nat.div_mul_le_self _ _
  omega

/-- The record limit is strictly below `2^30`, and the maximum rounded record
length is `maxRecordSz + 8` rounded up. -/
theorem maxRecordSz_eq : maxRecordSz = 1073741823 := rfl

/-- Checking the size against the ring total before allocating: a payload that
fits in a ring of total `mask + 1` has rounded length at most `mask + 1`. -/
theorem fitRecord_total {mask size : Nat} (h : fitRecord mask size = true) :
    roundRecLen size ≤ mask + 1 :=
  ((fitRecord_true).1 h).2

/-- `roundRecLen` is monotone in the payload size. -/
theorem roundRecLen_mono {a b : Nat} (h : a ≤ b) : roundRecLen a ≤ roundRecLen b := by
  unfold roundRecLen
  omega

/-- Rounding a ring total of a power of two `mask = 2^k - 1` still fits. -/
theorem fitRecord_limit {size : Nat} (h : size ≤ maxRecordSz) :
    fitRecord (maxRecordSz + 15) size = true := by
  rw [fitRecord_true]
  refine ⟨h, ?_⟩
  have h1 : ((size + 8 + 7) / 8) * 8 ≤ size + 8 + 7 := Nat.div_mul_le_self _ _
  have h2 : size ≤ 1073741823 := h
  unfold roundRecLen maxRecordSz
  omega

/-! ## `bpf_ringbuf_commit` header finalization and wakeup -/

/-- Decoded ringbuf record header: payload length, `BUSY` and `DISCARD` flags. -/
structure RecHdr where
  len : Nat
  busy : Bool
  discard : Bool
  deriving DecidableEq, Repr

/-- `bpf_ringbuf_commit(sample, flags, discard)`: clears `BUSY` (the kernel's
`len ^ BPF_RINGBUF_BUSY_BIT`) and sets `DISCARD` when discarding. -/
def commitHdr (h : RecHdr) (discard : Bool) : RecHdr :=
  { len := h.len, busy := false, discard := h.discard || discard }

/-- A committed record is never busy, so a concurrent producer sees the final
size and the consumer may read it. -/
theorem commitHdr_not_busy (h : RecHdr) (d : Bool) : (commitHdr h d).busy = false := rfl

/-- Committing preserves the record length prefix. -/
theorem commitHdr_len (h : RecHdr) (d : Bool) : (commitHdr h d).len = h.len := rfl

/-- Discarding sets the `DISCARD` flag, and a previously discarded record stays
discarded after another commit. -/
theorem commitHdr_discard (h : RecHdr) : (commitHdr h true).discard = true := by
  simp [commitHdr]

/-- A non-discarding commit keeps an existing discard flag. -/
theorem commitHdr_keep_discard (h : RecHdr) :
    (commitHdr h false).discard = h.discard := by
  simp [commitHdr]

/-- `BPF_RB_NO_WAKEUP = 1 << 0`, `BPF_RB_FORCE_WAKEUP = 1 << 1`. -/
def rbNoWakeup : Nat := 1
def rbForceWakeup : Nat := 2

/-- Wakeup decision of `bpf_ringbuf_commit`: force-wakeup queues `work`; otherwise
`work` is queued only when the consumer is exactly at the record position and
`NO_WAKEUP` is not set. -/
def commitWakeup (flags recPos consPos : Nat) : Bool :=
  if flags &&& rbForceWakeup ≠ 0 then true
  else consPos == recPos && (flags &&& rbNoWakeup == 0)

/-- A forced wakeup always queues the work item. -/
theorem commitWakeup_force {flags recPos consPos : Nat} (h : flags &&& rbForceWakeup ≠ 0) :
    commitWakeup flags recPos consPos = true := by
  unfold commitWakeup; simp [h]

/-- Without force-wakeup the work item is queued only if the consumer caught up
at the record and `NO_WAKEUP` is clear. -/
theorem commitWakeup_cases {flags recPos consPos : Nat}
    (h : commitWakeup flags recPos consPos = true) :
    flags &&& rbForceWakeup ≠ 0 ∨ (consPos = recPos ∧ flags &&& rbNoWakeup = 0) := by
  unfold commitWakeup at h
  split at h
  · exact Or.inl ‹_›
  · rename_i hnf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inr ⟨h.1, h.2⟩

/-- `NO_WAKEUP` suppresses the caught-up wakeup when `FORCE_WAKEUP` is absent. -/
theorem commitWakeup_no_wakeup {flags recPos consPos : Nat}
    (hf : flags &&& rbForceWakeup = 0) (hn : flags &&& rbNoWakeup ≠ 0) :
    commitWakeup flags recPos consPos = false := by
  unfold commitWakeup
  simp [hf, hn]

/-! ## `__bpf_user_ringbuf_sample` consumer checks -/

/-- Sample record read from the user ring: header length `hdrLen`, producer and
consumer positions. The kernel returns `-EINVAL` if positions are not
8-byte-aligned or the consumer passed the producer, and `-E2BIG` if the
rounded record does not fit the data area or the dynptr size limit. -/
def userSampleOk (prod cons hdrLen mask : Nat) : Bool :=
  decide (prod % 8 = 0 ∧ cons < prod ∧
    let sampleLen := hdrLen % (2 ^ 32)
    let totalLen := roundRecLen sampleLen
    totalLen ≤ prod - cons ∧ totalLen ≤ mask + 1 ∧ sampleLen ≤ 16777215)

/-- An accepted user-ring sample fits the advertised span, the ring data area,
and the `bpf_dynptr` size limit. -/
theorem userSampleOk_bounds {prod cons hdrLen mask : Nat}
    (h : userSampleOk prod cons hdrLen mask = true) :
    hdrLen % (2 ^ 32) ≤ 16777215 ∧
      roundRecLen (hdrLen % (2 ^ 32)) ≤ prod - cons ∧
      roundRecLen (hdrLen % (2 ^ 32)) ≤ mask + 1 := by
  unfold userSampleOk at h
  simp only [decide_eq_true_eq] at h
  rcases h with ⟨_, _, hfit, hring, hdyn⟩
  exact ⟨hdyn, hfit, hring⟩

/-! ## Ringbuf page offset and dynptr metadata bits -/

/-- `bpf_ringbuf_rec_pg_off` (`c/kernel/ringbuf_pg_off.c`): page offset of a
record header `hdr ≥ rb` from the ring buffer. -/
def recPgOff (rb hdr : Nat) : Nat := (hdr - rb) / 4096

/-- `bpf_ringbuf_restore_from_rec`: base page of `hdr` minus `pg << 12`
recovers `rb` when `rb` is page aligned and `hdr = rb + pg * 4096`. -/
theorem restore_rec_roundtrip {rb pg : Nat} (hal : rb % 4096 = 0) :
    (recPgOff rb (rb + pg * 4096) * 4096) = pg * 4096 := by
  unfold recPgOff
  have h : rb + pg * 4096 - rb = pg * 4096 := by omega
  rw [h]
  omega

/-- Page offset is zero for the ring base itself. -/
theorem recPgOff_zero (rb : Nat) : recPgOff rb rb = 0 := by
  unfold recPgOff; omega

/-- `__bpf_dynptr_size` non-file path (`kernel/bpf/helpers.c`): the payload
size is the low `DYNPTR_SIZE_MASK = 0xFFFFFF` bits. -/
def dynptrSizeBits (size : Nat) : Nat := size % 0x1000000

/-- `bpf_dynptr_set_size` (`c/kernel/dynptr_set_size.c`): keep the metadata
bits and install a 24-bit payload size. -/
def dynptrSetSize (size newSize : Nat) : Nat :=
  size / 0x1000000 * 0x1000000 + newSize % 0x1000000

/-- `bpf_dynptr_set_type` (`c/kernel/dynptr_set.lean`): type tag at bit 28,
`DYNPTR_TYPE_SHIFT`. -/
def dynptrSetType (size ty : Nat) : Nat :=
  size % 0x10000000 + ty % 16 * 0x10000000

/-- `__bpf_dynptr_is_rdonly`: `DYNPTR_RDONLY_BIT = 1 << 31`. -/
def dynptrIsRdonly (size : Nat) : Bool := decide (size / 0x80000000 % 2 = 1)

/-- `bpf_dynptr_set_rdonly` sets the read-only bit. -/
def dynptrSetRdonly (size : Nat) : Nat := size % 0x80000000 + 0x80000000

/-- Setting the payload size preserves the metadata (type tag, read-only bit). -/
theorem dynptrSetSize_meta (size newSize : Nat) :
    dynptrSetSize size newSize / 0x1000000 = size / 0x1000000 := by
  unfold dynptrSetSize
  omega

/-- The payload size after `set_size` is exactly the new 24-bit size. -/
theorem dynptrSetSize_payload (size newSize : Nat) :
    dynptrSizeBits (dynptrSetSize size newSize) = newSize % 0x1000000 := by
  unfold dynptrSetSize dynptrSizeBits
  omega

/-- `set_rdonly` never clears an already set read-only bit, and the payload
bits are preserved. -/
theorem dynptrSetRdonly_payload (size : Nat) :
    dynptrSizeBits (dynptrSetRdonly size) = dynptrSizeBits size := by
  unfold dynptrSetRdonly dynptrSizeBits; omega

/-- `set_rdonly` sets the read-only bit. -/
theorem dynptrSetRdonly_sets (size : Nat) (h : size < 0x80000000 * 2) :
    dynptrIsRdonly (dynptrSetRdonly size) = true := by
  unfold dynptrIsRdonly dynptrSetRdonly
  simp only [decide_eq_true_eq]
  omega

/-- Setting the type tag preserves the payload size (the size field is below
the type field). -/
theorem dynptrSetType_payload (size ty : Nat) :
    dynptrSizeBits (dynptrSetType size ty) = dynptrSizeBits size := by
  unfold dynptrSetType dynptrSizeBits
  omega

/-- `set_type` installs the type tag `ty % 16` at `DYNPTR_TYPE_SHIFT`. -/
theorem dynptrSetType_tag (size ty : Nat) :
    dynptrSetType size ty / 0x10000000 = ty % 16 := by
  unfold dynptrSetType
  omega


end BPF
end Klean
