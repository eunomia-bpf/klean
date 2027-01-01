import Solver.Machine.Memory.Lock

/-! Two processors hand one byte over through a plain-store unlock. -/
open Solver.Core Solver.Machine.Memory

namespace LockTest

abbrev Q : Platform :=
  ⟨.x86_64, .x86Tso, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

/-- Byte 0 is a lock which protects byte 1. -/
def layout : Lock.Layout where
  isLock a := a == 0
  guard a := if a = 1 then some 0 else none
  guard_lock a l h := by
    split at h
    · cases h; rfl
    · cases h
  lock_unguarded l h := by
    have : l = 0 := by simpa using h
    simp [this]

def start : State Q .x86Tso :=
  { cpus := fun _ => ⟨(), (), (), ()⟩
    memory := fun _ => 0
    memorySys := empty (fun _ => 0) (fun _ _ => false)
    devices := fun _ => ()
    irq := ()
    iommu := ()
    bus := () }

def lock (c : CpuId) : Label := .vis (.atomicRMW c 0 1 0 1 .locked)
def unlock (c : CpuId) : Label := .vis (.memWrite c .normal 0 1 0 .none)
def write (c : CpuId) (v : UInt64) : Label := .vis (.memWrite c .normal 1 1 v .none)
def load (c : CpuId) (v : UInt64) : Label := .vis (.memRead c .normal 1 1 v .none)

/-- The first unlock is still buffered when it is issued; the second processor
can only lock after both stores reach memory. -/
def handover : Trace :=
  [lock 0, write 0 7, unlock 0, .tau, .tau, lock 1, load 1 7, unlock 1]

theorem runs : ∃ t, Steps (semantics Q .x86Tso) start handover t := by
  refine ⟨_, .step (Step.rmw (P := Q) (m := .x86Tso) (c := 0) (o := .locked) start trivial trivial 0 1 rfl)
    (.step (Step.store (P := Q) (m := .x86Tso) (c := 0) (dom := .normal) (o := .none) _ trivial trivial 1 7 (by simp))
    (.step (Step.store (P := Q) (m := .x86Tso) (c := 0) (dom := .normal) (o := .none) _ trivial trivial 0 0 (by simp))
    (.step (Step.propagate (P := Q) (m := .x86Tso) (c := 0) (a := 1) (b := 7) (tail := [(0, 0)]) _ rfl rfl)
    (.step (Step.propagate (P := Q) (m := .x86Tso) (c := 0) (a := 0) (b := 0) (tail := []) _ rfl rfl)
    (.step (Step.rmw (P := Q) (m := .x86Tso) (c := 1) (o := .locked) _ trivial trivial 0 1 rfl)
    (.step (Step.load (P := Q) (m := .x86Tso) (c := 1) (dom := .normal) (o := .none) _ trivial trivial 1)
    (.single (Step.store (P := Q) (m := .x86Tso) (c := 1) (dom := .normal) (o := .none) _ trivial trivial 0 0
      (by simp)))))))))⟩

theorem conforms : Lock.Conforms layout ⟨fun _ => none, start.memory⟩ handover := by
  simp [handover, lock, unlock, write, load, Lock.Conforms, Lock.Permitted, Lock.next,
    layout, put]

/-- The generic theorem applies to this execution. -/
theorem latest : Lock.Latest layout ⟨fun _ => none, start.memory⟩ handover := by
  obtain ⟨t, run⟩ := runs
  exact (Lock.satisfied Lock.Frame.processor start (fun _ => rfl) (fun _ _ => rfl)).traceOk
    _ _ run conforms

/-- A stale protected read is not a conforming execution's observation. -/
theorem stale_rejected :
    ¬ Lock.Latest layout ⟨fun _ => none, start.memory⟩
      [lock 0, write 0 7, unlock 0, lock 1, load 1 0] := by
  simp [lock, unlock, write, load, Lock.Latest, Lock.Observes, Lock.next, layout, put]

/-- Without the lock a second processor does read the old byte. -/
theorem unlocked_stale :
    ∃ t, Steps (semantics Q .x86Tso) start [write 0 7, load 1 0] t :=
  ⟨_, .step (Step.store (P := Q) (m := .x86Tso) (c := 0) (dom := .normal) (o := .none) start trivial trivial 1 7 (by simp))
    (.single (Step.load (P := Q) (m := .x86Tso) (c := 1) (dom := .normal) (o := .none) _ trivial trivial 1))⟩

end LockTest
