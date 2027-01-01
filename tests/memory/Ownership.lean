import Solver.Machine.Memory.Ownership

open Solver.Core Solver.Machine.Memory

abbrev base : Platform :=
  ⟨.custom "t", .x86Tso, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def start : State base .x86Tso :=
  ⟨fun _ => ⟨(), (), (), ()⟩, fun _ => 0, empty (fun _ => 0) (fun _ _ => false),
    fun _ => (), (), (), ()⟩

/- Byte 0 is a lock and byte 1 the data it guards. The data is shared while the
lock is free and owned by the holder otherwise. -/
def lockNext (g : Option CpuId) : Label → Option CpuId
  | .vis (.atomicRMW c a _ old new _) =>
      if a = 0 then
        if g = none ∧ old = 0 ∧ new = 1 then some c
        else if g = some c ∧ new = 0 then none else g
      else g
  | _ => g

def guarded : Discipline where
  State := Option CpuId
  owner g a := if a = 1 then g else none
  next := lockNext
  handoff g l a changed := by
    cases g with
    | none => left; simp
    | some h =>
      right
      have data : a = 1 := by
        by_cases eq : a = 1
        · exact eq
        · simp [eq] at changed
      subst a
      refine ⟨h, by simp, ?_⟩
      cases l with
      | tau => exact (changed rfl).elim
      | vis ev =>
        cases ev with
        | atomicRMW c lock width old new order =>
          change c = h
          by_cases at0 : lock = 0
          · by_cases release : c = h ∧ new = 0
            · exact release.1
            · simp [lockNext, at0, Ne.symm, release, eq_comm (a := h)] at changed
          · simp [lockNext, at0] at changed
        | _ => exact (changed rfl).elim

def acquire (old : UInt64) : Label := .vis (.atomicRMW 0 0 1 old 1 .locked)
def write : Label := .vis (.memWrite 0 .normal 1 1 7 .none)
def release (old : UInt64) : Label := .vis (.atomicRMW 0 0 1 old 0 .locked)

/- A try-lock: the guarded write happens only if the lock was free. -/
def Allowed (tr : Trace) : Prop :=
  tr = [] ∨ (∃ u, tr = [acquire u]) ∨ tr = [acquire 0, write] ∨
    ∃ w, tr = [acquire 0, write, release w]

def tryLock : Program where
  allows := Allowed
  initial a b h := by
    rcases h with h | ⟨u, h⟩ | h | ⟨w, h⟩
    · exact .inl (List.append_eq_nil_iff.mp h).1
    all_goals
      rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all [Allowed]
      all_goals exact ⟨_, rfl⟩
  receptive a l v h := by
    rcases h with h | ⟨u, h⟩ | h | ⟨w, h⟩
    · simp at h
    all_goals
      rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h
    · subst l
      exact ⟨acquire v.toUInt64, ⟨1, rfl⟩, .inr (.inl ⟨_, rfl⟩)⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨write, rfl, .inr (.inr (.inl rfl))⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨release v.toUInt64, ⟨0, rfl⟩, .inr (.inr (.inr ⟨_, rfl⟩))⟩

theorem disciplined (t : Trace) (h : Allowed t) : guarded.Conforms none t := by
  rcases h with rfl | ⟨u, rfl⟩ | rfl | ⟨w, rfl⟩ <;>
    simp [Discipline.Conforms, guarded, lockNext, Permits, acquire, write, release]

/- The buffered execution holds the write back until it propagates. -/
theorem buffered_run : ∃ y, Steps (semantics base .x86Tso) start
    [acquire 0, write, .tau, release 1] y ∧ ∀ c, (y.memorySys : Queues).stores c = [] := by
  let s1 := commit (m := .x86Tso) start 0 0 1
  let s2 := issue s1 0 1 7
  let s3 : State base .x86Tso := { s2 with
    memory := put s2.memory 1 7
    memorySys := { (s2.memorySys : Queues) with stores := put (s2.memorySys : Queues).stores 0 [] } }
  have clean : (s3.memorySys : Queues).stores 0 = [] := by simp [s3, put]
  refine ⟨commit s3 0 0 0, ?_, fun c => ?_⟩
  · refine .step (Step.rmw (m := .x86Tso) (c := 0) (o := .locked) start trivial trivial 0 1 rfl)
      (.step (Step.store (c := 0) (dom := .normal) (o := .none) s1 trivial trivial 1 7 (by simp))
        (.step (Step.propagate (c := 0) (a := 1) (b := 7) (tail := []) s2 rfl ?_)
          (.single (Step.rmw (c := 0) (o := .locked) s3 trivial trivial 0 0 clean))))
    rfl
  · by_cases h : c = 0
    · subst c
      exact clean
    · simp [commit, s3, s2, s1, issue, put, h, start, empty]

theorem sequential_run : ∃ y, Steps (semantics base .sc) (flat start start.memory)
    [acquire 0, write, release 1] (flat y y.memory) := by
  obtain ⟨y, run, drained⟩ := buffered_run
  have result := (tso_sequential guarded tryLock none start y _ (fun _ => rfl)
    (fun t _ _ ok => disciplined t ok) run
    (show Allowed [acquire 0, write, release 1] from .inr (.inr (.inr ⟨1, rfl⟩)))).2 drained
  exact ⟨y, result⟩

/- Unsynchronised buffered stores to shared bytes, as in the store-buffering
litmus test, are outside the discipline. -/
example : ¬ Permits (fun _ => none) (.vis (.memWrite 0 .normal 2 1 1 .none)) := by
  simp [Permits]

example : ¬ Permits (guarded.owner (some 1)) write := by
  simp [Permits, write, guarded]
