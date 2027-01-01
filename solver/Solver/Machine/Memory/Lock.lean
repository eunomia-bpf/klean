import Solver.Core.Contract
import Solver.Machine.Memory

/-! Locks on x86-TSO whose release is a plain store. A lock is a byte taken by a
locked update from zero and released by storing zero, which may stay buffered
after the holder has left the critical section. The premises are local to one
processor: it touches protected bytes only while it holds their lock. The
conclusion is that the next successful update finds no buffered store to the
lock or its bytes, and that every protected read returns the latest protected
write in trace order. Holders are processors, so reentry by an interrupt handler
on the same processor is a separate obligation. -/
namespace Solver.Machine.Memory.Lock
open Solver.Core

/-- Which bytes are locks, and which lock protects each other byte. Bytes with
neither role are unconstrained. -/
structure Layout where
  isLock : PhysAddr → Bool
  guard : PhysAddr → Option PhysAddr
  guard_lock : ∀ a l, guard a = some l → isLock l = true
  lock_unguarded : ∀ l, isLock l = true → guard l = none

/-- Proof state computed from the visible trace alone. -/
structure Ghost where
  holder : PhysAddr → Option CpuId
  value : PhysAddr → UInt8

variable (D : Layout)

def next (g : Ghost) : Label → Ghost
  | .vis (.memWrite _ _ a _ v _) =>
    if D.isLock a then { g with holder := put g.holder a none }
    else { g with value := put g.value a v.toUInt8 }
  | .vis (.atomicRMW c a _ old new _) =>
    if D.isLock a then
      if old = 0 ∧ new ≠ 0 then { g with holder := put g.holder a (some c) } else g
    else { g with value := put g.value a new.toUInt8 }
  | _ => g

/-- The obligation of the processor issuing an event. A lock byte is written
only by its holder releasing it, and updated only to acquire it or to leave it
unchanged. Plain reads of a lock byte are unrestricted. -/
def Permitted (g : Ghost) : Label → Prop
  | .vis (.memRead c _ a _ _ _) => ∀ l, D.guard a = some l → g.holder l = some c
  | .vis (.memWrite c _ a _ v _) =>
    (D.isLock a = true → g.holder a = some c ∧ v = 0) ∧
      ∀ l, D.guard a = some l → g.holder l = some c
  | .vis (.atomicRMW c a _ old new _) =>
    (D.isLock a = true → (old = 0 ∧ new ≠ 0) ∨ new = old) ∧
      ∀ l, D.guard a = some l → g.holder l = some c
  | _ => True

/-- A protected observation is the value of the latest protected write. -/
def Observes (g : Ghost) : Label → Prop
  | .vis (.memRead _ _ a _ v _) => D.guard a ≠ none → v = (g.value a).toUInt64
  | .vis (.atomicRMW _ a _ old _ _) => D.guard a ≠ none → old = (g.value a).toUInt64
  | _ => True

def Conforms : Ghost → Trace → Prop
  | _, [] => True
  | g, l :: ls => Permitted D g l ∧ Conforms (next D g l) ls

def Latest : Ghost → Trace → Prop
  | _, [] => True
  | g, l :: ls => Observes D g l ∧ Latest (next D g l) ls

/-- The byte is the lock or one of the bytes it protects. -/
def Covers (l a : PhysAddr) : Prop := a = l ∨ D.guard a = some l

def Clean (l : PhysAddr) (ws : List Write) : Prop := ∀ a b, (a, b) ∈ ws → ¬ Covers D l a

variable {Q : Platform}

def buffer (x : State Q .x86Tso) (c : CpuId) : List Write := (x.memorySys : Queues).stores c

/-- A lock is held, free with nothing buffered, or released by a store which is
still in its last holder's buffer behind that holder's protected stores. -/
inductive LockState (x : State Q .x86Tso) (l : PhysAddr) : Option CpuId → Prop where
  | held (c : CpuId) (taken : x.memory l ≠ 0) (own : ∀ b, (l, b) ∉ buffer x c)
      (others : ∀ d, d ≠ c → Clean D l (buffer x d)) : LockState x l (some c)
  | free (zero : x.memory l = 0) (clean : ∀ d, Clean D l (buffer x d)) : LockState x l none
  | releasing (c : CpuId) (pre post : List Write) (taken : x.memory l ≠ 0)
      (split : buffer x c = pre ++ (l, 0) :: post) (before : ∀ b, (l, b) ∉ pre)
      (after : Clean D l post) (others : ∀ d, d ≠ c → Clean D l (buffer x d)) :
      LockState x l none

structure Inv (g : Ghost) (x : State Q .x86Tso) : Prop where
  locks : ∀ l, D.isLock l = true → LockState D x l (g.holder l)
  settled : ∀ a, D.guard a ≠ none → (∀ c b, (a, b) ∉ buffer x c) → x.memory a = g.value a
  pending : ∀ a, D.guard a ≠ none → ∀ c b, (a, b) ∈ buffer x c → read x c a = g.value a

variable {D}

private theorem overlay (a : PhysAddr) (ws : List Write) (v : UInt8)
    (h : ∀ b, (a, b) ∉ ws) : ws.foldl (fun b w => if w.1 = a then w.2 else b) v = v := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih =>
    have ne : w.1 ≠ a := fun eq => h w.2 (by rw [← eq]; exact List.mem_cons_self ..)
    rw [List.foldl_cons, ite_eq_right ne]
    exact ih v (fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem read_eq (x : State Q .x86Tso) (c : CpuId) (a : PhysAddr) :
    read x c a = (buffer x c).foldl (fun b w => if w.1 = a then w.2 else b) (x.memory a) := by
  simp [read, buffer]

private theorem read_clean (x : State Q .x86Tso) (c : CpuId) (a : PhysAddr)
    (h : ∀ b, (a, b) ∉ buffer x c) : read x c a = x.memory a := by
  rw [read_eq]
  exact overlay a _ _ h

theorem Inv.initial (x : State Q .x86Tso) (drained : ∀ c, buffer x c = [])
    (unlocked : ∀ l, D.isLock l = true → x.memory l = 0) :
    Inv D ⟨fun _ => none, x.memory⟩ x := by
  refine ⟨fun l lock => .free (unlocked l lock) (fun d a b mem => ?_), fun _ _ _ => rfl,
    fun a _ c b mem => ?_⟩
  · simp [drained] at mem
  · simp [drained] at mem

/-- Only a holder, or the processor draining its release, buffers a covered byte. -/
private theorem LockState.sole {x : State Q .x86Tso} {l : PhysAddr} {h : Option CpuId}
    (s : LockState D x l h) {c : CpuId} {a : PhysAddr} {b : UInt8}
    (mem : (a, b) ∈ buffer x c) (covered : Covers D l a) :
    ∀ d, d ≠ c → Clean D l (buffer x d) := by
  intro d ne
  cases s with
  | held e _ _ others =>
    by_cases same : c = e
    · exact others d (same ▸ ne)
    · exact (others c same a b mem covered).elim
  | free _ clean => exact (clean c a b mem covered).elim
  | releasing e _ _ _ _ _ _ others =>
    by_cases same : c = e
    · exact others d (same ▸ ne)
    · exact (others c same a b mem covered).elim

/-- A holder reads the latest protected value, through its buffer or from RAM. -/
theorem Inv.holder_reads {g : Ghost} {x : State Q .x86Tso} (inv : Inv D g x)
    {a l : PhysAddr} {c : CpuId} (guarded : D.guard a = some l) (held : g.holder l = some c) :
    read x c a = g.value a := by
  have guarded' : D.guard a ≠ none := by simp [guarded]
  by_cases mine : ∃ b, (a, b) ∈ buffer x c
  · obtain ⟨b, mem⟩ := mine
    exact inv.pending a guarded' c b mem
  have own : ∀ b, (a, b) ∉ buffer x c := fun b mem => mine ⟨b, mem⟩
  rw [read_clean x c a own]
  refine inv.settled a guarded' (fun d b mem => ?_)
  have state := inv.locks l (D.guard_lock a l guarded)
  rw [held] at state
  cases state with
  | held _ _ _ others =>
    by_cases same : d = c
    · exact own b (same ▸ mem)
    · exact others d same a b mem (.inr guarded)

/-- Mutual exclusion on the store-buffer machine: a locked update which sees
zero finds no holder, no buffered release and no buffered protected store. -/
theorem Inv.acquire_free {g : Ghost} {x : State Q .x86Tso} (inv : Inv D g x)
    {l : PhysAddr} (lock : D.isLock l = true) (zero : x.memory l = 0) :
    g.holder l = none ∧ ∀ c, Clean D l (buffer x c) := by
  have state := inv.locks l lock
  generalize g.holder l = h at state ⊢
  cases state with
  | held _ taken => exact (taken zero).elim
  | free _ clean => exact ⟨rfl, clean⟩
  | releasing _ _ _ taken => exact (taken zero).elim

/-- The same lock state after changes which keep its byte and which buffered
stores cover it. -/
private theorem LockState.frame {x y : State Q .x86Tso} {l : PhysAddr} {h : Option CpuId}
    (s : LockState D x l h) (byte : y.memory l = x.memory l)
    (same : ∀ d, buffer y d = buffer x d) : LockState D y l h := by
  cases s with
  | held c taken own others =>
    exact .held c (byte ▸ taken) (fun b => same c ▸ own b) (fun d ne => same d ▸ others d ne)
  | free zero clean => exact .free (byte.trans zero) (fun d => same d ▸ clean d)
  | releasing c pre post taken split before after others =>
    exact .releasing c pre post (byte ▸ taken) ((same c).trans split) before after
      (fun d ne => same d ▸ others d ne)

/-- A store to a byte outside the lock's cover, appended to one buffer. -/
private theorem LockState.append {x y : State Q .x86Tso} {l a : PhysAddr} {h : Option CpuId}
    {c : CpuId} {b : UInt8} (s : LockState D x l h) (outside : ¬ Covers D l a)
    (byte : y.memory l = x.memory l) (grown : buffer y c = buffer x c ++ [(a, b)])
    (same : ∀ d, d ≠ c → buffer y d = buffer x d) : LockState D y l h := by
  have ne : l ≠ a := fun eq => outside (.inl eq.symm)
  have extend : ∀ ws, Clean D l ws → Clean D l (ws ++ [(a, b)]) := by
    intro ws clean a' b' mem
    rcases List.mem_append.mp mem with old | new
    · exact clean a' b' old
    · cases List.mem_singleton.mp new
      exact outside
  have keep : ∀ d, Clean D l (buffer x d) → Clean D l (buffer y d) := by
    intro d clean
    by_cases eq : d = c
    · subst d
      exact grown ▸ extend _ clean
    · exact same d eq ▸ clean
  cases s with
  | held e taken own others =>
    refine .held e (byte ▸ taken) (fun v mem => ?_) (fun d nd => keep d (others d nd))
    by_cases eq : e = c
    · subst e
      rw [grown] at mem
      rcases List.mem_append.mp mem with old | new
      · exact own v old
      · exact ne (congrArg Prod.fst (List.mem_singleton.mp new))
    · exact own v (same e eq ▸ mem)
  | free zero clean => exact .free (byte.trans zero) (fun d => keep d (clean d))
  | releasing e pre post taken split before after others =>
    by_cases eq : e = c
    · subst e
      exact .releasing c pre (post ++ [(a, b)]) (byte ▸ taken)
        (by rw [grown, split]; simp) before (extend _ after) (fun d nd => keep d (others d nd))
    · exact .releasing e pre post (byte ▸ taken) ((same e eq).trans split) before after
        (fun d nd => keep d (others d nd))

/-- An immediate write outside the lock's cover. -/
private theorem LockState.write {x : State Q .x86Tso} {l a : PhysAddr} {h : Option CpuId}
    (s : LockState D x l h) (outside : ¬ Covers D l a) (c : CpuId) (b : UInt8) :
    LockState D (commit x c a b) l h :=
  s.frame (by
    have ne : l ≠ a := fun eq => outside (.inl eq.symm)
    simp [commit, put, ne]) (fun _ => rfl)

private theorem LockState.store {x : State Q .x86Tso} {l a : PhysAddr} {h : Option CpuId}
    (s : LockState D x l h) (outside : ¬ Covers D l a) (c : CpuId) (b : UInt8) :
    LockState D (issue x c a b) l h :=
  s.append (c := c) (b := b) outside (by simp [issue])
    (by simp [buffer, issue, put]) (fun d ne => by simp [buffer, issue, put, ne])

private theorem outside_of_lock {a l : PhysAddr} (lock : D.isLock a = true) (ne : l ≠ a) :
    ¬ Covers D l a := by
  rintro (eq | guarded)
  · exact ne eq.symm
  · rw [D.lock_unguarded a lock] at guarded
    cases guarded

private theorem outside_of_data {a l : PhysAddr} (lock : D.isLock l = true)
    (data : D.isLock a ≠ true) (other : D.guard a ≠ some l) : ¬ Covers D l a := by
  rintro (eq | guarded)
  · exact data (eq ▸ lock)
  · exact other guarded

/-- Buffering or committing data keeps every lock state. The writer holds the
lock of a protected byte. -/
private theorem Inv.locks_data {g : Ghost} {x y : State Q .x86Tso} (inv : Inv D g x)
    {a : PhysAddr} {c : CpuId} {b : UInt8} (data : D.isLock a ≠ true)
    (held : ∀ l, D.guard a = some l → g.holder l = some c)
    (shape : y = issue x c a b ∨ (buffer x c = [] ∧ y = commit x c a b)) :
    ∀ l, D.isLock l = true → LockState D y l (g.holder l) := by
  intro l lock
  have state := inv.locks l lock
  by_cases mine : D.guard a = some l
  · have ne : l ≠ a := fun eq => data (eq ▸ lock)
    rw [held l mine] at state ⊢
    cases state with
    | held _ taken own others =>
      rcases shape with rfl | ⟨_, rfl⟩
      · refine .held c (by simpa [issue] using taken) (fun v mem => ?_) (fun d nd => ?_)
        · simp only [buffer, issue, put, ite_true] at mem
          rcases List.mem_append.mp mem with old | new
          · exact own v old
          · exact ne (congrArg Prod.fst (List.mem_singleton.mp new))
        · simpa [buffer, issue, put, nd] using others d nd
      · exact .held c (by simpa [commit, put, ne] using taken) own others
  · have outside := outside_of_data lock data mine
    rcases shape with rfl | ⟨_, rfl⟩
    · exact state.store outside c b
    · exact state.write outside c b

private theorem Inv.data {g : Ghost} {x y : State Q .x86Tso} (inv : Inv D g x)
    {a : PhysAddr} {c : CpuId} {b : UInt8} (data : D.isLock a ≠ true)
    (held : ∀ l, D.guard a = some l → g.holder l = some c)
    (shape : y = issue x c a b ∨ (buffer x c = [] ∧ y = commit x c a b)) :
    Inv D { g with value := put g.value a b } y := by
  refine ⟨inv.locks_data data held shape, fun a' guarded none => ?_,
    fun a' guarded d v mem => ?_⟩
  · by_cases eq : a' = a
    · subst a'
      rcases shape with rfl | ⟨_, rfl⟩
      · exact (none c b (by simp [buffer, issue, put])).elim
      · simp [commit, put]
    · have old : ∀ d v, (a', v) ∉ buffer x d := by
        intro d v mem
        rcases shape with rfl | ⟨_, rfl⟩
        · refine none d v ?_
          by_cases dc : d = c
          · subst d
            simp [buffer, issue, put]
            exact .inl mem
          · simpa [buffer, issue, put, dc] using mem
        · exact none d v mem
      have memory : y.memory a' = x.memory a' := by
        rcases shape with rfl | ⟨_, rfl⟩
        · simp [issue]
        · simp [commit, put, eq]
      simpa [memory, put, eq] using inv.settled a' guarded old
  · by_cases eq : a' = a
    · subst a'
      cases lock : D.guard a with
      | none => exact (guarded lock).elim
      | some l =>
        have state := inv.locks l (D.guard_lock a l lock)
        rw [held l lock] at state
        have others : ∀ e, e ≠ c → ∀ u, (a, u) ∉ buffer x e := by
          intro e ne u m
          cases state with
          | held _ _ _ others => exact others e ne a u m (.inr lock)
        rcases shape with rfl | ⟨empty, rfl⟩
        · by_cases dc : d = c
          · subst d
            simp [put, (tso_forward x c a b).1]
          · exact (others d dc v (by simpa [buffer, issue, put, dc] using mem)).elim
        · by_cases dc : d = c
          · subst d
            change (a, v) ∈ buffer x c at mem
            simp [empty] at mem
          · exact (others d dc v mem).elim
    · have old : (a', v) ∈ buffer x d := by
        rcases shape with rfl | ⟨_, rfl⟩
        · by_cases dc : d = c
          · subst d
            simp [buffer, issue, put] at mem
            exact mem.resolve_right (fun h => eq h.1)
          · simpa [buffer, issue, put, dc] using mem
        · exact mem
      have same : read y d a' = read x d a' := by
        rcases shape with rfl | ⟨_, rfl⟩
        · by_cases dc : d = c
          · subst d
            simp [read, issue, put, List.foldl_append, Ne.symm eq]
          · simp [read, issue, put, dc]
        · simp [read, commit, put, eq]
      simpa [same, put, eq] using inv.pending a' guarded d v old

/-- A lock byte is never protected, so its writes leave protected values alone. -/
private theorem Inv.values_lock {g : Ghost} {x y : State Q .x86Tso} (inv : Inv D g x)
    {a : PhysAddr} (lock : D.isLock a = true)
    (memory : ∀ a', a' ≠ a → y.memory a' = x.memory a')
    (entries : ∀ a', a' ≠ a → ∀ d v, ((a', v) ∈ buffer y d ↔ (a', v) ∈ buffer x d))
    (reads : ∀ a', a' ≠ a → ∀ d, read y d a' = read x d a') :
    (∀ a', D.guard a' ≠ none → (∀ c b, (a', b) ∉ buffer y c) → y.memory a' = g.value a') ∧
    (∀ a', D.guard a' ≠ none → ∀ c b, (a', b) ∈ buffer y c → read y c a' = g.value a') := by
  have ne : ∀ a', D.guard a' ≠ none → a' ≠ a :=
    fun a' guarded eq => guarded (eq ▸ D.lock_unguarded a lock)
  refine ⟨fun a' guarded none => ?_, fun a' guarded c b mem => ?_⟩
  · rw [memory a' (ne a' guarded)]
    exact inv.settled a' guarded
      (fun c b mem => none c b ((entries a' (ne a' guarded) c b).mpr mem))
  · rw [reads a' (ne a' guarded)]
    exact inv.pending a' guarded c b ((entries a' (ne a' guarded) c b).mp mem)

private theorem Inv.release {g : Ghost} {x y : State Q .x86Tso} (inv : Inv D g x)
    {a : PhysAddr} {c : CpuId} (lock : D.isLock a = true) (held : g.holder a = some c)
    (shape : y = issue x c a 0 ∨ (buffer x c = [] ∧ y = commit x c a 0)) :
    Inv D { g with holder := put g.holder a none } y := by
  have state := inv.locks a lock
  rw [held] at state
  have values := inv.values_lock (y := y) lock
    (fun a' ne => by
      rcases shape with rfl | ⟨_, rfl⟩
      · simp [issue]
      · simp [commit, put, ne])
    (fun a' ne d v => by
      rcases shape with rfl | ⟨_, rfl⟩
      · by_cases dc : d = c
        · subst d
          simp [buffer, issue, put, ne]
        · simp [buffer, issue, put, dc]
      · exact Iff.rfl)
    (fun a' ne d => by
      rcases shape with rfl | ⟨_, rfl⟩
      · by_cases dc : d = c
        · subst d
          simp [read, issue, put, List.foldl_append, Ne.symm ne]
        · simp [read, issue, put, dc]
      · simp [read, commit, put, ne])
  refine ⟨fun l isl => ?_, values.1, values.2⟩
  by_cases eq : l = a
  · subst l
    simp only [put, ite_true]
    cases state with
    | held _ taken own others =>
      rcases shape with rfl | ⟨empty, rfl⟩
      · refine .releasing c (buffer x c) [] (by simpa [issue] using taken)
          (by simp [buffer, issue, put]) own (fun _ _ mem => by simp at mem) (fun d nd => ?_)
        simpa [buffer, issue, put, nd] using others d nd
      · refine .free (by simp [commit, put]) (fun d => ?_)
        change Clean D a (buffer x d)
        by_cases dc : d = c
        · subst d
          intro a' b' mem
          simp [empty] at mem
        · exact others d dc
  · simp only [put, ite_eq_right eq]
    have outside := outside_of_lock lock eq
    rcases shape with rfl | ⟨_, rfl⟩
    · exact (inv.locks l isl).store outside c 0
    · exact (inv.locks l isl).write outside c 0

private theorem Inv.acquire {g : Ghost} {x : State Q .x86Tso} (inv : Inv D g x)
    {a : PhysAddr} {c : CpuId} {b : UInt8} (lock : D.isLock a = true)
    (empty : buffer x c = []) (zero : x.memory a = 0) (nonzero : b ≠ 0) :
    Inv D { g with holder := put g.holder a (some c) } (commit x c a b) := by
  have values := inv.values_lock (y := commit x c a b) lock
    (fun a' ne => by simp [commit, put, ne]) (fun _ _ _ _ => Iff.rfl)
    (fun a' ne d => by simp [read, commit, put, ne])
  refine ⟨fun l isl => ?_, values.1, values.2⟩
  by_cases eq : l = a
  · subst l
    simp only [put, ite_true]
    have clean := (inv.acquire_free lock zero).2
    refine .held c (by simp [commit, put, nonzero]) (fun v mem => ?_) (fun d _ => clean d)
    change (a, v) ∈ buffer x c at mem
    simp [empty] at mem
  · simp only [put, ite_eq_right eq]
    exact (inv.locks l isl).write (outside_of_lock lock eq) c b

private theorem Inv.propagate {g : Ghost} {x : State Q .x86Tso} (inv : Inv D g x)
    {c : CpuId} {a : PhysAddr} {b : UInt8} {tail : List Write}
    (fifo : buffer x c = (a, b) :: tail) :
    Inv D g
      { x with
        memory := put x.memory a b
        memorySys := { (x.memorySys : Queues) with
          stores := put (x.memorySys : Queues).stores c tail } } := by
  generalize ydef : ({ x with
        memory := put x.memory a b
        memorySys := { (x.memorySys : Queues) with
          stores := put (x.memorySys : Queues).stores c tail } } : State Q .x86Tso) = y
  have mine : buffer y c = tail := by simp [← ydef, buffer, put]
  have theirs : ∀ d, d ≠ c → buffer y d = buffer x d := by
    intro d ne
    simp [← ydef, buffer, put, ne]
  have memory : y.memory = put x.memory a b := by simp [← ydef]
  have head : (a, b) ∈ buffer x c := by simp [fifo]
  have shrink : ∀ d u, u ∈ buffer y d → u ∈ buffer x d := by
    intro d u mem
    by_cases dc : d = c
    · subst d
      rw [mine] at mem
      rw [fifo]
      exact List.mem_cons_of_mem _ mem
    · exact theirs d dc ▸ mem
  have forward : ∀ a', read y c a' = read x c a' := by
    intro a'
    rw [read_eq, read_eq, mine, fifo, memory, List.foldl_cons]
    simp [put, eq_comm]
  have keep : ∀ l d, Clean D l (buffer x d) → Clean D l (buffer y d) :=
    fun l d clean a' b' mem => clean a' b' (shrink d _ mem)
  refine ⟨fun l lock => ?_, fun a' guarded none => ?_, fun a' guarded d v mem => ?_⟩
  · have state := inv.locks l lock
    generalize g.holder l = h at state ⊢
    cases state with
    | held e taken own others =>
      have ne : l ≠ a := by
        intro eq
        by_cases ec : c = e
        · exact own b (ec ▸ eq ▸ head)
        · exact others c ec a b head (.inl eq.symm)
      exact .held e (by simpa [memory, put, ne] using taken)
        (fun u mem => own u (shrink e _ mem)) (fun d nd => keep l d (others d nd))
    | free zero clean =>
      have ne : l ≠ a := fun eq => clean c a b head (.inl eq.symm)
      exact .free (by simpa [memory, put, ne] using zero) (fun d => keep l d (clean d))
    | releasing e pre post taken split before after others =>
      by_cases ec : e = c
      · subst e
        rw [fifo] at split
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at split
          obtain ⟨⟨al, b0⟩, rest⟩ := split
          subst a b post
          refine .free (by simp [memory, put]) (fun d => ?_)
          by_cases dc : d = c
          · subst d
            exact mine ▸ after
          · exact keep l d (others d dc)
        | cons w pre =>
          simp only [List.cons_append, List.cons.injEq] at split
          obtain ⟨first, rest⟩ := split
          have ne : l ≠ a := by
            intro eq
            exact before b (by simp [← first, eq])
          exact .releasing c pre post (by simpa [memory, put, ne] using taken)
            (mine.trans rest) (fun u m => before u (List.mem_cons_of_mem _ m)) after
            (fun d nd => keep l d (others d nd))
      · have ne : l ≠ a := fun eq => others c (Ne.symm ec) a b head (.inl eq.symm)
        exact .releasing e pre post (by simpa [memory, put, ne] using taken)
          ((theirs e ec).trans split) before after (fun d nd => keep l d (others d nd))
  · by_cases eq : a' = a
    · subst a'
      have clean : ∀ u, (a, u) ∉ buffer y c := none c
      rw [← read_clean y c a clean, forward]
      exact inv.pending a guarded c b head
    · have old : ∀ d u, (a', u) ∉ buffer x d := by
        intro d u m
        by_cases dc : d = c
        · subst d
          rw [fifo] at m
          rcases List.mem_cons.mp m with first | rest
          · exact eq (congrArg Prod.fst first)
          · exact none c u (mine.symm ▸ rest)
        · exact none d u ((theirs d dc).symm ▸ m)
      simpa [memory, put, eq] using inv.settled a' guarded old
  · have before := shrink d _ mem
    by_cases dc : d = c
    · subst d
      rw [forward]
      exact inv.pending a' guarded c v before
    · have eq : a' ≠ a := by
        intro eq
        subst a'
        cases lock : D.guard a with
        | none => exact guarded lock
        | some l =>
          exact (inv.locks l (D.guard_lock a l lock)).sole head (.inr lock) d dc a v before
            (.inr lock)
      have same : read y d a' = read x d a' := by
        rw [read_eq, read_eq, theirs d dc, memory]
        simp [put, eq]
      rw [same]
      exact inv.pending a' guarded d v before

/-- One permitted processor step preserves the invariant and observes the
latest protected value. -/
theorem Inv.step {g : Ghost} {x y : State Q .x86Tso} {l : Label} (inv : Inv D g x)
    (step : Step Q .x86Tso x l y) (ok : Permitted D g l) :
    Observes D g l ∧ Inv D (next D g l) y := by
  cases step with
  | load _ _ _ a =>
    refine ⟨fun guarded => ?_, inv⟩
    cases lock : D.guard a with
    | none => exact (guarded lock).elim
    | some k => rw [inv.holder_reads lock (ok k lock)]
  | @store c _ o _ _ _ a b drain =>
    refine ⟨trivial, ?_⟩
    have shape : ∀ v : UInt8, v = b →
        (if o = MemOrder.seqCst then commit x c a b else issue x c a b) = issue x c a v ∨
        (buffer x c = [] ∧
          (if o = MemOrder.seqCst then commit x c a b else issue x c a b) = commit x c a v) := by
      intro v eq
      subst v
      by_cases sc : o = .seqCst
      · exact .inr ⟨drain sc, ite_eq_left sc⟩
      · exact .inl (ite_eq_right sc)
    by_cases lock : D.isLock a = true
    · obtain ⟨held, zero⟩ := ok.1 lock
      have zero : b = 0 := UInt8.toUInt64_inj.mp (by simpa using zero)
      simp only [next, lock, ite_true]
      exact inv.release lock held (shape 0 zero.symm)
    · simp only [next, ite_eq_right lock, UInt8.toUInt8_toUInt64]
      exact inv.data lock ok.2 (shape b rfl)
  | propagate _ _ fifo => exact ⟨trivial, inv.propagate fifo⟩
  | @rmw c _ _ _ _ a b drain =>
    have empty : buffer x c = [] := drain
    constructor
    · intro guarded
      cases lock : D.guard a with
      | none => exact (guarded lock).elim
      | some k =>
        have read := inv.holder_reads lock (ok.2 k lock)
        rw [read_clean x c a (by simp [empty])] at read
        rw [read]
    by_cases lock : D.isLock a = true
    · simp only [next, lock, ite_true]
      split
      · next taken =>
        have zero : x.memory a = 0 := UInt8.toUInt64_inj.mp (by simpa using taken.1)
        have nonzero : b ≠ 0 := by
          rintro rfl
          exact taken.2 rfl
        exact inv.acquire lock empty zero nonzero
      · next other =>
        have same : b = x.memory a :=
          UInt8.toUInt64_inj.mp ((ok.1 lock).resolve_left other)
        have idle : commit x c a b = x := by
          have keep : put x.memory a b = x.memory := by
            funext j
            by_cases eq : j = a <;> simp [put, eq, same]
          change ({ x with memory := put x.memory a b } : State Q .x86Tso) = x
          rw [keep]
        rw [idle]
        exact inv
    · simp only [next, ite_eq_right lock, UInt8.toUInt8_toUInt64]
      exact inv.data lock ok.2 (.inr ⟨empty, rfl⟩)
  | fence => exact ⟨trivial, inv⟩
  | _ => contradiction

/-- Steps of a larger machine are processor memory steps, or leave the store
buffers and all lock-covered bytes alone. Interrupt control, translation and
device activity on other memory compose through the second case. -/
def Frame (D : Layout) (M : MachineSemantics (platform Q .x86Tso)) : Prop :=
  ∀ s l t, M.step s l t → Step Q .x86Tso s l t ∨
    ((∀ d, buffer t d = buffer s d) ∧
      (∀ a, (D.isLock a = true ∨ D.guard a ≠ none) → t.memory a = s.memory a) ∧
      ∀ e, l = .vis e → e.category ≠ .cpuMem)

theorem Frame.processor : Frame D (semantics Q .x86Tso) := fun _ _ _ step => .inl step

private theorem Inv.unrelated {g : Ghost} {x y : State Q .x86Tso} {l : Label} (inv : Inv D g x)
    (same : ∀ d, buffer y d = buffer x d)
    (memory : ∀ a, (D.isLock a = true ∨ D.guard a ≠ none) → y.memory a = x.memory a)
    (other : ∀ e, l = .vis e → e.category ≠ .cpuMem) :
    Permitted D g l ∧ Observes D g l ∧ Inv D (next D g l) y := by
  have quiet : Permitted D g l ∧ Observes D g l ∧ next D g l = g := by
    cases l with
    | tau => exact ⟨trivial, trivial, rfl⟩
    | vis e =>
      have ne := other e rfl
      cases e <;> first | exact ⟨trivial, trivial, rfl⟩ | exact (ne rfl).elim
  refine ⟨quiet.1, quiet.2.1, quiet.2.2.symm ▸ ?_⟩
  refine ⟨fun k lock => (inv.locks k lock).frame (memory k (.inl lock)) same,
    fun a guarded none => ?_, fun a guarded c b mem => ?_⟩
  · rw [memory a (.inr guarded)]
    exact inv.settled a guarded (fun c b mem => none c b (same c ▸ mem))
  · have reads : read y c a = read x c a := by
      rw [read_eq, read_eq, same c, memory a (.inr guarded)]
    rw [reads]
    exact inv.pending a guarded c b (same c ▸ mem)

/-- Every execution whose processors keep the lock discipline reads protected
bytes as sequential consistency would, and ends in the invariant. -/
theorem sound {M : MachineSemantics (platform Q .x86Tso)} (frame : Frame D M)
    {x y : State Q .x86Tso} {tr : Trace} (run : Steps M x tr y) {g : Ghost}
    (inv : Inv D g x) (ok : Conforms D g tr) :
    Latest D g tr ∧ Inv D (tr.foldl (next D) g) y := by
  induction run generalizing g with
  | refl => exact ⟨trivial, inv⟩
  | @step s t _ l _ step _ ih =>
    have one : Observes D g l ∧ Inv D (next D g l) t := by
      rcases frame s l t step with processor | ⟨same, memory, other⟩
      · exact inv.step processor ok.1
      · exact (inv.unrelated same memory other).2
    have rest := ih one.2 ok.2
    exact ⟨⟨one.1, rest.1⟩, rest.2⟩

/-- The discipline implies the latest-value property on every execution. -/
def contract (D : Layout) (start : State Q .x86Tso) : Contract (platform Q .x86Tso) where
  pre s := s = start
  post _ := True
  rely _ _ := True
  guarantee _ _ := True
  traceSafe tr := Conforms D ⟨fun _ => none, start.memory⟩ tr →
    Latest D ⟨fun _ => none, start.memory⟩ tr

theorem satisfied {M : MachineSemantics (platform Q .x86Tso)} (frame : Frame D M)
    (start : State Q .x86Tso) (drained : ∀ c, buffer start c = [])
    (unlocked : ∀ l, D.isLock l = true → start.memory l = 0) :
    ContractSatisfied M start (contract D start) where
  initPre := rfl
  stepGuar _ _ _ _ _ := trivial
  reachPost _ _ := trivial
  traceOk _ _ run ok := (sound frame run (Inv.initial start drained unlocked) ok).1

end Solver.Machine.Memory.Lock
