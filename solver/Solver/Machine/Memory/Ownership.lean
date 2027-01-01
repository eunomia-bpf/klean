import Solver.Machine.Memory

/-! Store-buffer executions under an ownership discipline. A discipline is a
ghost automaton over visible events which assigns each byte to one processor or
to everybody. Buffered stores are allowed only to owned bytes, and a processor
gives a byte up only at an event which empties its buffer. If every sequentially
consistent execution of a program obeys the discipline, every x86-TSO execution
of that program has the same visible trace as a sequentially consistent one.
The result covers the processor rules of `Memory.Step`; device ordering is a
separate model. A plain buffered store to a shared byte is rejected. -/
namespace Solver.Machine.Memory
open Solver.Core

/-- Fences which wait for the issuing processor's store buffer. -/
def fenceDrains : MemOrder → Bool
  | .seqCst | .smpMb | .hwFence | .mfence | .dmaWmb => true
  | _ => false

/-- The event leaves the store buffer of processor `c` empty. -/
def Drains (c : CpuId) : Label → Prop
  | .vis (.atomicRMW d ..) => d = c
  | .vis (.memWrite d _ _ _ _ o) => d = c ∧ o = .seqCst
  | .vis (.fence d o) => d = c ∧ fenceDrains o = true
  | _ => False

/-- Access rights under an ownership map. `none` marks a shared byte. The
condition ignores the data carried by the event. -/
def Permits (owner : PhysAddr → Option CpuId) : Label → Prop
  | .vis (.memRead c _ a _ _ _) => owner a = none ∨ owner a = some c
  | .vis (.memWrite c _ a _ _ o) =>
      owner a = some c ∨ (o = .seqCst ∧ owner a = none)
  | .vis (.atomicRMW c a _ _ _ _) => owner a = none ∨ owner a = some c
  | _ => True

structure Discipline where
  State : Type
  owner : State → PhysAddr → Option CpuId
  next : State → Label → State
  /-- Shared bytes may be claimed by anyone; an owned byte changes hands only
  when its owner's buffer is empty. -/
  handoff : ∀ g l a, owner (next g l) a ≠ owner g a →
    owner g a = none ∨ ∃ c, owner g a = some c ∧ Drains c l

def Discipline.Conforms (D : Discipline) : D.State → Trace → Prop
  | _, [] => True
  | g, l :: ls => Permits (D.owner g) l ∧ D.Conforms (D.next g l) ls

/-- A fixed assignment of bytes to processors. -/
def Discipline.static (owner : PhysAddr → Option CpuId) : Discipline :=
  ⟨Unit, fun _ => owner, fun _ _ => (), fun _ _ _ h => (h rfl).elim⟩

def visible (tr : Trace) : Trace := tr.filter (· != .tau)

/-- `Answers v l l'`: `l'` is the access `l` with observed byte `v`. An update
may compute a different new byte from it. -/
def Answers (v : UInt8) : Label → Label → Prop
  | .vis (.memRead c dom a w _ o), l' => l' = .vis (.memRead c dom a w v.toUInt64 o)
  | .vis (.atomicRMW c a w _ _ o), l' =>
      ∃ new : UInt8, l' = .vis (.atomicRMW c a w v.toUInt64 new.toUInt64 o)
  | l, l' => l' = l

/-- A set of finite visible traces. A program cannot refuse the value which the
memory system returns to one of its reads. -/
structure Program where
  allows : Trace → Prop
  initial : ∀ a b, allows (a ++ b) → allows a
  receptive : ∀ a l v, allows (a ++ [l]) → ∃ l', Answers v l l' ∧ allows (a ++ [l'])

def Program.after (P : Program) (l : Label) (_ : P.allows [l]) : Program where
  allows tr := P.allows (l :: tr)
  initial a b ok := P.initial (l :: a) b ok
  receptive a l' v ok := P.receptive (l :: a) l' v ok

variable {Q : Platform}

/-- The sequentially consistent state with the same processor and device state
and the given memory contents. -/
def flat (x : State Q .x86Tso) (ram : PhysicalMemory) : State Q .sc :=
  { cpus := fun c => ⟨(x.cpus c).arch, (x.cpus c).control, (x.cpus c).tlb, (x.cpus c).pending⟩
    memory := ram
    memorySys := { (x.memorySys : Queues) with stores := fun _ => [] }
    devices := x.devices
    irq := x.irq
    iommu := x.iommu
    bus := x.bus }

/-- Pending stores target owned bytes, and every processor entitled to a byte
observes its sequentially consistent value. -/
structure Coherent (D : Discipline) (g : D.State) (x : State Q .x86Tso)
    (ram : PhysicalMemory) : Prop where
  pending : ∀ c a b, (a, b) ∈ (x.memorySys : Queues).stores c → D.owner g a = some c
  reads : ∀ c a, (D.owner g a = none ∨ D.owner g a = some c) → read x c a = ram a

private theorem overlay_absent (a : PhysAddr) (ws : List Write) (v : UInt8)
    (h : ∀ b, (a, b) ∉ ws) :
    ws.foldl (fun b w => if w.1 = a then w.2 else b) v = v := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih =>
    have ne : w.1 ≠ a := fun eq => h w.2 (by rw [← eq]; exact List.mem_cons_self ..)
    rw [List.foldl_cons, ite_eq_right ne]
    exact ih v (fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem read_clean (x : State Q .x86Tso) (c : CpuId) (a : PhysAddr)
    (h : ∀ b, (a, b) ∉ (x.memorySys : Queues).stores c) : read x c a = x.memory a := by
  simp only [read, ite_true]
  exact overlay_absent a _ _ h

/-- Empty buffers and an arbitrary discipline state are coherent. -/
theorem Coherent.empty (D : Discipline) (g : D.State) (x : State Q .x86Tso)
    (h : ∀ c, (x.memorySys : Queues).stores c = []) : Coherent D g x x.memory :=
  ⟨fun c a b mem => by simp [h] at mem,
   fun c a _ => read_clean x c a (by simp [h])⟩

/-- With all buffers drained the physical memory is the sequentially consistent one. -/
theorem Coherent.memory_eq {D : Discipline} {g : D.State} {x : State Q .x86Tso}
    {ram : PhysicalMemory} (h : Coherent D g x ram)
    (empty : ∀ c, (x.memorySys : Queues).stores c = []) : ram = x.memory := by
  funext a
  have key : ∀ c, (D.owner g a = none ∨ D.owner g a = some c) → ram a = x.memory a :=
    fun c ok => (h.reads c a ok).symm.trans (read_clean x c a (by simp [empty]))
  cases ho : D.owner g a with
  | none => exact key 0 (.inl ho)
  | some c => exact key c (.inr ho)

/-- A byte with no owner, or whose owner is drained, has no pending store. -/
private theorem Coherent.settled {D : Discipline} {g : D.State} {x : State Q .x86Tso}
    {ram : PhysicalMemory} (h : Coherent D g x ram) {a : PhysAddr}
    (free : D.owner g a = none ∨
      ∃ c, D.owner g a = some c ∧ (x.memorySys : Queues).stores c = []) :
    ∀ k b, (a, b) ∉ (x.memorySys : Queues).stores k := by
  intro k b mem
  have own := h.pending k a b mem
  rcases free with none | ⟨c, owned, empty⟩
  · simp [none] at own
  · rw [owned] at own
    cases own
    simp [empty] at mem

private theorem Coherent.retag {D : Discipline} {g : D.State} {x : State Q .x86Tso}
    {ram : PhysicalMemory} {l : Label} (h : Coherent D g x ram)
    (drained : ∀ c, Drains c l → (x.memorySys : Queues).stores c = []) :
    Coherent D (D.next g l) x ram := by
  have moved : ∀ a, D.owner (D.next g l) a ≠ D.owner g a →
      (D.owner g a = none ∨
        ∃ c, D.owner g a = some c ∧ (x.memorySys : Queues).stores c = []) := by
    intro a ne
    rcases D.handoff g l a ne with free | ⟨c, owned, drain⟩
    · exact .inl free
    · exact .inr ⟨c, owned, drained c drain⟩
  refine ⟨fun c a b mem => ?_, fun k a ok => ?_⟩
  · by_cases same : D.owner (D.next g l) a = D.owner g a
    · rw [same]
      exact h.pending c a b mem
    · exact (h.settled (moved a same) c b mem).elim
  · by_cases same : D.owner (D.next g l) a = D.owner g a
    · exact h.reads k a (same ▸ ok)
    · have free := moved a same
      have clean := h.settled free
      have old : ∃ c, D.owner g a = none ∨ D.owner g a = some c := by
        rcases free with none | ⟨c, owned, _⟩
        · exact ⟨0, .inl none⟩
        · exact ⟨c, .inr owned⟩
      obtain ⟨c, entitled⟩ := old
      rw [read_clean x k a (clean k), ← read_clean x c a (clean c)]
      exact h.reads c a entitled

/-- A direct write by `c` to a byte with no other pending writer. -/
private theorem Coherent.commit {D : Discipline} {g : D.State} {x : State Q .x86Tso}
    {ram : PhysicalMemory} (h : Coherent D g x ram) {c : CpuId} {a : PhysAddr} {b : UInt8}
    (empty : (x.memorySys : Queues).stores c = [])
    (right : D.owner g a = none ∨ D.owner g a = some c) :
    Coherent D g (commit x c a b) (put ram a b) := by
  have clean : ∀ k v, (a, v) ∉ (x.memorySys : Queues).stores k := by
    apply h.settled
    rcases right with none | owned
    · exact .inl none
    · exact .inr ⟨c, owned, empty⟩
  refine ⟨h.pending, fun k a' ok => ?_⟩
  by_cases same : a' = a
  · subst a'
    refine (read_clean (Memory.commit x c a b) k a (clean k)).trans ?_
    simp [Memory.commit, put]
  · have old := h.reads k a' ok
    simpa [read, Memory.commit, put, same] using old

private theorem Coherent.buffer {D : Discipline} {g : D.State} {x : State Q .x86Tso}
    {ram : PhysicalMemory} (h : Coherent D g x ram) {c : CpuId} {a : PhysAddr} {b : UInt8}
    (owned : D.owner g a = some c) : Coherent D g (issue x c a b) (put ram a b) := by
  refine ⟨fun k a' v mem => ?_, fun k a' ok => ?_⟩
  · simp only [issue, ite_true, put] at mem
    split at mem
    · next eq =>
      subst k
      rcases List.mem_append.mp mem with old | new
      · exact h.pending c a' v old
      · cases List.mem_singleton.mp new
        exact owned
    · exact h.pending k a' v mem
  · by_cases same : a' = a
    · subst a'
      have : k = c := by
        rcases ok with none | own
        · simp [owned] at none
        · rw [owned] at own
          exact (Option.some.inj own).symm
      subst k
      simp [(tso_forward x c a b).1, put]
    · have old := h.reads k a' ok
      have keep : read (issue x c a b) k a' = read x k a' := by
        by_cases kc : k = c
        · subst k
          simp [read, issue, put, List.foldl_append, Ne.symm same]
        · simp [read, issue, put, kc]
      simpa [keep, put, same] using old

private theorem Coherent.propagate {D : Discipline} {g : D.State} {x : State Q .x86Tso}
    {ram : PhysicalMemory} (h : Coherent D g x ram) {c : CpuId} {a : PhysAddr} {b : UInt8}
    {tail : List Write} (fifo : (x.memorySys : Queues).stores c = (a, b) :: tail) :
    Coherent D g
      { x with
        memory := put x.memory a b
        memorySys := { (x.memorySys : Queues) with
          stores := put (x.memorySys : Queues).stores c tail } } ram := by
  have owned : D.owner g a = some c := h.pending c a b (by rw [fifo]; exact List.mem_cons_self ..)
  refine ⟨fun k a' v mem => ?_, fun k a' ok => ?_⟩
  · simp only [put] at mem
    split at mem
    · next eq =>
      subst k
      exact h.pending c a' v (by rw [fifo]; exact List.mem_cons_of_mem _ mem)
    · exact h.pending k a' v mem
  · have old := h.reads k a' ok
    by_cases kc : k = c
    · subst k
      simpa [read, put, fifo, eq_comm] using old
    · have ne : a' ≠ a := by
        intro eq
        subst a'
        rcases ok with none | own
        · simp [owned] at none
        · rw [owned] at own
          exact kc (Option.some.inj own).symm
      simpa [read, put, kc, ne] using old

/-- A visible buffered step. The sequentially consistent state accepts every
answer to the same access, with the same access rights; a permitted step is
matched exactly. -/
def Matched (D : Discipline) (g : D.State) (x y : State Q .x86Tso) (l : Label)
    (ram : PhysicalMemory) : Prop :=
  (∃ v, ∀ l', Answers v l l' → (∃ z, Step Q .sc (flat x ram) l' z) ∧
    (Permits (D.owner g) l' → Permits (D.owner g) l)) ∧
  (Permits (D.owner g) l → ∃ ram', Step Q .sc (flat x ram) l (flat y ram') ∧
    Coherent D (D.next g l) y ram')

/-- Each buffered step is a hidden propagation or a `Matched` visible step. -/
theorem step_simulation {D : Discipline} {g : D.State} {x y : State Q .x86Tso} {l : Label}
    {ram : PhysicalMemory} (h : Coherent D g x ram) (step : Step Q .x86Tso x l y) :
    (l = .tau ∧ flat y ram = flat x ram ∧ Coherent D g y ram) ∨
    (l ≠ .tau ∧ Matched D g x y l ram) := by
  cases step with
  | propagate _ _ fifo => exact .inl ⟨rfl, rfl, h.propagate fifo⟩
  | publish _ dev => cases dev
  | postWrite _ dev => cases dev
  | complete _ dev => cases dev
  | mmioRead _ dev => cases dev
  | @load c dom o _ _ ok a =>
    have sc : Step Q .sc (flat x ram) (.vis (.memRead c dom a 1 (ram a).toUInt64 o)) (flat x ram) :=
      Step.load (flat x ram) trivial ok a
    refine .inr ⟨by simp, ⟨ram a, fun l' answer => ?_⟩, fun right => ?_⟩
    · cases answer
      exact ⟨⟨_, sc⟩, id⟩
    · have seen : read x c a = ram a := h.reads c a right
      rw [seen]
      exact ⟨ram, sc, h.retag (fun _ drain => drain.elim)⟩
  | @store c dom o _ _ ok a b drain =>
    have sc : Step Q .sc (flat x ram) (.vis (.memWrite c dom a 1 b.toUInt64 o))
        (flat (if o = .seqCst then commit x c a b else issue x c a b) (put ram a b)) := by
      have raw : Step Q .sc (flat x ram) (.vis (.memWrite c dom a 1 b.toUInt64 o))
          (if o = .seqCst then commit (flat x ram) c a b else issue (flat x ram) c a b) :=
        Step.store (flat x ram) trivial ok a b (fun _ => rfl)
      have eq : (if o = .seqCst then commit (flat x ram) c a b else issue (flat x ram) c a b) =
          flat (if o = .seqCst then commit x c a b else issue x c a b) (put ram a b) := by
        by_cases strong : o = .seqCst <;> simp [strong, commit, issue, flat]
      exact eq ▸ raw
    refine .inr ⟨by simp, ⟨0, fun l' answer => ?_⟩, fun right => ⟨put ram a b, sc, ?_⟩⟩
    · cases answer
      exact ⟨⟨_, sc⟩, id⟩
    · by_cases strong : o = .seqCst
      · simp only [strong, ite_true]
        have empty := drain strong
        have rights : D.owner g a = none ∨ D.owner g a = some c :=
          right.elim .inr (fun p => .inl p.2)
        exact (h.commit empty rights).retag (fun d dr => by
          obtain ⟨rfl, _⟩ := dr
          exact empty)
      · simp only [strong, ite_false]
        have owned : D.owner g a = some c := right.resolve_right (fun p => strong p.1)
        exact (h.buffer owned).retag (fun _ dr => (strong dr.2).elim)
  | @rmw c o _ _ ok a b drain =>
    have sc : ∀ new : UInt8, Step Q .sc (flat x ram)
        (.vis (.atomicRMW c a 1 (ram a).toUInt64 new.toUInt64 o)) (commit (flat x ram) c a new) :=
      fun new => Step.rmw (flat x ram) trivial ok a new rfl
    refine .inr ⟨by simp, ⟨ram a, fun l' answer => ?_⟩, fun right => ?_⟩
    · obtain ⟨new, rfl⟩ := answer
      exact ⟨⟨_, sc new⟩, id⟩
    · have seen : x.memory a = ram a :=
        (read_clean x c a (by simp [drain])).symm.trans (h.reads c a right)
      have eq : commit (flat x ram) c a b = flat (commit x c a b) (put ram a b) := by
        simp [commit, flat]
      rw [seen]
      exact ⟨put ram a b, eq ▸ sc b, (h.commit drain right).retag (fun d dr => by
        cases dr
        exact drain)⟩
  | @fence c o _ _ ready =>
    have sc : Step Q .sc (flat x ram) (.vis (.fence c o)) (flat x ram) := by
      refine Step.fence (flat x ram) trivial ?_
      cases o <;> first
        | exact ready
        | exact rfl
        | exact ⟨rfl, ready.2⟩
    refine .inr ⟨by simp, ⟨0, fun l' answer => ?_⟩, fun _ => ⟨ram, sc, ?_⟩⟩
    · cases answer
      exact ⟨⟨_, sc⟩, id⟩
    · refine h.retag (fun d dr => ?_)
      obtain ⟨rfl, strong⟩ := dr
      cases o <;> first
        | exact ready
        | exact ready.1
        | cases strong

/-- Ownership discipline established on sequentially consistent executions
transfers every buffered execution of the program to one of them. -/
theorem tso_simulation (D : Discipline) (P : Program) (g : D.State)
    (x y : State Q .x86Tso) (ram : PhysicalMemory) (tr : Trace)
    (coherent : Coherent D g x ram)
    (disciplined : ∀ t z, Steps (semantics Q .sc) (flat x ram) t z → P.allows t →
      D.Conforms g t)
    (run : Steps (semantics Q .x86Tso) x tr y) (program : P.allows (visible tr)) :
    ∃ g' ram', Steps (semantics Q .sc) (flat x ram) (visible tr) (flat y ram') ∧
      D.Conforms g (visible tr) ∧ Coherent D g' y ram' := by
  induction run generalizing g ram P with
  | refl s => exact ⟨g, ram, .refl _, trivial, coherent⟩
  | @step s mid last l tail first _ ih =>
    rcases step_simulation coherent first with ⟨silent, kept, next⟩ | ⟨shown, ⟨v, any⟩, exactStep⟩
    · have same : visible (l :: tail) = visible tail := by simp [visible, silent]
      rw [same] at program ⊢
      rw [← kept] at disciplined ⊢
      exact ih P g ram next disciplined program
    · have shape : visible (l :: tail) = l :: visible tail := by simp [visible, shown]
      rw [shape] at program ⊢
      have head : P.allows [l] := P.initial [l] (visible tail) program
      obtain ⟨l', answer, allowed⟩ := P.receptive [] l v head
      obtain ⟨⟨z, other⟩, rights⟩ := any l' answer
      have right : Permits (D.owner g) l :=
        rights (disciplined [l'] z (Steps.single other) allowed).1
      obtain ⟨ram', sc, next⟩ := exactStep right
      have tailOk : ∀ t z, Steps (semantics Q .sc) (flat mid ram') t z →
          (P.after l head).allows t → D.Conforms (D.next g l) t := by
        intro t z more ok
        exact (disciplined (l :: t) z (.step sc more) ok).2
      obtain ⟨g', ram'', rest, conforms, final⟩ := ih (P.after l head) _ ram' next tailOk program
      exact ⟨g', ram'', .step sc rest, ⟨right, conforms⟩, final⟩

/-- From empty buffers: a trace property of all sequentially consistent
executions of a disciplined program holds for its buffered executions. A final
state with empty buffers is itself sequentially consistent. -/
theorem tso_sequential (D : Discipline) (P : Program) (g : D.State)
    (x y : State Q .x86Tso) (tr : Trace)
    (start : ∀ c, (x.memorySys : Queues).stores c = [])
    (disciplined : ∀ t z, Steps (semantics Q .sc) (flat x x.memory) t z → P.allows t →
      D.Conforms g t)
    (run : Steps (semantics Q .x86Tso) x tr y) (program : P.allows (visible tr)) :
    (∃ ram, Steps (semantics Q .sc) (flat x x.memory) (visible tr) (flat y ram)) ∧
    ((∀ c, (y.memorySys : Queues).stores c = []) →
      Steps (semantics Q .sc) (flat x x.memory) (visible tr) (flat y y.memory)) := by
  obtain ⟨g', ram, sc, _, coherent⟩ := tso_simulation D P g x y x.memory tr
    (Coherent.empty D g x start) disciplined run program
  exact ⟨⟨ram, sc⟩, fun empty => coherent.memory_eq empty ▸ sc⟩

end Solver.Machine.Memory
