import Solver.Lifecycle.Region
import Solver.Machine.Memory.Snapshot

namespace Klean.Lifecycle.Snapshot
open Solver.Core Solver.Machine Memory.Snapshot Reception

variable {P : Platform} {m : Memory.MemoryModel} {N : Nat}
  {M : MachineSemantics (System P m)} {ports : Interrupt.Ports (Memory.platform P m)}
  {a : Accounting (System P m) N} {pending : MachineState (System P m) → List Transfer}
  {r : Memory.Region} {vs vectors : List Nat} {script : Trace}

/-- Frozen bytes retain both observations through any prefix before
the matching return. The two observations need not equal each other. -/
theorem frozen (impl : Implementation M ports a pending) (dma : Memory.TransferFrame M pending)
    {s t tr} (run : Steps M s tr t) {q : Cursor} (bound : Bound r q s (pending s))
    {c v} (selected : v ∈ vs) (active : (c,v) ∈ q.active)
    (openFrame : .vis (.irqReturn c v) ∉ tr)
    {rest} (ok : scan r m vs q (tr ++ rest) = true)
    {x} (hit : r.contains x = true) :
    Memory.Stable t x (s.memory x) (Memory.dmaView s x) ∧
      (∀ tx ∈ pending t, r.contains tx.pa = false) := by
  induction run generalizing q with
  | refl =>
    obtain ⟨clean, away, _⟩ := protected_byte bound selected active ok hit
    exact ⟨⟨clean, rfl, rfl⟩, away⟩
  | @step u w _ l tr step _ ih =>
    obtain ⟨clean, away, safe⟩ := protected_byte bound selected active ok hit
    obtain ⟨stack, pins, pushed, moved, _, tail⟩ := uncons ok
    simp only [List.mem_cons, not_or] at openFrame
    have keep := Interrupt.Service.keep_active active pushed (Ne.symm openFrame.1)
    have next := advance_bound impl.memory.queues dma step bound (a := stack) moved
    have stable := Reclamation.preserve impl step away hit (safe l _ rfl)
      (ram := u.memory x) (dma := Memory.dmaView u x) ⟨clean, rfl, rfl⟩
    simpa only [stable.2.1, stable.2.2] using ih next keep openFrame.2 tail

/-- The controller and the physical queues advance on the same steps,
including memory propagation omitted from the supplied projection. -/
theorem waiting_prefix (impl : Implementation M ports a pending) (dma : Memory.TransferFrame M pending)
    {s t tr} (run : Steps M s tr t) {v : Nat} {b : Interrupt.Census} {q : Cursor}
    (valid : b.Valid s.irq v) (bound : Bound r q s (pending s))
    {rest} (ok : waiting r m v b q (tr ++ rest) = true) :
    ∃ next : Interrupt.Census, ∃ cursor, next.Valid t.irq v ∧ Bound r cursor t (pending t) ∧
      waiting r m v next cursor rest = true := by
  induction run generalizing b q with
  | refl => exact ⟨b, q, valid, bound, ok⟩
  | step first _ ih =>
    obtain ⟨next, pins, tick, moved, _, tail⟩ := waiting_step ok
    exact ih (valid.step impl.irq first tick)
      (advance_bound impl.memory.queues dma first bound moved) tail

theorem pending_frozen (impl : Implementation M ports a pending) (dma : Memory.TransferFrame M pending)
    {s t : MachineState (System P m)} {tr d v}
    (held : Interrupt.Throughout M (fun u => u.irq.pending d v = true) s tr t)
    {c entry} (enter : M.step t (.vis (.irqDeliver c v)) entry)
    {b : Interrupt.Census} {q : Cursor} (valid : b.Valid s.irq v) (bound : Bound r q s (pending s))
    {rest} (ok : waiting r m v b q (tr ++ .vis (.irqDeliver c v) :: rest) = true)
    {x} (hit : r.contains x = true) :
    Memory.Stable entry x (s.memory x) (Memory.dmaView s x) := by
  induction held generalizing b q with
  | done bit =>
    obtain ⟨_, _, _, _, gate, _⟩ := waiting_step ok
    obtain ⟨clean, away, safe⟩ := guard_sound bound (gate (valid.pending_ne_zero bit)) hit
    exact Reclamation.preserve impl enter away hit safe ⟨clean, rfl, rfl⟩
  | @step u w _ l tr bit first _ ih =>
    obtain ⟨next, pins, tick, moved, gate, tail⟩ := waiting_step ok
    obtain ⟨clean, away, safe⟩ := guard_sound bound (gate (valid.pending_ne_zero bit)) hit
    have stable := Reclamation.preserve impl first away hit safe
      (ram := u.memory x) (dma := Memory.dmaView u x) ⟨clean, rfl, rfl⟩
    have nextBound := advance_bound impl.memory.queues dma first bound (a := q.active) moved
    simpa only [stable.2.1, stable.2.2] using ih enter (valid.step impl.irq first tick) nextBound tail

/-- The same source whose bit delivery clears set it on this execution.
Both observations at entry agree with the state immediately after that
raise. Coalescing does not reset the snapshot. -/
def RequestOrigin (M : MachineSemantics (System P m)) (r : Memory.Region)
    (start ready entry : MachineState (System P m)) (prior : Trace) (d v : Nat) : Prop :=
  ∃ pre before raised wait, prior = pre ++ .vis (.irqRaise d v) :: wait ∧
    Steps M start pre before ∧ before.irq.pending d v = false ∧
    M.step before (.vis (.irqRaise d v)) raised ∧
    Interrupt.Throughout M (fun u => u.irq.pending d v = true) raised wait ready ∧
    ∀ x, r.contains x = true → Memory.Stable entry x (raised.memory x) (Memory.dmaView raised x)

theorem request_origin (impl : Implementation M ports a pending) (dma : Memory.TransferFrame M pending)
    {start ready entry prior c d v} (run : Steps M start prior ready)
    (enter : M.step ready (.vis (.irqDeliver c v)) entry) (bit : ready.irq.pending d v = true)
    (idle : ∀ j, start.irq.inService j = []) (quiet : ∀ j, start.irq.pending j v = false)
    (base : Bound r initial start (pending start)) {rest}
    (ok : waiting r m v ⟨0, [], []⟩ initial (prior ++ .vis (.irqDeliver c v) :: rest) = true) :
    RequestOrigin M r start ready entry prior d v := by
  rcases Interrupt.pending_since impl.irq run bit with held | ⟨pre, before, raised, wait, eq, steps, off, hs, held⟩
  · have on : start.irq.pending d v = true := by cases held <;> assumption
    simp [quiet] at on
  · refine ⟨pre, before, raised, wait, eq, steps, off, hs, held, ?_⟩
    rw [eq, List.append_assoc, List.cons_append] at ok
    have valid := Interrupt.Census.initial_valid (q := start.irq) (v := v)
      (by simp [Interrupt.Nested, idle]) ⟨quiet, by simp [idle]⟩
    obtain ⟨b, q, valid, bound, tail⟩ := waiting_prefix impl dma steps valid base ok
    obtain ⟨next, pins, tick, moved, _, tail⟩ := waiting_step tail
    exact fun _ hit => pending_frozen impl dma held enter (valid.step impl.irq hs tick)
      (advance_bound impl.memory.queues dma hs bound moved) tail hit

/-- Every selected delivery in the prefix through reclamation starts
a fresh snapshot. The reader may be suspended below another handler.
The final free and all later accesses refer to the same generation. -/
def Verified (M : MachineSemantics (System P m)) (ports : Interrupt.Ports (Memory.platform P m))
    (a : Accounting (System P m) N) (pending : MachineState (System P m) → List Transfer)
    (r : Memory.Region) (vectors vs : List Nat) (script : Trace) (fromRaise : Bool := false) : Prop :=
  ∀ {start ready entry reader stop prior body rest} (c v : Nat) (i : Fin N),
    a.project start = init N → (∀ j, start.irq.inService j = []) →
    (∀ w ∈ vectors, ∀ d, start.irq.pending d w = false) → pending start = [] →
    (∀ x, r.contains x = true → a.overlaps i x 1) →
    (∀ x, r.contains x = true → Memory.DrainedAt start.memorySys x) →
    Steps M start prior ready → M.step ready (.vis (.irqDeliver c v)) entry →
    Steps M entry body reader → Steps M reader rest stop → a.slot stop i = .freed →
    (prior ++ .vis (.irqDeliver c v) :: (body ++ rest)).filter Memory.Region.observed = script →
    v ∈ vs → .vis (.irqReturn c v) ∉ body →
    (∃ d, .vis (.irqRaise d v) ∈ prior ∧ Interrupt.Deliverable ports ready c d v ∧
      entry.irq.pending d v = false ∧
      (fromRaise = true → RequestOrigin M r start ready entry prior d v)) ∧
    v ∈ reader.irq.inService c ∧
    (∀ tx ∈ pending reader, r.contains tx.pa = false) ∧
    (∀ x, r.contains x = true →
      Memory.Stable reader x (entry.memory x) (Memory.dmaView entry x) ∧
      ∀ j dom val order u, M.step reader (.vis (.memRead j dom x 1 val order)) u →
        val = (entry.memory x).toUInt64 ∧ a.slot entry i ≠ .freed ∧ a.slot reader i ≠ .freed) ∧
    Reclamation.Safe M a pending r vectors stop i

theorem sound {fromRaise : Bool} (requests : fromRaise = true → checkRequests r m vs script = true)
    (checked : check r m vs script = true)
    (subset : vs ⊆ vectors) (nonempty : r.contains r.base = true)
    (retire : Reclamation.Verified M a pending r vectors script)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual →
      Implementation M ports a pending ∧ Memory.TransferFrame M pending) :
    Verified M ports a pending r vectors vs script fromRaise := by
  intro start ready entry reader stop prior body rest c v i initState idle quiet empty inside
    clean before enter run later dead binding selected openFrame
  obtain ⟨impl, dma⟩ := implementation holds
  have retired := retire initState idle quiet empty (before.trans (.step enter (run.trans later)))
    binding i dead inside clean
  subst script
  have ok := expand (Bool.and_eq_true_iff.mp checked).2
  have base : Bound r initial start (pending start) := by
    refine ⟨by simp [initial, Memory.Region.Pins.Covers, empty], ?_⟩
    intro x hit j
    exact ⟨fun _ => (clean x hit j).1, fun _ => (clean x hit j).2⟩
  obtain ⟨q, bound, accepted⟩ := at_prefix impl.memory.queues dma before base ok
  obtain ⟨stack, pins, push, moved, _, tail⟩ := uncons accepted
  have active : (c,v) ∈ stack := by cases push; exact .head ..
  have next := advance_bound impl.memory.queues dma enter bound (a := stack) moved
  have region := fun x hit => frozen impl dma run next selected active openFrame tail (x := x) hit
  rcases impl.irq _ _ _ enter with ⟨u, irq, same⟩ | ⟨_, _, _, other⟩
  · obtain ⟨d, eligible, clear, pushed⟩ := Interrupt.delivery_requires irq
    have raised := (Interrupt.pending_origin impl.irq before eligible.2.2.2.1.1).resolve_left
      (by simp [quiet v (subset selected)])
    refine ⟨⟨d, raised, eligible, by rw [same, clear], ?_⟩,
      Interrupt.Service.in_service_until impl.irq run (by simp [same, pushed]) openFrame,
      (region _ nonempty).2, ?_, retired⟩
    · intro enabled
      have replay := List.all_eq_true.mp (requests enabled) v selected
      exact request_origin impl dma before enter eligible.2.2.2.1.1 idle
        (quiet v (subset selected)) base (waiting_expand replay)
    intro x hit
    have stable := (region x hit).1
    refine ⟨stable, ?_⟩
    intro j dom val order t load
    have reach := before.trans (.step enter run)
    have live := no_uaf (protocol_reachable a impl.link initState reader ⟨_, reach⟩)
      (impl.link.covered _ _ _ load i (inside x hit))
    exact ⟨Memory.Reception.load_value impl.memory load stable,
      fun h => live (retired_suffix a impl.link run i h), live⟩
  · exact (other _ rfl rfl).elim

end Klean.Lifecycle.Snapshot
