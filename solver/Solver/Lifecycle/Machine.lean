import Solver.Core
import Solver.Machine.Interrupt
import Solver.Machine.Memory
import Solver.Lifecycle.Drain
import Solver.Lifecycle

/-! Each slot names one allocation generation. A concrete implementation
must account for all outstanding users, including suspended continuations. -/
namespace Klean.Lifecycle
open Solver.Core

variable {P : Platform} {N : Nat} {M : MachineSemantics P}

structure Accounting (P : Platform) (N : Nat) where
  slot : MachineState P → Fin N → Slot
  cpu : MachineState P → Fin N → Nat
  irq : MachineState P → Fin N → Nat
  dma : MachineState P → Fin N → Nat
  overlaps : Fin N → PhysAddr → Nat → Prop

def Accounting.project (a : Accounting P N) (s : MachineState P) : State N :=
  ⟨a.slot s, fun i => a.cpu s i + a.irq s i + a.dma s i⟩

/-- Check actual access labels too. A transient access cannot hide behind
a stuttering reader count. CPU and handler accesses use the same RAM bus. -/
def Accounting.access (a : Accounting P N) (i : Fin N) : Label → Prop
  | .vis (.memRead _ _ pa w _ _) | .vis (.memWrite _ _ pa w _ _)
  | .vis (.atomicRMW _ pa w _ _ _) | .vis (.dmaRead _ _ pa w)
  | .vis (.dmaWrite _ _ pa w) => a.overlaps i pa w
  | _ => False

/-- The implementation supplies per-step correspondence, including interference
and autonomous bus steps. Rights transfer between users may preserve the sum. -/
structure Link (M : MachineSemantics P) (a : Accounting P N) : Prop where
  frame : ∀ s l t, M.step s l t → a.project t = a.project s ∨
    ∃ op, Step (a.project s) op (a.project t)
  covered : ∀ s l t, M.step s l t → ∀ i, a.access i l → (a.project s).readers i > 0

def implementation_refines_protocol (a : Accounting P N) (h : Link M a) : View M :=
  View.frameLift M a.project (fun x _ y => ∃ op, Step x op y) h.frame

theorem protocol_reachable (a : Accounting P N) (h : Link M a)
    {start : MachineState P} (initial : a.project start = init N) :
    ∀ s, Reachable M start s → Reach (a.project s) := by
  let V := implementation_refines_protocol a h
  refine V.sound_reachable (a₀ := init N) (Inv := Reach) initial Reach.init ?_ ?_
  · intro x l y hx ht
    rcases ht with rfl | ⟨op, hs⟩
    · exact hx
    · exact Reach.step hx hs
  · intro x s hx hr
    change a.project s = x at hr
    exact hr.symm ▸ hx

/-- Applies at every finite trace prefix and to every enabled next step.
The concrete projection and coverage proofs remain obligations of the caller. -/
theorem driver_no_access_after_free (a : Accounting P N) (residual : List Assumption)
    (link : AllAssumptionsHold residual → Link M a)
    (holds : AllAssumptionsHold residual)
    {start s : MachineState P} (initial : a.project start = init N)
    (hr : Reachable M start s) (i : Fin N) (dead : a.slot s i = .freed) :
    a.cpu s i = 0 ∧ a.irq s i = 0 ∧ a.dma s i = 0 ∧
      ∀ l t, M.step s l t → ¬ a.access i l := by
  have h := link holds
  have reach := protocol_reachable a h initial s hr
  have hz := freed_readers_zero reach (i := i) dead
  change a.cpu s i + a.irq s i + a.dma s i = 0 at hz
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro l t hs ha
  exact no_uaf reach (h.covered s l t hs i ha) dead

/-- Lift the protocol view across a change of machine representation.
Related states must agree on the generation and total outstanding rights.
A projected step may stutter only if it hides no covered access. -/
theorem refined_no_access_after_free {Q : Platform} {impl : MachineSemantics Q}
    {labels : Label → Option Label} (sim : ForwardSim impl M labels)
    (concrete : Accounting Q N) (a : Accounting P N)
    (agree : ∀ x y, sim.rel x y → concrete.project x = a.project y)
    (visible : ∀ i l, concrete.access i l → ∃ e, labels l = some e ∧ a.access i e)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (link : AllAssumptionsHold residual → Link M a)
    {entry start s} (related : sim.rel entry start) (initial : a.project start = init N)
    (run : Reachable impl entry s) (i : Fin N) (dead : concrete.slot s i = .freed) :
    concrete.cpu s i = 0 ∧ concrete.irq s i = 0 ∧ concrete.dma s i = 0 ∧
      ∀ l t, impl.step s l t → ¬ concrete.access i l := by
  obtain ⟨tr, path⟩ := run
  obtain ⟨u, steps, rel⟩ := sim.sound_steps path related
  have eq := agree s u rel
  have retired : a.slot u i = .freed := by
    change (a.project u).slot i = .freed
    rwa [← eq]
  obtain ⟨cpu, irq, dma, safe⟩ := driver_no_access_after_free a residual link holds
    initial ⟨_, steps⟩ i retired
  have counts := congrArg (fun z => z.readers i) eq
  simp only [Accounting.project, cpu, irq, dma] at counts
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro l t step access
  obtain ⟨e, shown, hit⟩ := visible i l access
  obtain ⟨_, next, _⟩ := sim.sim s l t u rel step
  simp only [mapTrace, shown] at next
  cases next with
  | step head _ => exact safe e _ head hit

/-- A freed generation stays retired across any later interleaving. -/
theorem retired_suffix (a : Accounting P N) (h : Link M a)
    {s t : MachineState P} {tr : Trace} (steps : Steps M s tr t)
    (i : Fin N) (dead : a.slot s i = .freed) : a.slot t i = .freed := by
  refine Steps.invariant_induction (Inv := fun x => (a.project x).slot i = .freed)
    ?_ steps dead
  intro x l y hx hs
  rcases h.frame x l y hs with he | ⟨_, op⟩
  · rw [he]
    exact hx
  · exact freed_stays_freed op hx

open Solver.Machine

open Memory.Posted in
/-- Match the teardown operations in order. Other CPUs and handlers
may interpose any effects before each matched operation. The interval
after the last operation must contain no further projected effect. -/
inductive Interspersed : List Effect → List Effect → Prop where
  | nil : Interspersed [] []
  | snoc (extra : List Effect) (e : Effect) (h : Interspersed xs ys) :
      Interspersed (xs ++ [e]) (ys ++ extra ++ [e])

open Memory.Posted in
theorem interspersed_check {xs ys : List Effect} (h : Interspersed xs ys)
    (ok : check xs = true) : check ys = true := by
  cases h <;> simp [check] at ok ⊢
  exact ok

open Memory.Posted in
/-- Empty bus queue at reclamation and no access to the retired
generation at any subsequent step. A successful register read does
not discharge CPU, IRQ or DMA reader accounting. -/
theorem posted_retirement (a : Accounting P N) (emptyQ : MachineState P → Prop)
    (dev : DeviceId) (reg : PhysAddr) (residual : List Assumption)
    (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual → Link M a ∧ Frame M emptyQ dev reg)
    {start s tr} (initial : a.project start = init N) (run : Steps M start tr s)
    (i : Fin N) (dead : a.slot s i = .freed)
    {script : List Effect} (checked : check script = true)
    (binding : Interspersed script (tr.filterMap (project dev reg))) :
    emptyQ s ∧ ∀ t, Reachable M s t →
      a.cpu t i = 0 ∧ a.irq t i = 0 ∧ a.dma t i = 0 ∧
        ∀ l u, M.step t l u → ¬ a.access i l := by
  obtain ⟨link, frame⟩ := implementation holds
  refine ⟨check_sound frame run (interspersed_check binding checked), ?_⟩
  rintro t ⟨_, suffix⟩
  exact driver_no_access_after_free a residual (fun _ => link) holds initial
    ⟨_, run.trans suffix⟩ i (retired_suffix a link suffix i dead)

/-- Memory and controller rules share the same physical state. Other
transitions, including DMA, must justify a local frame for bytes outside
their access footprint. This obligation includes silent device effects. -/
def HardwareFrame {m : Memory.MemoryModel}
    (ports : Interrupt.Ports (Memory.platform P m))
    (machine : MachineSemantics (Memory.platform (Interrupt.platform P) m))
    (a : Accounting (Memory.platform (Interrupt.platform P) m) N) : Prop :=
  ∀ s l t, machine.step s l t →
    Memory.Step (Interrupt.platform P) m s l t ∨ Interrupt.Step ports s l t ∨
      ∀ i x ram dma, a.overlaps i x 1 → ¬ a.access i l →
        Memory.Stable s x ram dma → Memory.Stable t x ram dma

/-- A retired generation excludes every overlapping event in the suffix.
If the byte has drained on *all* CPUs at retirement, silent propagation
cannot modify either its RAM value or its device observation afterwards.
The footprint must still denote this generation throughout the suffix. -/
theorem retired_trace {m : Memory.MemoryModel}
    (ports : Interrupt.Ports (Memory.platform P m))
    {machine : MachineSemantics (Memory.platform (Interrupt.platform P) m)}
    (a : Accounting (Memory.platform (Interrupt.platform P) m) N)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual → Link machine a ∧ HardwareFrame ports machine a)
    {start s t} {tr : Trace} (initial : a.project start = init N)
    (hr : Reachable machine start s) (steps : Steps machine s tr t)
    (i : Fin N) (dead : a.slot s i = .freed)
    (x : PhysAddr) (inside : a.overlaps i x 1)
    (drained : Memory.DrainedAt s.memorySys x) :
    (∀ l ∈ tr, ¬ a.access i l) ∧ Memory.Stable t x (s.memory x) (Memory.dmaView s x) := by
  obtain ⟨link, frame⟩ := implementation holds
  induction steps with
  | refl => exact ⟨by simp, drained, rfl, rfl⟩
  | @step s u t l tr first _ ih =>
    have clean := (driver_no_access_after_free a residual (fun _ => link) holds
      initial hr i dead).2.2.2 l u first
    have stable : Memory.Stable u x (s.memory x) (Memory.dmaView s x) := by
      have before : Memory.Stable s x (s.memory x) (Memory.dmaView s x) := ⟨drained, rfl, rfl⟩
      rcases frame s l u first with mem | irq | other
      · apply Memory.stable_step mem before
        intro write
        apply clean
        cases mem <;> simp [Memory.WritesByte] at write
        all_goals simp [Accounting.access, write, inside]
      · obtain ⟨ram, q⟩ := Interrupt.memory_frame irq
        simp only [Memory.Stable, Memory.dmaView, q, ram, drained, and_self]
      · exact other i x _ _ inside clean before
    have nextDead := retired_suffix a link (Steps.single first) i dead
    obtain ⟨noAccess, last⟩ := ih (hr.step first) nextDead stable.1
    refine ⟨?_, ?_⟩
    · intro label hmem
      rcases List.mem_cons.mp hmem with rfl | h
      · exact clean
      · exact noAccess _ h
    · rwa [stable.2.1, stable.2.2] at last

open Memory.Publication

def FetchSafe
    (machine : MachineSemantics (Memory.platform (Interrupt.platform P) .device))
    (a : Accounting (Memory.platform (Interrupt.platform P) .device) N)
    (k : Target) (i : Fin N) (bell fetch done : Memory.State (Interrupt.platform P) .device) : Prop :=
    Visible k fetch ∧ a.slot bell i ≠ .freed ∧ a.slot fetch i ≠ .freed ∧
    ∀ stop, Reachable machine done stop → a.slot stop i = .freed →
      a.cpu stop i = 0 ∧ a.irq stop i = 0 ∧ a.dma stop i = 0 ∧
      ∀ l t, machine.step stop l t → ¬ a.access i l

/-- Follow one descriptor from publication to a physical DMA read and
through any later reclamation. The implementation binds the same allocation
generation and supplies coverage for CPU, handler and autonomous accesses.
The transfer address and the unmodified interval are explicit premises. -/
def PublishedRead
    (machine : MachineSemantics (Memory.platform (Interrupt.platform P) .device))
    (a : Accounting (Memory.platform (Interrupt.platform P) .device) N)
    (k : Target) (script : List Memory.Publication.Action) : Prop :=
  ∀ {start entry bell posted fetch done before delay b va},
    a.project start = init N → Reachable machine start entry →
    Steps machine entry before bell →
    before.filterMap (project k) ++ [Memory.Publication.Action.notify] = script →
    before.foldlM (Interrupt.track k.cpu) [] = some [] →
    machine.step bell (.vis (.mmioWrite k.cpu k.dev k.reg 1 b)) posted →
    Steps machine posted delay fetch → delay.filterMap (project k) = [] →
    machine.step fetch (.vis (.dmaRead k.dev va k.byte 1)) done →
    ∀ i, a.overlaps i k.byte 1 →
    Visible k bell ∧ bell.irq.inService k.cpu = entry.irq.inService k.cpu ∧
    Interrupt.Suspensions (P := Memory.platform P .device) machine entry k.cpu before ∧
    FetchSafe machine a k i bell fetch done

theorem published_read
    (ports : Interrupt.Ports (Memory.platform P .device))
    {machine : MachineSemantics (Memory.platform (Interrupt.platform P) .device)}
    (a : Accounting (Memory.platform (Interrupt.platform P) .device) N)
    (k : Target) (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual → Link machine a ∧ Frame ports machine k)
    {script : List Memory.Publication.Action} (checked : check script = true) :
    PublishedRead machine a k script := by
  intro start entry bell posted fetch done before delay b va initial reach run binding
    balanced ring wait quiet read i inside
  obtain ⟨link, frame⟩ := implementation holds
  obtain ⟨visible, stack⟩ := check_sound frame run checked binding balanced
  obtain ⟨_, prior⟩ := reach
  have toFetch := (Steps.single ring).trans wait
  have reached := (prior.trans run).trans toFetch
  have live := no_uaf (protocol_reachable a link initial fetch ⟨_, reached⟩)
    (link.covered _ _ _ read i inside)
  refine ⟨visible, stack, Interrupt.balanced_prefix ports frame.stacks balanced,
    until_fetch frame ring wait quiet visible,
    fun h => live (retired_suffix a link toFetch i h), live, ?_⟩
  rintro stop ⟨_, rest⟩ dead
  exact driver_no_access_after_free a residual (fun _ => link) holds initial
    ⟨_, (reached.trans (Steps.single read)).trans rest⟩ i dead

/-- All fields share an issuing CPU, device, doorbell and trace prefix.
The assignment to physical bytes and the lowering of the calls must be
justified by the implementation. A single field may be fetched later
under the separate stability condition in PublishedRead. -/
def DescriptorSafe {α : Type}
    (machine : MachineSemantics (Memory.platform (Interrupt.platform P) .device))
    (a : Accounting (Memory.platform (Interrupt.platform P) .device) N)
    (fields : List α) (target : α → Target)
    (script : α → List Memory.Publication.Action) : Prop :=
  ∀ {entry bell posted before cpu dev reg value},
    Steps machine entry before bell →
    machine.step bell (.vis (.mmioWrite cpu dev reg 1 value)) posted →
    (∀ x ∈ fields, (target x).cpu = cpu ∧ (target x).dev = dev ∧ (target x).reg = reg ∧
      before.filterMap (project (target x)) ++ [.notify] = script x ∧
      before.foldlM (Interrupt.atBase cpu (fun l => (project (target x) l).isSome)) [] = some []) →
    ∀ x ∈ fields, Visible (target x) bell ∧ bell.irq.inService cpu = entry.irq.inService cpu ∧
      Interrupt.Suspensions (P := Memory.platform P .device) machine entry cpu before ∧
      (∀ pre l post mid, before = pre ++ l :: post → Steps machine entry pre mid →
        (project (target x) l).isSome = true → mid.irq.inService cpu = entry.irq.inService cpu) ∧
      ∀ {start fetch done delay va}, a.project start = init N → Reachable machine start entry →
        Steps machine posted delay fetch → delay.filterMap (project (target x)) = [] →
        machine.step fetch (.vis (.dmaRead dev va (target x).byte 1)) done →
        ∀ i, a.overlaps i (target x).byte 1 → FetchSafe machine a (target x) i bell fetch done

theorem descriptor_safe {α : Type}
    (ports : Interrupt.Ports (Memory.platform P .device))
    {machine : MachineSemantics (Memory.platform (Interrupt.platform P) .device)}
    (a : Accounting (Memory.platform (Interrupt.platform P) .device) N)
    {fields : List α} {target : α → Target} {script : α → List Memory.Publication.Action}
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual → Link machine a ∧
      ∀ x ∈ fields, Frame ports machine (target x))
    (checked : ∀ x ∈ fields, check (script x) = true) :
    DescriptorSafe machine a fields target script := by
  intro entry bell posted before cpu dev reg value run ring bind x hx
  obtain ⟨rfl, rfl, rfl, binding, scan⟩ := bind x hx
  obtain ⟨balanced, localEffect⟩ := Interrupt.atBase_sound scan
  have frame := (implementation holds).2 x hx
  obtain ⟨visible, restored⟩ := check_sound frame run (checked x hx) binding balanced
  refine ⟨visible, restored, Interrupt.balanced_prefix ports frame.stacks balanced, ?_, ?_⟩
  · intro pre l post mid splitAt prefixRun hit
    exact Interrupt.balanced_interval ports frame.stacks prefixRun _ (localEffect pre l post splitAt hit)
  intro start fetch done delay va initial reach wait quiet read i inside
  exact (published_read ports a (target x) residual holds
    (fun h => ⟨(implementation h).1, (implementation h).2 x hx⟩) (checked x hx)
    initial reach run binding balanced ring wait quiet read i inside).2.2.2

/-- Execution may also include device and language steps. They must leave
the controller stacks, priority mapping and CPU queues alone, and cannot
invent a CPU memory label. The footprint condition in HardwareFrame still
applies to their own writes, including silent ones. -/
def OrderFrame {m : Memory.MemoryModel}
    (ports : Interrupt.Ports (Memory.platform P m))
    (machine : MachineSemantics (Memory.platform (Interrupt.platform P) m)) : Prop :=
  ∀ s l t, machine.step s l t →
    Memory.Step (Interrupt.platform P) m s l t ∨ Interrupt.Step ports s l t ∨
      (t.irq.inService = s.irq.inService ∧ t.irq.priority = s.irq.priority ∧
       t.memorySys.stores = s.memorySys.stores ∧ t.memorySys.dirty = s.memorySys.dirty ∧
       ∀ e, l = .vis e → e.category ≠ .cpuMem)

theorem OrderFrame.queues {m : Memory.MemoryModel}
    {ports : Interrupt.Ports (Memory.platform P m)}
    {machine : MachineSemantics (Memory.platform (Interrupt.platform P) m)}
    (order : OrderFrame ports machine) :
    Memory.QueueFrame (P := Interrupt.platform P) (m := m) machine := by
  intro u l v h
  rcases order u l v h with mem | irq | other
  · exact .inl mem
  · right
    have eq := (Interrupt.memory_frame irq).2
    refine ⟨by rw [eq], by rw [eq], ?_⟩
    intro e he
    subst l
    exact Interrupt.non_memory irq
  · exact .inr other.2.2

/-- The interrupted stack is restored, with no buffered write to the
selected byte on this CPU. A remote handler may still be active. -/
def Resumed {m : Memory.MemoryModel}
    (before s t : Memory.State (Interrupt.platform P) m) (c v : Nat) (x : PhysAddr) : Prop :=
  Interrupt.Restored before.irq s.irq t.irq c v ∧
  (∀ b, (x,b) ∉ t.memorySys.stores c) ∧ x ∉ t.memorySys.dirty c

theorem handler_return {m : Memory.MemoryModel}
    (ports : Interrupt.Ports (Memory.platform P m))
    {machine : MachineSemantics (Memory.platform (Interrupt.platform P) m)}
    (controller : Interrupt.Frame ports machine)
    (queues : Memory.QueueFrame (P := Interrupt.platform P) (m := m) machine)
    {before start s t tr c v}
    (enter : machine.step before (.vis (.irqDeliver c v)) start)
    (run : Steps machine start tr s) (balanced : tr.foldlM (Interrupt.track c) [] = some [])
    (leave : machine.step s (.vis (.irqReturn c v)) t)
    (clean : (tr.filterMap (Memory.Handoff.project c)).foldl (Memory.Handoff.update m) true = false)
    (x : PhysAddr) (inactive : m ≠ .device → x ∉ start.memorySys.dirty c) :
    Resumed (P := P) (m := m) before s t c v x := by
  refine ⟨Interrupt.matched_return controller enter run balanced leave, ?_⟩
  apply Memory.Handoff.return_drained queues (run.trans (Steps.single leave)) _ inactive
  simpa [List.filterMap_append, List.filterMap_cons, Memory.Handoff.project] using clean

/-- The same interrupt interval drains two independent queues. The hardware
projection for the bus includes all CPUs. A later write can reopen that
queue, while access coverage still applies to every retired generation. -/
def HandoffSafe {m : Memory.MemoryModel}
    (machine : MachineSemantics (Memory.platform (Interrupt.platform P) m))
    (a : Accounting (Memory.platform (Interrupt.platform P) m) N)
    (emptyQ : Memory.State (Interrupt.platform P) m → Prop)
    (before start s t : Memory.State (Interrupt.platform P) m) (tr : Trace)
    (c v : Nat) : Prop :=
  Interrupt.Suspensions (P := Memory.platform P m) machine start c tr ∧
  Interrupt.Restored before.irq s.irq t.irq c v ∧ emptyQ t ∧
  (∀ x, (m ≠ .device → x ∉ start.memorySys.dirty c) →
    (∀ b, (x,b) ∉ t.memorySys.stores c) ∧ x ∉ t.memorySys.dirty c) ∧
  ∀ u, Reachable machine t u → ∀ i, a.slot u i = .freed →
    a.cpu u i = 0 ∧ a.irq u i = 0 ∧ a.dma u i = 0 ∧
    ∀ l w, machine.step u l w → ¬ a.access i l

theorem posted_handler_return {m : Memory.MemoryModel}
    (ports : Interrupt.Ports (Memory.platform P m))
    {machine : MachineSemantics (Memory.platform (Interrupt.platform P) m)}
    (a : Accounting (Memory.platform (Interrupt.platform P) m) N)
    (emptyQ : Memory.State (Interrupt.platform P) m → Prop) (dev : DeviceId) (reg : PhysAddr)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual → Link machine a ∧
      Interrupt.Frame ports machine ∧
      Memory.QueueFrame (P := Interrupt.platform P) (m := m) machine ∧
      Memory.Posted.Frame machine emptyQ dev reg)
    {origin before start s t tr c v}
    (initial : a.project origin = init N) (prior : Reachable machine origin before)
    (enter : machine.step before (.vis (.irqDeliver c v)) start)
    (run : Steps machine start tr s) (balanced : tr.foldlM (Interrupt.track c) [] = some [])
    (leave : machine.step s (.vis (.irqReturn c v)) t)
    (clean : (tr.filterMap (Memory.Handoff.project c)).foldl (Memory.Handoff.update m) true = false)
    (posted : Memory.Posted.check (tr.filterMap (Memory.Posted.project dev reg)) = true) :
    HandoffSafe (P := P) (m := m) machine a emptyQ before start s t tr c v := by
  obtain ⟨link, controller, queues, bus⟩ := implementation holds
  refine ⟨controller.suspensions balanced,
    Interrupt.matched_return controller enter run balanced leave,
    bus _ _ _ leave (Memory.Posted.check_sound bus run posted),
    fun x h => (handler_return ports controller queues enter run balanced leave clean x h).2, ?_⟩
  rintro u ⟨_, later⟩ i dead
  obtain ⟨_, prefixRun⟩ := prior.step enter
  exact driver_no_access_after_free a residual (fun _ => link) holds initial
    ⟨_, (prefixRun.trans run).trans (.step leave later)⟩ i dead

/-- Compute the drain obligation from the prefix ending at reclamation.
The suffix may contain arbitrary nested deliveries and autonomous DMA.
The initial queues need only exclude the selected allocation byte. -/
theorem checked_retirement {m : Memory.MemoryModel}
    (ports : Interrupt.Ports (Memory.platform P m))
    {machine : MachineSemantics (Memory.platform (Interrupt.platform P) m)}
    (a : Accounting (Memory.platform (Interrupt.platform P) m) N)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual →
      Link machine a ∧ HardwareFrame ports machine a ∧ OrderFrame ports machine)
    {start s t} {before after : Trace} (initial : a.project start = init N)
    (nested : Interrupt.Nested start.irq)
    (prior : Steps machine start before s) (later : Steps machine s after t)
    (i : Fin N) (dead : a.slot s i = .freed)
    (x : PhysAddr) (inside : a.overlaps i x 1)
    (clean : Memory.DrainedAt start.memorySys x)
    (checked : Memory.checkDrained m x before = true) :
    Interrupt.Nested t.irq ∧ (∀ l ∈ after, ¬ a.access i l) ∧
      Memory.Stable t x (s.memory x) (Memory.dmaView s x) := by
  obtain ⟨link, hw, order⟩ := implementation holds
  have drained := Memory.outstanding_sound order.queues prior clean checked
  refine ⟨?_, retired_trace ports a residual holds (fun _ => ⟨link, hw⟩)
    initial ⟨_, prior⟩ later i dead x inside drained⟩
  refine Interrupt.nested_reachable (P := Memory.platform P m) ports (M := machine) ?_ nested ⟨_, prior.trans later⟩
  intro u l v h
  rcases order u l v h with mem | irq | other
  · right
    rw [Memory.irq_frame mem]
    exact ⟨rfl, rfl⟩
  · exact .inl irq
  · exact .inr ⟨other.1, other.2.1⟩

/-- An overlapping transfer may have been submitted before free. The
completion event alone does not tell us which generation it touches. -/
def NoPinned (a : Accounting P N) (i : Fin N) (dev : DeviceId) (xs : List Transfer) : Prop :=
  ∀ tx ∈ xs, tx.dev = dev → ¬ a.overlaps i tx.pa 1

theorem noPinned_step {a : Accounting P N} {i : Fin N} {dev xs ys l}
    (before : NoPinned a i dev xs) (step : Memory.TransferStep xs l ys)
    (safe : ¬ a.access i l) : NoPinned a i dev ys := by
  intro tx mem
  cases step with
  | frame => exact before tx mem
  | complete => exact before tx (List.mem_of_mem_erase mem)
  | submit x =>
    rcases List.mem_cons.mp mem with rfl | rest
    · intro _
      unfold DMA.transferEvent at safe
      split at safe <;> exact safe
    · exact before tx rest

/-- Starting with a quiet vector and idle device, check the prefix up to
free. The vector is quiet at that boundary. At every later reachable
state no transaction on this device can complete against the retired
generation. Other transfers and new raises are still possible. -/
theorem checked_quiescence (ports : Interrupt.Ports P)
    {machine : MachineSemantics (Interrupt.platform P)}
    (a : Accounting (Interrupt.platform P) N)
    (pending : MachineState (Interrupt.platform P) → List Transfer)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual → Link machine a ∧
      Interrupt.Frame ports machine ∧ Memory.TransferFrame machine pending)
    {start s tr} (initial : a.project start = init N) (nested : Interrupt.Nested start.irq)
    (prior : Steps machine start tr s) (i : Fin N) (dead : a.slot s i = .freed)
    (v : Nat) (dev : DeviceId) (quiet : Interrupt.Quiescent start.irq v)
    (idle : ∀ tx ∈ pending start, tx.dev ≠ dev)
    (irqs : Interrupt.checkQuiet v tr = true) (dma : Memory.checkDmaDrained dev tr = true) :
    Interrupt.Quiescent s.irq v ∧
      ∀ t, Reachable machine s t → NoPinned a i dev (pending t) := by
  obtain ⟨link, controller, transfers⟩ := implementation holds
  have empty := Memory.checkDmaDrained_sound transfers prior idle dma
  refine ⟨Interrupt.checkQuiet_sound controller prior nested quiet irqs, ?_⟩
  have base : NoPinned a i dev (pending s) :=
    fun tx mem same => (empty tx mem same).elim
  intro t ht
  have inv : Reachable machine start t ∧ a.slot t i = .freed ∧ NoPinned a i dev (pending t) := by
    refine Reachable.invariant_induction
      (Inv := fun u => Reachable machine start u ∧ a.slot u i = .freed ∧ NoPinned a i dev (pending u))
      ⟨⟨tr, prior⟩, dead, base⟩ ?_ t ht
    rintro u l w ⟨hr, retired, free⟩ step
    have safe := driver_no_access_after_free a residual (fun _ => link) holds initial hr i retired
    exact ⟨hr.step step, retired_suffix a link (Steps.single step) i retired,
      noPinned_step free (transfers _ _ _ step) (safe.2.2.2 l w step)⟩
  exact inv.2.2

/-- All projections end at the same free. They place no restriction on
the relative order of unrelated device and controller transitions. -/
structure QuiescenceScript where
  vector : Nat
  device : DeviceId
  register : PhysAddr
  posted : List Memory.Posted.Effect
  interrupts : List Interrupt.Signal
  transfers : List Memory.TransferAction

def QuiescenceScript.check (q : QuiescenceScript) : Bool :=
  Interrupt.checkSignals q.interrupts && Memory.checkTransfers 0 q.transfers &&
    Memory.Posted.check q.posted

def QuiescenceScript.Binds (q : QuiescenceScript) (tr : Trace) : Prop :=
  tr.filterMap (Interrupt.signal q.vector) = q.interrupts ∧
  tr.filterMap (Memory.transferAction q.device) = q.transfers ∧
  tr.filterMap (Memory.Posted.project q.device q.register) = q.posted

/-- Quiescence is a boundary property. Subsequent activity is allowed
provided it cannot touch the retired generation. -/
def QuietRetirement {Q : Platform} (machine : MachineSemantics (Interrupt.platform Q))
    (a : Accounting (Interrupt.platform Q) N)
    (pending : MachineState (Interrupt.platform Q) → List Transfer)
    (q : QuiescenceScript) (s : MachineState (Interrupt.platform Q)) (i : Fin N) : Prop :=
  Interrupt.Quiescent s.irq q.vector ∧ (∀ tx ∈ pending s, tx.dev ≠ q.device) ∧
  ∀ t, Reachable machine s t →
    NoPinned a i q.device (pending t) ∧
    a.cpu t i = 0 ∧ a.irq t i = 0 ∧ a.dma t i = 0 ∧
    ∀ l u, machine.step t l u → ¬ a.access i l

theorem QuiescenceScript.sound (q : QuiescenceScript) (ok : q.check = true)
    (ports : Interrupt.Ports P) {machine : MachineSemantics (Interrupt.platform P)}
    (a : Accounting (Interrupt.platform P) N)
    (pending : MachineState (Interrupt.platform P) → List Transfer)
    (emptyQ : MachineState (Interrupt.platform P) → Prop)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual → Link machine a ∧
      Interrupt.Frame ports machine ∧ Memory.TransferFrame machine pending ∧
      Memory.Posted.Frame machine emptyQ q.device q.register)
    {start s tr} (initial : a.project start = init N) (nested : Interrupt.Nested start.irq)
    (prior : Steps machine start tr s) (i : Fin N) (dead : a.slot s i = .freed)
    (quiet : Interrupt.Quiescent start.irq q.vector)
    (idle : ∀ tx ∈ pending start, tx.dev ≠ q.device) (binding : q.Binds tr) :
    emptyQ s ∧ QuietRetirement machine a pending q s i := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨irq, dma⟩, posted⟩ := ok
  have irqs : Interrupt.checkQuiet q.vector tr = true := by
    rwa [Interrupt.checkQuiet, binding.1]
  have complete := Memory.checkTransfers_sound dma binding.2.1
  obtain ⟨boundary, later⟩ := checked_quiescence ports a pending residual holds
    (fun facts => ⟨(implementation facts).1, (implementation facts).2.1,
      (implementation facts).2.2.1⟩)
    initial nested prior i dead q.vector q.device quiet idle irqs complete
  obtain ⟨link, _, transfers, io⟩ := implementation holds
  refine ⟨Memory.Posted.check_sound io prior (by rwa [binding.2.2]),
    boundary, Memory.checkDmaDrained_sound transfers prior idle complete, ?_⟩
  rintro t ⟨trace, run⟩
  exact ⟨later t ⟨trace, run⟩, driver_no_access_after_free a residual (fun _ => link)
    holds initial ⟨_, prior.trans run⟩ i (retired_suffix a link run i dead)⟩

end Klean.Lifecycle

namespace Klean.Lifecycle.Drain
open Solver.Core

/-- A single registration shared by two versions. Closing it cuts off both
entry paths. Returns can occur in either order, including during shutdown. -/
structure Mixed where
  remaining : List Event
  accepting : Bool
  previous : Nat
  replacement : Nat
  freed : Bool

inductive MixedStep : Mixed → Mixed → Prop where
  | enterOld : MixedStep ⟨xs,true,i,j,f⟩ ⟨xs,true,i+1,j,f⟩
  | enterNew : MixedStep ⟨xs,true,i,j,f⟩ ⟨xs,true,i,j+1,f⟩
  | leaveOld : MixedStep ⟨xs,a,i+1,j,f⟩ ⟨xs,a,i,j,f⟩
  | leaveNew : MixedStep ⟨xs,a,i,j+1,f⟩ ⟨xs,a,i,j,f⟩
  | close : MixedStep ⟨.close :: xs,a,i,j,f⟩ ⟨xs,false,i,j,f⟩
  | drain : MixedStep ⟨.drain :: xs,a,0,0,f⟩ ⟨xs,a,0,0,f⟩
  | free : MixedStep ⟨.free :: xs,a,i,j,f⟩ ⟨xs,a,i,j,true⟩

def Tracks (script : List Event) (s : Mixed) : Prop :=
  Reach script s.remaining s.accepting (s.previous + s.replacement) s.freed

theorem tracks_step {script : List Event} {s t : Mixed}
    (r : Tracks script s) (h : MixedStep s t) : Tracks script t := by
  cases h <;> simp only [Tracks, Nat.succ_add, Nat.add_succ] at r ⊢
  · exact .enter r
  · exact .enter r
  · exact .leave r
  · exact .leave r
  · exact .close r
  · exact .drain r
  · exact .free r

/-- Either teardown can run in the presence of readers from both versions.
The machine must implement the shared gate and synchronous wait. -/
def MixedSafe (old new : List Event) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (proj : MachineState P → Mixed)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual → ∀ s l t, M.step s l t →
      proj t = proj s ∨ MixedStep (proj s) (proj t)) →
    ∀ (patched : Bool) (i j : Nat) (start : MachineState P),
      proj start = ⟨if patched then new else old, true, i, j, false⟩ →
      ∀ s, Reachable M start s → (proj s).freed = true →
        (proj s).accepting = false ∧ (proj s).previous = 0 ∧ (proj s).replacement = 0

theorem mixed_safe {old new : List Event} (ho : check old = true) (hn : check new = true) :
    MixedSafe old new := by
  intro P M proj residual holds frame patched i j start initial s hr dead
  let script := if patched then new else old
  have ok : check script = true := by cases patched <;> assumption
  have hi : Tracks script (proj start) := by rw [initial]; exact .start (i+j)
  have r := View.frameLift_sound (M := M) proj (fun x _ y => MixedStep x y)
    (frame holds) hi (fun _ _ _ => tracks_step) s hr
  obtain ⟨closed, zero⟩ := check_sound ok r dead
  exact ⟨closed, by omega, by omega⟩

end Klean.Lifecycle.Drain
