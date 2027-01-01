import Solver.Lifecycle.Machine
import Solver.Machine.Interrupt.Source
import Solver.Machine.Memory.Reception

namespace Klean.Lifecycle.Reception
open Solver.Core Solver.Machine

inductive Op where
  | barrier | read | conflict
  deriving DecidableEq

def project (c : CpuId) (x : PhysAddr) : Label → Option Op
  | .vis (.fence j .dmaRmb) => if j = c then some .barrier else none
  | .vis (.memRead j _ a _ _ _) => if j = c ∧ a = x then some .read else none
  | _ => none

/-- Only project events at the delivered handler's own depth. Returning
through the base frame or stopping inside another handler fails replay. -/
def scan (c : CpuId) (x : PhysAddr) : List Nat → Trace → Option (List Op)
  | stack, [] => if stack.isEmpty then some [] else none
  | stack, l :: tr => do
    let next ← Interrupt.track c stack l
    let rest ← scan c x next tr
    return (if stack.isEmpty then (project c x l).toList else []) ++ rest

def LocalBarrier (c : CpuId) (tr : Trace) : Prop :=
  ∃ pre post, tr = pre ++ .vis (.fence c .dmaRmb) :: post ∧
    pre.foldlM (Interrupt.track c) [] = some []

theorem scan_sound {tr : Trace} {c : CpuId} {x : PhysAddr} {stack : List Nat} {ops : List Op}
    (ok : scan c x stack tr = some ops) :
    tr.foldlM (Interrupt.track c) stack = some [] ∧
    (.barrier ∈ ops → ∃ pre post, tr = pre ++ .vis (.fence c .dmaRmb) :: post ∧
      pre.foldlM (Interrupt.track c) stack = some []) := by
  induction tr generalizing stack ops with
  | nil => cases stack <;> simp_all [scan]
  | cons l tr ih =>
    cases step : Interrupt.track c stack l with
    | none => simp [scan, step] at ok
    | some next =>
      cases tail : scan c x next tr with
      | none => simp [scan, step, tail] at ok
      | some rest =>
        simp only [scan, step, tail, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at ok
        subst ops
        obtain ⟨balanced, found⟩ := ih tail
        refine ⟨by simpa [List.foldlM_cons, step] using balanced, ?_⟩
        intro mem
        rcases List.mem_append.mp mem with here | later
        · cases stack <;> simp at here
          refine ⟨[], tr, ?_, rfl⟩
          cases l with
          | tau => contradiction
          | vis e =>
            cases e <;> try contradiction
            case fence j o =>
              cases o <;> try contradiction
              simp [project] at here
              rw [here]
              rfl
            case memRead => simp [project] at here
        · obtain ⟨pre, post, eq, depth⟩ := found later
          exact ⟨l :: pre, post, by rw [eq]; rfl, by simpa [List.foldlM_cons, step] using depth⟩

/-- Each selected read needs a new barrier at the delivered depth.
Earlier ordered reads can occur in the same invocation. -/
theorem ordered_prefix {handler : Trace} {c : CpuId} {x : PhysAddr} {pre : List Op}
    (binding : (scan c x [] handler).map (· ++ [.read]) = some (pre ++ [.barrier, .read])) :
    handler.foldlM (Interrupt.track c) [] = some [] ∧ LocalBarrier c handler := by
  cases h : scan c x [] handler with
  | none => simp [h] at binding
  | some ops =>
    have eq : ops ++ [.read] = (pre ++ [.barrier]) ++ [.read] := by
      simpa [h] using binding
    have mem : Op.barrier ∈ ops := by rw [List.append_cancel_right eq]; simp
    exact ⟨(scan_sound h).1, (scan_sound h).2 mem⟩

theorem ordered {handler : Trace} {c : CpuId} {x : PhysAddr}
    (binding : (scan c x [] handler).map (· ++ [.read]) = some [.barrier, .read]) :
    handler.foldlM (Interrupt.track c) [] = some [] ∧ LocalBarrier c handler :=
  ordered_prefix (pre := []) binding

variable {P : Platform} {m : Memory.MemoryModel} {N : Nat}

abbrev System (P : Platform) (m : Memory.MemoryModel) := Memory.platform (Interrupt.platform P) m

/-- The controller, coherent memory and lifecycle projections must all
describe the same execution, including steps during handler suspension. -/
structure Implementation (M : MachineSemantics (System P m))
    (ports : Interrupt.Ports (Memory.platform P m)) (a : Accounting (System P m) N)
    (pending : MachineState (System P m) → List Transfer) : Prop where
  link : Link M a
  irq : Interrupt.Frame ports M
  memory : Memory.Reception.Frame (P := Interrupt.platform P) (m := m) M pending

/-- Check the interval from completion to any ordered byte load.
One generation owns the byte. The device contract must bind the request
to this completion. Source identity alone cannot establish causality. -/
def HandlerSafe (M : MachineSemantics (System P m))
    (ports : Interrupt.Ports (Memory.platform P m)) (a : Accounting (System P m) N)
    (pending : MachineState (System P m) → List Transfer) (script : List Op) : Prop :=
  ∀ {start before done ready entry reader after prior wait handler}
    (tx : Transfer) (b : UInt8) (c v : Nat) (val : UInt64) (i : Fin N),
    a.project start = init N → Steps M start prior before →
    a.overlaps i tx.pa 1 → Memory.DrainedAt start.memorySys tx.pa →
    Memory.checkDrained m tx.pa prior = true →
    (∀ y ∈ pending before, y.dev = tx.dev → y.id = tx.id → y = tx) →
    tx.payload = some b → M.step before (.vis (.dmaCompletion tx.dev tx.id)) done →
    done.irq.pending tx.dev v = false → Steps M done wait ready →
    (∀ j, ready.irq.routing j v c = true → ready.irq.pending j v = true → j = tx.dev) →
    M.step ready (.vis (.irqDeliver c v)) entry → Steps M entry handler reader →
    (scan c tx.pa [] handler).map (· ++ [.read]) = some script →
    Memory.Reception.Isolated M pending done tx.pa (wait ++ [.vis (.irqDeliver c v)] ++ handler) →
    M.step reader (.vis (.memRead c .normal tx.pa 1 val .none)) after →
    tx ∈ pending before ∧ pending done = (pending before).erase tx ∧
    .vis (.irqRaise tx.dev v) ∈ wait ∧ Interrupt.Deliverable ports ready c tx.dev v ∧
    reader.irq.inService c = v :: ready.irq.inService c ∧
    LocalBarrier c handler ∧ val = b.toUInt64 ∧
    a.slot before i ≠ .freed ∧ a.slot reader i ≠ .freed ∧
    ∀ t, Reachable M after t → a.slot t i = .freed →
      a.cpu t i = 0 ∧ a.irq t i = 0 ∧ a.dma t i = 0 ∧ ∀ l u, M.step t l u → ¬ a.access i l

theorem handler_safe {M : MachineSemantics (System P m)}
    {ports : Interrupt.Ports (Memory.platform P m)} {a : Accounting (System P m) N}
    {pending : MachineState (System P m) → List Transfer} {script : List Op}
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (impl : AllAssumptionsHold residual → Implementation M ports a pending)
    (checked : ∃ pre, script = pre ++ [.barrier, .read]) : HandlerSafe M ports a pending script := by
  intro start before done ready entry reader after prior wait handler tx b c v val i
    initial run inside clean drained unique payload complete fresh delay source deliver
    body binding quiet load
  obtain ⟨pre, eq⟩ := checked
  obtain ⟨balanced, barrier⟩ := ordered_prefix (binding.trans (congrArg some eq))
  have h := impl holds
  have empty := Memory.projected_drain h.memory.queues run clean drained
  obtain ⟨present, removed, stable⟩ := Memory.Reception.committed h.memory complete unique payload empty
  obtain ⟨raised, eligible, _, pushed⟩ := Interrupt.routed_delivery h.irq delay fresh source deliver
  have interval := (delay.trans (Steps.single deliver)).trans body
  have bytes := Memory.Reception.preserve_isolated h.memory interval quiet stable
  have toRead := (Steps.single complete).trans interval
  have reached := run.trans toRead
  have live := no_uaf (protocol_reachable a h.link initial reader ⟨_, reached⟩)
    (h.link.covered _ _ _ load i inside)
  refine ⟨present, removed, raised, eligible, (h.irq.balanced body balanced).trans pushed,
    barrier, Memory.Reception.load_value h.memory load bytes,
    fun dead => live (retired_suffix a h.link toRead i dead), live, ?_⟩
  rintro t ⟨_, suffix⟩ dead
  exact driver_no_access_after_free a residual (fun ok => (impl ok).link) holds initial
    ⟨_, (reached.trans (Steps.single load)).trans suffix⟩ i dead

end Klean.Lifecycle.Reception
