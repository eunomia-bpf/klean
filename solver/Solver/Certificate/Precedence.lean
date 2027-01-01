import Solver.Certificate.Execution
import Solver.EndToEnd.Order

/-! Precedence on every prefix of a single coherent transaction. Delivery
requires a completed transfer. Retirement may instead cancel the request. -/
namespace Solver.Machine.Transaction
open Solver.Core Solver.EndToEnd

structure OrderPolicy where
  beforeFetch : List Op
  beforeConsume : List Op
  beforeReset : List Op

variable (policy : OrderPolicy)

def submission : List Action :=
  policy.beforeFetch.map (.run false)

def completion : List Action :=
  submission policy ++ [.advance .posted, .advance .outstanding, .advance .completed]

def prerequisites : Action → List Action
  | .advance .posted => submission policy
  | .advance .outstanding => submission policy ++ [.advance .posted]
  | .advance .completed => submission policy ++ [.advance .posted, .advance .outstanding]
  | .advance .pending => completion policy
  | .run true .consume => completion policy ++ [.advance .pending] ++
      policy.beforeConsume.map (.run true)
  | .ack => [.run false .reset]
  | _ => []

def teardown (x : State) : List Action :=
  if x.freed then
    policy.beforeReset.map (.run false) ++ [.run false .reset, .ack, .run false .reclaim]
  else []

variable (b : Binding) (regs : Registers) (p : Program)

def checkOrder (n : Nat) : Bool :=
  Order.check (choices p) (prerequisites policy) (teardown policy) n (initial p) []

/-- The converse direction of schedule replay. No CPU, asynchronous
transition or alternative reset response is omitted by the enumerator. -/
theorem choices_cover :
    ContractSatisfied (execution b regs p) (encode (initial p))
      (Order.coverage (choices p) (execution b regs p) (decode b) (initial p)
        (Action.label b regs)) where
  initPre := rfl
  reachPost _ _ := trivial
  traceOk _ _ _ := trivial
  stepGuar s _ t _ _ := by
    intro l hs
    rcases hs with ⟨y, mem, rfl, rfl⟩ | ⟨y, mem, rfl, rfl⟩
    · generalize decode b s = x at *
      cases front : (x.irq ++ x.code).head? with
      | none =>
        have empty := List.head?_eq_none_iff.mp front
        obtain ⟨irq, code⟩ := List.append_eq_nil_iff.mp empty
        simp [cpu, irq, code] at mem
      | some op =>
        refine ⟨.run (!x.irq.isEmpty) op, List.mem_append_left _ ?_, ?_⟩
        · simp only [front, decode_encode]
          exact List.mem_map.mpr ⟨y, mem, rfl⟩
        · simp [issued, front, Action.label]
    · let act := if (decode b s).resetting && !y.resetting then Action.ack
                 else .advance (decode b s).bus
      refine ⟨act, List.mem_append_right _ (List.mem_map.mpr ⟨y, mem, rfl⟩), ?_⟩
      unfold act response
      split <;> cases (decode b s).bus <;> rfl

def precedence : Contract platform :=
  Order.ordering (choices p) (prerequisites policy) (teardown policy) (execution b regs p)
    (encode (initial p)) (decode b) (initial p) (Action.label b regs)

theorem precedence_satisfied {n : Nat} (ok : checkOrder policy p n = true) :
    ContractSatisfied (execution b regs p) (encode (initial p)) (precedence policy b regs p) :=
  Order.satisfied _ _ _ _ _ _ _ _ ok (choices_cover b regs p)

/-- Every fetch has a strict prefix containing the required submission events.
This statement uses the physical addresses and register in the binding. -/
theorem fetch_prefix
    {s t : Snapshot} {tr : Trace}
    (order : (precedence policy b regs p).traceSafe tr)
    (path : Steps (execution b regs p) (encode (initial p)) tr s)
    (step : (execution b regs p).step s
      (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t) :
    ((submission policy).map (Action.label b regs)).Sublist tr := by
  obtain ⟨act, _, eq, _, _, rfl, sub⟩ := order s path _ _ step
  have earlier := sub.map (Action.label b regs)
  cases act with
  | run _ op => cases op <;> cases eq
  | advance bus => cases bus <;> first | exact earlier | cases eq
  | ack => cases eq

theorem fetch_ordered
    (sat : ContractSatisfied (execution b regs p) (encode (initial p)) (precedence policy b regs p))
    {s t : Snapshot} {tr : Trace}
    (path : Steps (execution b regs p) (encode (initial p)) tr s)
    (step : (execution b regs p).step s
      (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t) :
    ((submission policy).map (Action.label b regs)).Sublist tr :=
  fetch_prefix policy b regs p (sat.traceOk tr s path) path step

def orderedRetirement : Contract platform :=
  joint (precedence policy b regs p)
    (retirement (execution b regs p) (encode (initial p)) (region b))

/-- Discharge both parts on the same projected execution. The physical
implementation still needs a binding to this execution and device. -/
theorem ordered_retirement {n : Nat}
    (safe : check p n = true) (ordered : checkOrder policy p n = true) :
    ContractSatisfied (execution b regs p) (encode (initial p))
      (orderedRetirement policy b regs p) :=
  joint_satisfied.mpr ⟨precedence_satisfied policy b regs p ordered,
    retirement_refined _ _ (decode b) _ _ (deps := []) safe
      (fun _ => implementation b regs p) ⟨device_spec b regs p, trivial⟩⟩

/-- A failing replay alone is insufficient. Exhibit a concrete prefix
without a release from which a descriptor fetch is enabled. -/
theorem missing_release {ops : List Op}
    (needed : Op.release ∈ policy.beforeFetch) (missing : Op.release ∉ ops)
    (witness : follows p (fun x => x.bus == .posted)
      (ops.map (.run false)) (initial p) = true) :
    ¬ ContractSatisfied (execution b regs p) (encode (initial p))
      (orderedRetirement policy b regs p) := by
  intro sat
  obtain ⟨x, path, posted⟩ := follows_sound b regs p witness
  have bus := beq_iff_eq.mp posted
  let y := { x with bus := Bus.outstanding, dmaFault := x.dmaFault || x.freed || !x.visible }
  have fetch : (execution b regs p).step (encode x)
      (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) (encode y) :=
    Or.inr ⟨y, by simp [device, bus, y], by simp [response, bus, y], rfl⟩
  have earlier := fetch_ordered policy b regs p (joint_satisfied.mp sat).1 path fetch
  have fence := earlier.subset (List.mem_map_of_mem
    (f := Action.label b regs) (List.mem_map_of_mem (f := Action.run false) needed))
  obtain ⟨a, mem, eq⟩ := List.mem_map.mp fence
  obtain ⟨op, member, rfl⟩ := List.mem_map.mp mem
  cases op <;> first | exact missing member | cases eq

theorem late_access (violation : ¬ noAccessAfterFree (execution b regs p)
    (encode (initial p)) (region b)) :
    ¬ ContractSatisfied (execution b regs p) (encode (initial p))
      (orderedRetirement policy b regs p) := by
  intro sat
  apply violation
  intro s hr freed l t step
  exact ((joint_satisfied.mp sat).2.reachPost s hr freed [l] t
    (Steps.single step)).2 l (by simp)

end Solver.Machine.Transaction
