import Solver.EndToEnd.Order

/-! A label-preserving projection transports the entire contract, including
trace obligations. All implementation dependencies stay in the ledger. -/
namespace Solver.EndToEnd
open Solver.Core

variable {P Q : Platform} {M : MachineSemantics P} {N : MachineSemantics Q}
  {init : MachineState P} (f : MachineState P → MachineState Q)

def pullback (c : Contract Q) : Contract P where
  pre s := c.pre (f s)
  post s := c.post (f s)
  rely s t := c.rely (f s) (f t)
  guarantee s t := c.guarantee (f s) (f t)
  traceSafe := c.traceSafe

def PreservesSteps (M : MachineSemantics P) (N : MachineSemantics Q) : Prop :=
  ∀ ⦃s l t⦄, M.step s l t → N.step (f s) l (f t)

variable {f}

theorem PreservesSteps.trace (h : PreservesSteps f M N) {tr s}
    (run : Steps M init tr s) : Steps N (f init) tr (f s) := by
  induction run with
  | refl => exact .refl _
  | step first _ ih => exact .step (h first) ih

theorem PreservesSteps.reaches (h : PreservesSteps f M N) {s}
    (hr : Reachable M init s) : Reachable N (f init) (f s) :=
  hr.imp fun _ run => h.trace run

theorem PreservesSteps.satisfied (h : PreservesSteps f M N) {c : Contract Q}
    (impl : ContractSatisfied N (f init) c) : ContractSatisfied M init (pullback f c) where
  initPre := impl.initPre
  stepGuar _ _ _ hr step := impl.stepGuar _ _ _ (h.reaches hr) (h step)
  reachPost _ hr := impl.reachPost _ (h.reaches hr)
  traceOk _ _ run := impl.traceOk _ _ (h.trace run)

theorem PreservesSteps.discharge {name : String} {goal : Prop} {c : Contract Q}
    {deps rest : List Assumption} (h : PreservesSteps f M N)
    (caller : AllAssumptionsHold (requiresContract M init name (pullback f c) :: rest) → goal)
    (callee : AllAssumptionsHold deps → ContractSatisfied N (f init) c)
    (ledger : AllAssumptionsHold (deps ++ rest)) : goal :=
  dischargeWith caller (fun a => h.satisfied (callee a)) ledger

/-- Discharge an intersection across a projection. The local implementation
can observe information erased by the projection. Neither dependency list
is allowed to justify the other implementation. -/
theorem PreservesSteps.dischargeJoint {name : String} {goal : Prop}
    {outer : Contract Q} {inner : Contract P} {left right rest : List Assumption}
    (h : PreservesSteps f M N)
    (caller : AllAssumptionsHold
      (requiresContract M init name (joint (pullback f outer) inner) :: rest) → goal)
    (projected : AllAssumptionsHold left → ContractSatisfied N (f init) outer)
    (concrete : AllAssumptionsHold right → ContractSatisfied M init inner)
    (ledger : AllAssumptionsHold (left ++ (right ++ rest))) : goal := by
  refine h.discharge (name := name) (rest := right ++ rest) ?_ projected ledger
  intro a
  refine dischargeWith (name := name) (rest := rest) ?_ concrete a.2
  intro b
  exact caller ⟨joint_satisfied.mpr ⟨a.1, b.1⟩, b.2⟩

end Solver.EndToEnd
