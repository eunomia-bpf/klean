import Solver.Isa.Instruction

namespace Solver.EndToEnd.Instruction
open Solver.Core

variable {p : Platform} (M : MachineSemantics (Target p)) (init : MachineState (Target p))
  (dispatch : Dispatch p) (table : Table)

/-- Replace just this occurrence contract. The dispatch and byte binding
remain a premise alongside the caller's other obligations. -/
theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : Verified table)
    (caller : AllAssumptionsHold (requiresContract M init name
      (contract M init dispatch table) :: rest) → goal) :
    AllAssumptionsHold (residual M dispatch table ++ rest) → goal :=
  Solver.EndToEnd.dischargeWith caller (proof M init dispatch)

end Solver.EndToEnd.Instruction
