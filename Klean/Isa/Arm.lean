import Arm.Exec

/-!
Instance of the refinement shape for the real `LNSym` ARM64 model
(`leanprover/LNSym`, `Arm.Exec`): `run` over the decoded ARM instructions.
-/
namespace Klean.Isa.Arm

/-- Zero steps leave the state unchanged. -/
theorem run_zero (s : ArmState) : run 0 s = s := rfl

/-- Initial PC of the default ARM state is 0. -/
theorem pc_default : read_base_pc ArmState.default = 0#64 := rfl

end Klean.Isa.Arm
