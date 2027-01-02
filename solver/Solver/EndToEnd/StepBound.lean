import Solver.Flow.StepBound
import Solver.Isa.StraightTemplate

/-! Step bounds for functions with inline assembly.

`VerifiedReturning` counts every resumed call as one step, an assembly
statement included. That reading of a statement is only meaningful when its
template runs once through to the next statement, so the templates are
restricted to `Isa.StraightTemplate`. An implementation must still bind each
statement to the instructions in the linked image. -/
namespace Solver.EndToEnd.StepBound
open Klean.Llvm Solver.Isa

def straightStatement (st : Stmt) : Bool :=
  match st.body with
  | .call { callee := .asm template _, .. } => StraightTemplate.straight template
  | _ => true

/-- A `callbr` terminator chooses its successor in assembly, so its block
cannot be counted as one straight step through to a fixed successor. -/
def straightTerminator (t : Term) : Bool :=
  match t with
  | .callbr _ _ _ => false
  | _ => true

def straightTemplates (f : Fn) : Bool :=
  f.blocks.all fun b => b.body.all straightStatement && straightTerminator b.term

def VerifiedTemplates (f : Fn) (r : Ranks) (limit : Nat) : Prop :=
  straightTemplates f = true ∧ VerifiedReturning f r limit

theorem verifiedTemplates {f : Fn} {r : Ranks} {limit : Nat}
    (ok : (straightTemplates f && check f r limit) = true) : VerifiedTemplates f r limit := by
  obtain ⟨straight, bound⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨straight, verifiedReturning bound⟩

end Solver.EndToEnd.StepBound
