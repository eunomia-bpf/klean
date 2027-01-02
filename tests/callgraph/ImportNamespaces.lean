import Solver.CallGraph.Budget

/-! One caller imports the same spelling through the two disjoint
namespaces: `@shared` binds directly to key 0 and `%shared` binds
indirectly to key 1, with distinct costs. The valid certificate prices
each binding separately, so confusing the namespaces, or losing a
binding, must fail. -/
namespace ImportNamespaces
open Solver.CallGraph Solver.Core Klean.Llvm
open Solver.CallGraph.Budget

private def invocation (callee : Callee) : Stmt :=
  ⟨none, .call { callee, args := [], ret := none }⟩

private def leaf (name : String) (extra : List Stmt := []) : Fn :=
  { name, params := [], ret := .void, blocks := [⟨"entry", extra, .ret none⟩] }

private def unit : Stmt := ⟨none, .binop .add {} 32 (.int 32 0) (.int 32 0)⟩

-- Keys 0 and 1 have distinct implementations, costs and ranks; key 2 is
-- the shared caller. The indirect site must be able to select both
-- callees, and the direct site only key 0.
private def graph : Graph := .fork 2
  (.fork 1 (.leaf 0 ⟨20, 0, 0, [], [], []⟩) (.leaf 1 ⟨21, 1, 0, [], [], []⟩))
  (.leaf 2 ⟨22, 2, 0, [], [.known 0 0 0 ⟨[0, 1], [], [0, 1]⟩, .known 0 0 0 ⟨[0], [], [0]⟩], []⟩)

private def caller : Fn :=
  { name := "caller", params := [], ret := .void,
    blocks := [⟨"entry", [invocation (.fn "shared"), invocation (.indirect (.reg "shared"))],
      .ret none⟩] }

private def entry (b : ReadOnly.Body) (limit : Nat) : Budget.Entry :=
  ⟨b, [], limit⟩

private def program (direct indirect : List Nat) : Budget.Code := .fork 2
  (.fork 1 (.leaf 0 (entry ⟨20, leaf "shared", []⟩ 1))
            (.leaf 1 (entry ⟨21, leaf "other" [unit], []⟩ 2)))
  (.leaf 2 (entry ⟨22, caller, [("@shared", direct), ("%shared", indirect)]⟩ 8))

private theorem namespaces : Budget.Verified (program [0] [0, 1]) :=
  Budget.verified (g := graph) (by decide +kernel)

-- The two spellings resolve through different namespaces, independently
-- of what either spelling names elsewhere.
example : ReadOnly.Body.targets
    ⟨22, caller, [("@shared", [0]), ("%shared", [0, 1])]⟩
    { callee := .fn "shared", args := [], ret := none } = [0] := by decide +kernel
example : ReadOnly.Body.targets
    ⟨22, caller, [("@shared", [0]), ("%shared", [0, 1])]⟩
    { callee := .indirect (.reg "shared"), args := [], ret := none } = [0, 1] := by decide +kernel

-- Rebinding the direct spelling to the indirect callee, or dropping the
-- register binding while the symbol still exists, breaks the budget.
example : Budget.checkPart graph (program [1] [0, 1]) (program [1] [0, 1]) = false := by
  decide +kernel
example : Budget.checkPart graph (program [0] []) (program [0] []) = false := by
  decide +kernel
example : Budget.checkPart graph (program [] [0, 1]) (program [] [0, 1]) = false := by
  decide +kernel

end ImportNamespaces
