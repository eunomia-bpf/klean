import Solver.CallGraph.Budget

open Solver.CallGraph Klean.Llvm

namespace ContinuationDepth

private def body (name : String) (calls : List Callee) : Fn :=
  { name, params := [], ret := .void, blocks := [⟨"entry", calls.map fun callee =>
      ⟨none, .call { callee, args := [], ret := none }⟩, .ret none⟩] }

private def graph (height : Nat) : Graph := .fork 2
  (.fork 1
    (.leaf 0 ⟨10, 0, 0, [], [], []⟩)
    (.leaf 1 ⟨11, 1, 0, [], [.known 0 0 0 ⟨[0], [], [0]⟩], []⟩))
  (.leaf 2 ⟨12, height, 0, [], [.known 0 0 0 ⟨[0, 1], [], [0, 1]⟩], []⟩)

-- The first call can skip the intermediate rank. After the pop, the
-- second call can still take the longer path through the wrapper.
private def program : Budget.Code := .fork 2
  (.fork 1
    (.leaf 0 ⟨⟨10, body "leaf" [], []⟩, [], 1⟩)
    (.leaf 1 ⟨⟨11, body "wrap" [.fn "leaf"], [("@leaf", [0])]⟩, [], 4⟩))
  (.leaf 2 ⟨⟨12, body "run" [.indirect (.reg "p"), .indirect (.reg "p")],
    [("%p", [0, 1])]⟩, [], 13⟩)

example : Budget.DepthVerified (graph 2) program := Budget.depthVerified (by decide +kernel)

-- An equal-rank edge is valid for effect propagation alone. Budget
-- must reject it even with the full thirteen steps available.
example : check (graph 1) = true := by decide +kernel
example : Budget.checkPart (graph 1) program program = false := by decide +kernel

end ContinuationDepth
