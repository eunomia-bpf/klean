import Solver.CallGraph

open Solver.CallGraph Solver.Core

namespace CallGraphTests

private def target (j : Nat) : Site := .known 0 ⟨[j], [], [j]⟩

private def pair (a b : Row) : Graph := .fork 1 (.leaf 0 a) (.leaf 1 b)

-- Two mutually recursive bodies, one writing, and an acyclic caller.
private def graph : Graph := .fork 2
  (pair ⟨0, 0, 0, [], [target 1], [.write]⟩ ⟨0, 0, 0, [.write], [target 0], [.write]⟩)
  (.leaf 2 ⟨0, 1, 1, [], [.known 0 ⟨[0], [1], [0, 1]⟩], [.write]⟩)

example : Verified graph := verified (by decide +kernel)

-- Losing the effect on the back edge, wrong ABI, missing row or reversed rank.
example : check (pair ⟨0, 0, 0, [], [target 1], []⟩ ⟨0, 0, 0, [.write], [target 0], [.write]⟩) =
    false := by decide +kernel
example : check (.leaf 0 ⟨0, 0, 1, [], [target 0], []⟩) = false := by decide +kernel
example : check (.leaf 0 ⟨0, 0, 0, [], [target 1], []⟩) = false := by decide +kernel
example : check (pair ⟨0, 0, 0, [], [target 1], []⟩ ⟨0, 1, 0, [], [], []⟩) = false := by decide +kernel

-- Missing an initial field or an allowed replacement invalidates inclusion.
example : Table.check ⟨[0, 1], [], [0]⟩ = false := by decide +kernel
example : Table.check ⟨[0], [1], [0]⟩ = false := by decide +kernel
example : Table.check ⟨[], [], []⟩ = false := by decide +kernel

-- Arbitrary result data can coexist with a resource frame or a read-only frame.
example : Verified (.leaf 0 ⟨0, 0, 0, [], [.unknown true false], [.result, .write]⟩) :=
  verified (by decide +kernel)
example : Verified (.leaf 0 ⟨0, 0, 0, [], [.unknown false true], [.result, .resource]⟩) :=
  verified (by decide +kernel)
example : check (.leaf 0 ⟨0, 0, 0, [], [.unknown true true], [.result]⟩) = false := by decide +kernel

-- A constant table needs no ownership predicate. The selector may vary.
example {P : Platform} {M : MachineSemantics P} {init : MachineState P}
    (select : MachineState P → Bool) (s : MachineState P) (hr : Reachable M init s) :
    (if select s then 5 else 9) ∈ ([5, 9] : List Nat) := by
  let t : Table := ⟨[5, 9], [], [5, 9]⟩
  let read := fun (_ : MachineState P) (i : Nat) => t.initial[i]?.getD 0
  have bound : Binding M init t read (fun _ _ => False) :=
    ⟨fun i j h => by simp [read, h], fun _ _ _ _ _ _ _ => .inl rfl⟩
  apply included (actual := fun u => some (if select u then 5 else 9))
    (by decide +kernel) bound _ s _ hr rfl
  intro u j _ h
  cases h
  cases hsel : select u
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨0, by decide, rfl⟩

end CallGraphTests
