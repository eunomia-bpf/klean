import Solver.Llvm.Semantics

/-! Negative soundness tests for dangling control-flow targets: a `br`,
`cbr` or `switch` naming a label no block defines, and a function with no
`entry` block, must reject (`none`) instead of falling through to a
default or producing a word. Each rejection is paired with the untampered
target, which reaches its return. -/

open Klean.Llvm

-- An unconditional branch to a missing label rejects on the next lookup.
example : runEntry { name := "b", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .br "nowhere"⟩] } 2 [] = none := by decide
-- The same branch to a defined block returns its word.
example : runEntry { name := "b", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .br "done"⟩, ⟨"done", [], .ret (some (.int 32 7))⟩] } 2 [] = some 7 := by decide
-- A taken `cbr` arm naming a missing label rejects, even though the other
-- arm is defined.
example : runEntry { name := "c", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .cbr (.int 1 1) "nowhere" "done"⟩,
    ⟨"done", [], .ret (some (.int 32 7))⟩] } 2 [] = none := by decide
-- The untaken arm is irrelevant: a defined taken arm returns.
example : runEntry { name := "c", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .cbr (.int 1 1) "done" "nowhere"⟩,
    ⟨"done", [], .ret (some (.int 32 7))⟩] } 2 [] = some 7 := by decide
-- The false arm naming a missing label rejects when the condition is 0.
example : runEntry { name := "c", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .cbr (.int 1 0) "done" "nowhere"⟩,
    ⟨"done", [], .ret (some (.int 32 7))⟩] } 2 [] = none := by decide
-- A `switch` case naming a missing label rejects on the matching selector.
example : runEntry { name := "s", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .switch (.int 32 1) "done" [⟨1, "nowhere"⟩]⟩,
    ⟨"done", [], .ret (some (.int 32 7))⟩] } 2 [] = none := by decide
-- A non-matching selector with a missing default rejects the same way.
example : runEntry { name := "s", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .switch (.int 32 2) "nowhere" [⟨1, "done"⟩]⟩,
    ⟨"done", [], .ret (some (.int 32 7))⟩] } 2 [] = none := by decide
-- The untampered switch dispatches to the matching case.
example : runEntry { name := "s", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .switch (.int 32 1) "done" [⟨1, "one"⟩]⟩,
    ⟨"done", [], .ret (some (.int 32 0))⟩, ⟨"one", [], .ret (some (.int 32 1))⟩] } 2 [] = some 1 := by decide
-- A function whose only block is not called `entry` never starts.
example : runEntry { name := "e", params := [], ret := .i 32, blocks := [
    ⟨"start", [], .ret (some (.int 32 7))⟩] } 2 [] = none := by decide
