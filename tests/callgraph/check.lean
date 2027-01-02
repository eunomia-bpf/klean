import Solver.CallGraph

open Solver.CallGraph Solver.Core

namespace CallGraphTests

private def target (j : Nat) : Site := .known 0 0 0 ⟨[j], [], [j]⟩

private def pair (a b : Row) : Graph := .fork 1 (.leaf 0 a) (.leaf 1 b)

-- Two mutually recursive bodies, one writing, and an acyclic caller.
private def graph : Graph := .fork 2
  (pair ⟨0, 0, 0, [], [target 1], [.write]⟩ ⟨0, 0, 0, [.write], [target 0], [.write]⟩)
  (.leaf 2 ⟨0, 1, 1, [], [.known 0 0 0 ⟨[0], [1], [0, 1]⟩], [.write]⟩)

example : Verified graph := verified (by decide +kernel)

-- Losing the effect on the back edge, wrong ABI, missing row or reversed rank.
example : check (pair ⟨0, 0, 0, [], [target 1], []⟩ ⟨0, 0, 0, [.write], [target 0], [.write]⟩) =
    false := by decide +kernel
example : check (.leaf 0 ⟨0, 0, 1, [], [target 0], []⟩) = false := by decide +kernel
example : check (.leaf 0 ⟨0, 0, 0, [], [target 1], []⟩) = false := by decide +kernel
example : check (pair ⟨0, 0, 0, [], [target 1], []⟩ ⟨0, 1, 0, [], [], []⟩) = false := by decide +kernel

-- A candidate keeps every fallback effect, whatever its listed targets do.
private def installed (effects : List Effect) (target : Site := .candidate 0 0 0 ⟨[0], [], [0]⟩ true true) :
    Graph := pair ⟨0, 0, 0, [], [], []⟩ ⟨0, 0, 0, [], [target], effects⟩

example : Verified (installed [.result, .write, .resource]) := verified (by decide +kernel)
example : [[.write, .resource], [.result, .resource], [.result, .write]].all
    (fun effects => !check (installed effects)) = true := by decide +kernel
-- The same rows pass once the targets are the whole of a known site.
example : check (installed [] (.known 0 0 0 ⟨[0], [], [0]⟩)) = true := by decide +kernel
-- Its table is still checked.
example : check (installed [.result, .write, .resource]
    (.candidate 0 0 1 ⟨[0], [], [0]⟩ true true)) = false := by decide +kernel
example : check (installed [.result, .write, .resource]
    (.candidate 0 0 0 ⟨[0], [], []⟩ true true)) = false := by decide +kernel

-- Imports admit a known list, but not one which a candidate site shares.
example : ReadOnly.admits ⟨0, 0, 0, [], [target 0], []⟩ [0] (fun _ => true) = true := by
  decide +kernel
example : ReadOnly.admits ⟨0, 0, 0, [], [target 0, .candidate 0 0 0 ⟨[0], [], [0]⟩ false false], []⟩ [0]
    (fun _ => true) = false := by decide +kernel

-- Missing an initial field or an allowed replacement invalidates inclusion.
example : Table.check ⟨[0, 1], [], [0]⟩ = false := by decide +kernel
example : Table.check ⟨[0], [1], [0]⟩ = false := by decide +kernel
example : Table.check ⟨[], [], []⟩ = false := by decide +kernel

-- Arbitrary result data can coexist with a resource frame or a read-only frame.
example : Verified (.leaf 0 ⟨0, 0, 0, [], [.unknown 0 0 true false], [.result, .write]⟩) :=
  verified (by decide +kernel)
example : Verified (.leaf 0 ⟨0, 0, 0, [], [.unknown 0 0 false true], [.result, .resource]⟩) :=
  verified (by decide +kernel)
example : check (.leaf 0 ⟨0, 0, 0, [], [.unknown 0 0 true true], [.result]⟩) = false := by decide +kernel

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

namespace LinkedCalls
open Solver.CallGraph.Linked

-- The inner CALL saves 21. Both returns read their own pushed words.
private def nested : Call :=
  ⟨0, [0xe8, 11, 0, 0, 0], [0x90], [], [16], 16,
    [(16, 2, 8, [0xe8, 11, 0, 0, 0]), (21, 1, 0, [0xc3]), (32, 0, 0, [0xc3])], false⟩

example : nested.check = true := by decide +kernel
example : Call.check { nested with peak := 8 } = false := by decide +kernel
example : Call.check { nested with targets := [32] } = false := by decide +kernel
example : Call.check { nested with continuation := [0xe8] } = false := by decide +kernel
example : Call.check { nested with rows := nested.rows.take 1 ++ nested.rows.drop 2 } = false :=
  by decide +kernel
example : Call.check { nested with rows := (32, 3, 0, [0xc3]) :: nested.rows.take 2 } = false :=
  by decide +kernel
example : Call.check { nested with rows := (32, 0, 0, [0x48, 0x89, 4, 0x24]) :: nested.rows } =
    false := by decide +kernel

-- RIP-relative load at 64. Either branch outcome must be safe, even
-- when the taken branch stays in the same component indefinitely.
private def fixed : Call :=
  ⟨0, [0xff, 0x15, 58, 0, 0, 0], [0x90], [(64, 16)], [16], 8,
    [(16, 1, 0, [0x74, 0xfe]), (18, 0, 0, [0xc3])], false⟩

example : fixed.check = true := by decide +kernel
example : Call.check { fixed with slots := [(72, 16)] } = false := by decide +kernel
example : Call.check { fixed with slots := [(64, 18)] } = false := by decide +kernel
example : Call.check { fixed with rows := fixed.rows.take 1 } = false := by decide +kernel

private def file (target : Nat) : Solver.Binary.Artifact.File :=
  ⟨72, .leaf (0x900000003a15ff + (0xc3fe74 <<< 128) + (target <<< 512))⟩

example : inspect (file 16) ⟨0, 19, 0, 19, false⟩ ⟨64, 8, 64, 8, false⟩ fixed = true :=
  by decide +kernel
example : inspect (file 18) ⟨0, 19, 0, 19, false⟩ ⟨64, 8, 64, 8, false⟩ fixed = false :=
  by decide +kernel

-- A dynamic selector needs an address bound and both implementations.
private def indexed : Call :=
  { fixed with
    bytes := [0xff, 0x14, 0xc5, 64, 0, 0, 0], indexed := true,
    slots := [(64, 16), (72, 32)], targets := [16, 32], rows := (32, 0, 0, [0xc3]) :: fixed.rows }

example : indexed.check = true := by decide +kernel
example : Call.check { indexed with indexed := false } = false := by decide +kernel
example : Call.check { indexed with targets := [16] } = false := by decide +kernel
example : Call.check { indexed with rows := fixed.rows } = false := by decide +kernel

-- With no supported bodies the same bytes justify the transfer only.
example : Call.check { indexed with rows := [] } false = true := by decide +kernel
example : Call.check { indexed with rows := [] } true = false := by decide +kernel
example : Call.check { indexed with rows := [], targets := [16] } false = false :=
  by decide +kernel

end LinkedCalls

namespace ReturnTests
open Klean.Llvm Solver.CallGraph.Returns

private def graph : Graph := .fork 2
  (.fork 1 (.leaf 0 ⟨11, 0, 4, [.result], [], [.result]⟩)
           (.leaf 1 ⟨12, 0, 4, [.result], [], [.result]⟩))
  (.leaf 2 ⟨13, 1, 5, [], [.known 0 0 4 ⟨[0, 1], [], [0, 1]⟩], [.result]⟩)

private def result (i : Nat) (v : Val) (lo := 0) (hi := 1) : Body :=
  let fn : Fn := { name := "value", params := [], ret := .i 8, blocks := [⟨"entry", [], .ret (some v)⟩] }
  ⟨i, i + 11, ⟨fn, [], 0, some (some ⟨lo, hi⟩), false⟩, []⟩

private def both : Group graph :=
  ⟨2, 4, ⟨[0, 1], [], [0, 1]⟩,
   [⟨result 0 (.int 8 0) 0 0, Returns.verified (by decide +kernel)⟩,
    ⟨result 1 (.int 8 1) 1 1, Returns.verified (by decide +kernel)⟩]⟩

private def route : Route graph := ⟨"fp", both, supplies (by decide +kernel)⟩

private def imports := [route]

-- Both endpoints must be covered by the interface found under this register.
example : (interface route).post = some (some ⟨0, 1⟩) := by decide +kernel
example : route.check [{ interface route with post := Reduced.exactWord 0 }] = false := by decide +kernel
example : route.check [{ interface route with post := Reduced.exactWord 1 }] = false := by decide +kernel
example : route.check [interface { route with register := "other" }] = false := by decide +kernel

-- A successful callee return really resumes the caller with that response.
example {rows fn n f resolve k j a m v}
    (run : Reduced.Execution rows (replies imports) fn n (.running f))
    (step : Effect.next resolve f = .vis (.call (portFor "fp")) k)
    (mem : j ∈ both.slots.targets) (found : both.lookup j = some a)
    (child : Reduced.Prefix a.rows a.root.fn m (.halted v)) :
    Reduced.Execution rows (replies imports) fn (n + 1) (k (Reduced.response v)) :=
  accepts (route := route) List.mem_cons_self run step mem found child

private def caller : Fn :=
  let call : Call := { callee := .indirect (.reg "fp"), args := [], ret := some (.i 8) }
  { name := "choose", params := [("fp", .ptr)], ret := .void,
    blocks := [⟨"entry", [⟨some "x", .call call⟩], .switch (.reg "x") "other" [⟨0, "zero"⟩]⟩,
      ⟨"other", [], .ret none⟩, ⟨"zero", [], .ret none⟩] }

example : Linked imports caller [] := linked (by decide +kernel)
example : checkLinked (g := graph) [] caller [] = false := by decide +kernel
example : checkLinked imports { caller with name := port } [] = false := by decide +kernel
example : checkLinked imports { caller with name := portFor "fp" } [] = false := by decide +kernel
example : checkLinked imports (link imports caller) [] = false := by decide +kernel
example : (result 0 .poison).check graph = false := by decide +kernel
example : (result 0 (.int 8 2)).check graph = false := by decide +kernel
example : ({ result 0 (.int 8 1) with implementation := 12 }).check graph = false := by
  decide +kernel
example : ({ both with bodies := both.bodies.take 1 }).check = false := by decide +kernel
example : ({ both with slots := ⟨[0], [], [0]⟩ }).check = false := by decide +kernel
example : ({ both with abi := 5 }).check = false := by decide +kernel

end ReturnTests

namespace CallGraphTests
open Klean.Llvm

private def invocation (callee : Callee) : Stmt :=
  ⟨none, .call { callee, args := [], ret := none }⟩

private def function (name : String) (body : List Stmt) : Fn :=
  { name, params := [], ret := .void, blocks := [⟨"entry", body, .ret none⟩] }

-- Two recursive implementations, an immutable dispatch table and a wrapper.
private def calls : Graph := .fork 2
  (pair ⟨10, 0, 0, [], [target 1], []⟩ ⟨11, 0, 0, [], [target 0], []⟩)
  (pairUpper)
where
  pairUpper := Graph.fork 3
    (.leaf 2 ⟨12, 1, 0, [], [.known 0 0 0 ⟨[0, 1], [], [0, 1]⟩], []⟩)
    (.leaf 3 ⟨13, 2, 0, [], [target 2], []⟩)

private def code (slots : List Nat) (extra : List Stmt := []) : ReadOnly.Image := .fork 2
  (.fork 1
    (.leaf 0 ⟨10, function "a" (invocation (.fn "b") :: extra), [("@b", [1])]⟩)
    (.leaf 1 ⟨11, function "b" [invocation (.fn "a")], [("@a", [0])]⟩))
  (.fork 3
    (.leaf 2 ⟨12, function "dispatch" [invocation (.indirect (.reg "fp"))], [("%fp", slots)]⟩)
    (.leaf 3 ⟨13, function "wrapper" [invocation (.fn "dispatch")], [("@dispatch", [2])]⟩))

private theorem closed : ReadOnly.Verified (code [0, 1]) :=
  ReadOnly.verified (g := calls) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : ReadOnly.Discharged (code [0, 1]) [⟨2, [0, 1]⟩, ⟨3, [2]⟩] :=
  ReadOnly.discharge (g := calls) closed (by decide +kernel)

-- A caller cannot drop a slot, introduce an unknown target, or rely on
-- the effect projection when an actual implementation contains a store.
example : ReadOnly.checkPart calls (code [0]) (code [0]) = false := by decide +kernel
example : ReadOnly.ready calls (code [0, 1]) ⟨2, [0, 4]⟩ = false := by decide +kernel
example : ReadOnly.ready calls (code [0, 1]) ⟨2, []⟩ = false := by decide +kernel
example : ReadOnly.checkPart calls (code [0, 1])
    (code [0, 1] [⟨none, .store (.i 8) .null (.int 8 0) 1⟩]) = false := by decide +kernel
example : ReadOnly.checkPart calls (code [0, 1])
    (.leaf 0 ⟨11, function "a" [], []⟩) = false := by decide +kernel
example : ReadOnly.checkPart calls (code [0, 1])
    (.leaf 0 ⟨10, function "a" [invocation (.fn "unbound")], []⟩) = false := by decide +kernel

-- The second target enters the first. The caller must pay for both,
-- for each entry and return, and for both uses of the table.
private def dag : Graph := .fork 2
  (pair ⟨10, 0, 0, [], [], []⟩ ⟨11, 1, 0, [], [target 0], []⟩)
  (.leaf 2 ⟨12, 2, 0, [], [.known 0 0 0 ⟨[0, 1], [], [0, 1]⟩], []⟩)

private def bounded (n : Nat) (js : List Nat := [0, 1]) : Budget.Code := .fork 2
  (.fork 1
    (.leaf 0 ⟨⟨10, function "a" [], []⟩, [], 1⟩)
    (.leaf 1 ⟨⟨11, function "b" [invocation (.fn "a")], [("@a", [0])]⟩, [], 4⟩))
  (.leaf 2 ⟨⟨12, function "dispatch" [invocation (.indirect (.reg "fp")),
    invocation (.indirect (.reg "fp"))], [("%fp", js)]⟩, [], n⟩)

private theorem withinBudget : Budget.Verified (bounded 13) :=
  Budget.verified (g := dag) (by decide +kernel)

example : Budget.Discharged (bounded 13) [⟨2, [0, 1]⟩, ⟨1, [0]⟩] :=
  Budget.discharge (g := dag) withinBudget (by decide +kernel)

example : Budget.checkPart dag (bounded 12) (bounded 12) = false := by decide +kernel
example : Budget.checkPart dag (bounded 7 [0]) (bounded 7 [0]) = false := by decide +kernel
example : Budget.checkPart dag (bounded 5 []) (bounded 5 []) = false := by decide +kernel

-- A local branch cannot borrow less than the full cost of its successor.
private def branch (n : Nat) : Budget.Code := .leaf 0
  ⟨⟨10, { function "a" [] with blocks := [⟨"entry", [], .br "end"⟩,
    ⟨"end", [], .ret none⟩] }, []⟩, [("entry", n)], n + 1⟩

example : Budget.Verified (branch 1) := Budget.verified (g := dag) (by decide +kernel)
example : Budget.checkPart dag (branch 0) (branch 0) = false := by decide +kernel

-- Only calls decoded by the scalar semantics can omit the import.
private def scalar (name : String) : Budget.Code :=
  .leaf 0 ⟨⟨10, function "a" [⟨some "y", .call
    ⟨.fn name, [.int 32 42, .int 32 7], some (.i 32), false⟩⟩], []⟩, [], 2⟩

example : Budget.Verified (scalar "llvm.umin.i32") :=
  Budget.verified (g := dag) (by decide +kernel)
example : Budget.checkPart dag (scalar "llvm.umin.i32x") (scalar "llvm.umin.i32x") = false :=
  by decide +kernel

-- A syntactically present call may have no realizable body at this ABI.
private def mismatch : Graph := .fork 2
  (pair ⟨10, 0, 0, [], [], []⟩ ⟨11, 1, 1, [], [target 0], []⟩)
  (.leaf 2 ⟨12, 2, 0, [], [.known 0 0 0 ⟨[0, 1], [], [0, 1]⟩], []⟩)

example : Budget.checkPart mismatch (bounded 13) (bounded 13) = false := by decide +kernel

-- Even an unreachable recursive call cannot assume its own cost.
private def selfCall : Budget.Code := .leaf 0
  ⟨⟨10, { function "a" [] with blocks := [⟨"entry", [], .ret none⟩,
    ⟨"back", [invocation (.fn "a")], .ret none⟩] }, [("@a", [0])]⟩, [], 1⟩

example : Budget.checkPart (.leaf 0 ⟨10, 0, 0, [], [target 0], []⟩) selfCall selfCall = false :=
  by decide +kernel

end CallGraphTests

namespace CallGraphTests
open Klean.Llvm

private def loadWord : Stmt := ⟨some "x", .load (.i 32) (.reg "p") 4⟩
private def saveWord (v : Val) : Stmt := ⟨none, .store (.i 32) (.reg "p") v 4⟩

private def memoryGraph : Graph := .fork 2
  (pair ⟨10, 0, 0, [], [], []⟩ ⟨11, 1, 0, [.write], [], [.write]⟩)
  (.leaf 2 ⟨12, 2, 0, [], [.known 0 0 0 ⟨[0, 1], [], [0, 1]⟩], [.write]⟩)

private def tableMemory (before after : List Stmt := []) (slots : List Nat := [0, 1])
    (payload : Val := .reg "v") (writes := true) : Memory.Code := .fork 2
  (.fork 1
    (.leaf 0 ⟨⟨10, function "a" [loadWord], []⟩, false, [], none⟩)
    (.leaf 1 ⟨⟨11, { function "b" [saveWord payload] with params := [("v", .i 32)] }, []⟩,
      writes, ["entry"], some ["v"]⟩))
  (.leaf 2 ⟨⟨12, function "dispatch" (before ++ invocation (.indirect (.reg "fp")) :: after),
    [("%fp", slots)]⟩, true, [], none⟩)

example : Memory.Verified .order (tableMemory [loadWord]) :=
  Memory.verified (g := memoryGraph) (by decide +kernel)
example : Memory.Verified .defined (tableMemory [] [loadWord]) :=
  Memory.verified (g := memoryGraph) (by decide +kernel)

example : Memory.Discharged .defined (tableMemory []) [⟨2, [0, 1]⟩] :=
  Memory.discharge (g := memoryGraph) (Memory.verified (g := memoryGraph) (by decide +kernel))
    (by decide +kernel)

private def passes (goal : Memory.Goal) (c : Memory.Code) :=
  Memory.checkPart goal memoryGraph c c

-- A read in one alternative forbids an earlier store. A write in the
-- other forbids a later read, even when the caller itself never writes.
example : passes .order (tableMemory [saveWord .null]) = false := by decide +kernel
example : passes .order (tableMemory [] [loadWord]) = false := by decide +kernel
example : passes .order (tableMemory (writes := false)) = false := by decide +kernel
example : passes .order (tableMemory (slots := [0])) = false := by decide +kernel
example : passes .defined (tableMemory (payload := .poison)) = false := by decide +kernel
example : passes .defined (tableMemory [loadWord] [saveWord (.reg "x")]) = false := by decide +kernel
example : passes .defined (tableMemory [] [saveWord .null]) = true := by decide +kernel

private def recGraph : Graph := .leaf 0 ⟨10, 0, 0, [.write], [target 0], [.write]⟩

private def recursiveMemory (suffix : List Stmt) : Memory.Code :=
  .leaf 0 ⟨⟨10, function "a" ([loadWord, invocation (.fn "a"), saveWord .null] ++ suffix),
    [("@a", [0])]⟩, true, [], none⟩

example : Memory.Verified .order (recursiveMemory []) :=
  Memory.verified (g := recGraph) (by decide +kernel)
example : Memory.Verified .defined (recursiveMemory []) :=
  Memory.verified (g := recGraph) (by decide +kernel)
example : Memory.checkPart .order recGraph (recursiveMemory [loadWord])
    (recursiveMemory [loadWord]) = false := by decide +kernel

-- The continuation crosses a CFG edge. Omitting its mark cannot hide
-- a load after a nested write.
private def joinMemory (marked : List String) (tail : List Stmt) : Memory.Code :=
  .leaf 0 ⟨⟨10, { function "a" [] with blocks := [
    ⟨"entry", [loadWord, invocation (.fn "a")], .br "join"⟩,
    ⟨"join", tail, .ret none⟩] }, [("@a", [0])]⟩, true, marked, none⟩

example : Memory.Verified .order (joinMemory ["join"] [saveWord .null]) :=
  Memory.verified (g := recGraph) (by decide +kernel)
example : Memory.checkPart .order recGraph (joinMemory [] [loadWord])
    (joinMemory [] [loadWord]) = false := by decide +kernel
example : Memory.checkPart .order recGraph (joinMemory ["join"] [loadWord])
    (joinMemory ["join"] [loadWord]) = false := by decide +kernel

private def answer (name : String) (v : Val) : Fn :=
  { name, params := [], ret := .i 32, blocks := [⟨"entry", [], .ret (some v)⟩] }

private def dispatchStore (v : Val) (keys : List String) (slots := [0, 1])
    (extra : List Stmt := []) : Memory.Code :=
  let call : Call := { callee := .indirect (.reg "fp"), args := [], ret := some (.i 32) }
  let caller := { function "save" ([⟨some "x", .call call⟩] ++ extra ++ [saveWord (.reg "x")])
    with params := [("p", .ptr), ("fp", .ptr)] }
  .fork 2
    (.fork 1
      (.leaf 0 ⟨⟨10, answer "a" (.int 32 1), []⟩, false, [], none⟩)
      (.leaf 1 ⟨⟨11, answer "b" v, []⟩, false, [], none⟩))
    (.leaf 2 ⟨⟨12, caller, [("%fp", slots)]⟩, true, [], some keys⟩)

private def checkedPayload (code : Memory.Code) := Payload.checkPart memoryGraph code code

example : Payload.Verified (dispatchStore (.int 32 2) ["x"]) :=
  Payload.verified (g := memoryGraph) (by decide +kernel)

-- A proposal cannot hide a poisoned slot, omit the result register or
-- overwrite a tracked result with a potentially poisoned read.
example : checkedPayload (dispatchStore .poison ["x"]) = false := by decide +kernel
example : checkedPayload (dispatchStore .poison ["x"] [0]) = false := by decide +kernel
example : checkedPayload (dispatchStore .null []) = false := by decide +kernel
example : checkedPayload (dispatchStore .null ["x"] [0, 1] [loadWord]) = false := by decide +kernel

-- Keep the proposed source list fixed when overwriting the saved call result.
private def transformResult (op : String) (args : List Val) (dst := "x") : Memory.Code :=
  let call : Call := { callee := .fn op, args, ret := some (.i 32) }
  dispatchStore .null ["x"] [0, 1] [⟨some dst, .call call⟩]

-- Resume with the first slot's result and observe the next shared request.
private def storeAfterReturn (code : Memory.Code) (p : Word := 32) : Option EffectRequest := do
  let caller ← code.lookup 2
  let .running f ← Effect.enter caller.fn [p, 64] { mem := Mem.empty } | none
  let ⟨name, .call c⟩ :: rest := f.block.body | none
  let .running g := Payload.resumeCall f rest name c (.word 1) | none
  let resolve : Effect.Resolve := fun _ p _ => some p.toUInt64
  let .tau (.running h) := Effect.next resolve g | none
  let .vis req _ := Effect.next resolve h | none
  return req

example : Payload.Verified (transformResult "llvm.bswap.i32" [.reg "x"]) :=
  Payload.verified (g := memoryGraph) (by decide +kernel)
example : storeAfterReturn (transformResult "llvm.bswap.i32" [.reg "x"]) =
    some (.store .normal 32 4 0x01000000 .none) := rfl
example : checkedPayload (transformResult "llvm.umin.i32" [.reg "x", .poison]) = false :=
  by decide +kernel
example : checkedPayload (transformResult "llvm.fshl.i32" [.reg "x", .reg "y", .reg "x"]) =
    false := by decide +kernel
example : checkedPayload (transformResult "llvm.ctlz.i32" [.int 32 0, .int 1 1]) = false :=
  by decide +kernel
example : storeAfterReturn (transformResult "llvm.ctlz.i32" [.int 32 0, .int 1 1]) =
    some (.storePoison 32 4) := rfl
example : checkedPayload (transformResult "llvm.ctlz.i32" [.int 32 0, .int 1 1] "unused") =
    true := by decide +kernel

-- Use the returned word as the last index and store the low 32 bits.
-- Keep the proposed keys fixed when poisoning either operand.
private def indexedStore (base index : Val) : Memory.Code :=
  dispatchStore .null ["p", "x"] [0, 1] [⟨some "x", .gep (.arr 4 (.i 8)) base
    [⟨.i 64, .int 64 0⟩, ⟨.i 32, index⟩]⟩]

example : Payload.Verified (indexedStore (.reg "p") (.reg "x")) :=
  Payload.verified (g := memoryGraph) (by decide +kernel)
example : storeAfterReturn (indexedStore (.reg "p") (.reg "x")) (ptrOf 1 32) =
    some (.store .normal 32 4 33 .none) := rfl
example : checkedPayload (indexedStore .poison (.reg "x")) = false := by decide +kernel
example : checkedPayload (indexedStore (.reg "p") .poison) = false := by decide +kernel
example : checkedPayload (indexedStore (.reg "p") (.reg "fp")) = false := by decide +kernel
example : storeAfterReturn (indexedStore (.reg "p") .poison) (ptrOf 1 32) =
    some (.storePoison 32 4) := rfl

end CallGraphTests

-- Self-call recognition follows LLVM symbol identity, not the printed spelling.
example : ["walk", "\"walk\"", "\"w\\61lk\""].all (Solver.CallGraph.SymbolName.same "walk") = true := by
  decide +kernel
example : Solver.CallGraph.SymbolName.same "walk" "work" = false := by decide +kernel
-- An unquoted number is a slot, distinct from the quoted name with its digits.
example : Solver.CallGraph.SymbolName.same "0" "\"0\"" = false := by decide +kernel
example : Solver.CallGraph.SymbolName.same "\"0\"" "\"\\30\"" = true := by decide +kernel
