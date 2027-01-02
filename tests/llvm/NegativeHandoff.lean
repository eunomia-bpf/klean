import Solver.Llvm.Equiv

/-! Negative soundness tests for `Handoff.check`, the table-closure checker
that `walk_drained` consumes: every reachable `(label, dirty)` point must
close for both functions of the pair, a `ret` must drain the queue, and a
branch must land on a listed point. A fence that does not drain, a fence
declared under a non-draining order, a readback with the wrong operands, a
dirty successor, a ghost table point, or a callbr terminator must be
rejected, while the untampered draining function is accepted. Each
rejection is a kernel computation paired with the untampered case, so a
checker that rejected everything (or accepted everything) fails. -/

open Klean.Llvm

private def storeStmt : Stmt :=
  { result := none, body := .store .ptr (.glob "x") (.int 64 1) 8 }

private def fenceStmt (name : String) : Stmt :=
  { result := none, body := .call { callee := .fn name, args := [], ret := none } }

private def callStmt (name : String) (args : List Val) : Stmt :=
  { result := none, body := .call { callee := .fn name, args := args, ret := none } }

private def retBlock (label : String) (body : List Stmt) : Block :=
  { label := label, body := body, term := .ret none }

private def fnOf (body : List Stmt) : Fn :=
  { name := "f", params := [], ret := .void, blocks := [retBlock "entry" body] }

-- A declared `dmaWmb` fence drains the queue on a sequential model.
private def drainPolicy : Handoff.Policy :=
  { profile := Solver.Machine.Memory.MemoryModel.sc, fences := [("drain", .dmaWmb)] }

-- The untampered clean function is accepted on the CPU channel.
example : Handoff.check drainPolicy .cpu (fnOf [fenceStmt "drain"], fnOf [fenceStmt "drain"])
    [("entry", true)] = true := by decide
-- A store without any drain is rejected.
example : Handoff.check drainPolicy .cpu (fnOf [storeStmt], fnOf [storeStmt])
    [("entry", true)] = false := by decide
-- An empty body starting dirty is rejected: entry starts dirty.
example : Handoff.check drainPolicy .cpu (fnOf [], fnOf [])
    [("entry", true)] = false := by decide
-- A write followed by the fence drains; the fence before the write does not.
example : Handoff.check drainPolicy .cpu (fnOf [storeStmt, fenceStmt "drain"],
    fnOf [storeStmt, fenceStmt "drain"]) [("entry", true)] = true := by decide
example : Handoff.check drainPolicy .cpu (fnOf [fenceStmt "drain", storeStmt],
    fnOf [fenceStmt "drain", storeStmt]) [("entry", true)] = false := by decide
-- A call that is not declared as a fence is an ordinary write.
example : Handoff.check drainPolicy .cpu (fnOf [fenceStmt "undeclared"],
    fnOf [fenceStmt "undeclared"]) [("entry", true)] = false := by decide
-- A fence declared with a non-draining order retains the dirty flag.
example : Handoff.check { drainPolicy with fences := [("drain", .relaxed)] } .cpu
    (fnOf [storeStmt, fenceStmt "drain"], fnOf [storeStmt, fenceStmt "drain"])
    [("entry", true)] = false := by decide
-- A fence call carrying an operand is not a barrier.
example : Handoff.check drainPolicy .cpu (fnOf [storeStmt, callStmt "drain" [(.int 64 1)]],
    fnOf [storeStmt, callStmt "drain" [(.int 64 1)]]) [("entry", true)] = false := by decide
-- On a device model a `seqCst` fence does not drain; only `dmaWmb` does.
example : Handoff.check { drainPolicy with profile := Solver.Machine.Memory.MemoryModel.device, fences := [("drain", .seqCst)] } .cpu
    (fnOf [storeStmt, fenceStmt "drain"], fnOf [storeStmt, fenceStmt "drain"])
    [("entry", true)] = false := by decide
example : Handoff.check { drainPolicy with profile := Solver.Machine.Memory.MemoryModel.device } .cpu
    (fnOf [storeStmt, fenceStmt "drain"], fnOf [storeStmt, fenceStmt "drain"])
    [("entry", true)] = true := by decide
-- The second function of the pair must drain too.
example : Handoff.check drainPolicy .cpu (fnOf [fenceStmt "drain"], fnOf [storeStmt])
    [("entry", true)] = false := by decide

-- A readback discharges the posted bus queue, but only on the posted
-- channel and only with exactly the declared operands.
private def readbackPolicy : Handoff.Policy :=
  { profile := Solver.Machine.Memory.MemoryModel.sc, fences := [],
    readback := some ("rb", [(.int 64 1)]) }

example : Handoff.check readbackPolicy .posted (fnOf [storeStmt, callStmt "rb" [(.int 64 1)]],
    fnOf [storeStmt, callStmt "rb" [(.int 64 1)]]) [("entry", true)] = true := by decide
-- The same readback does not discharge the CPU channel.
example : Handoff.check readbackPolicy .cpu (fnOf [storeStmt, callStmt "rb" [(.int 64 1)]],
    fnOf [storeStmt, callStmt "rb" [(.int 64 1)]]) [("entry", true)] = false := by decide
-- A fence never discharges the posted queue.
example : Handoff.check drainPolicy .posted (fnOf [storeStmt, fenceStmt "drain"],
    fnOf [storeStmt, fenceStmt "drain"]) [("entry", true)] = false := by decide
-- A readback with the wrong operand, or with no operand, is an ordinary write.
example : Handoff.check readbackPolicy .posted (fnOf [storeStmt, callStmt "rb" [(.int 64 2)]],
    fnOf [storeStmt, callStmt "rb" [(.int 64 2)]]) [("entry", true)] = false := by decide
example : Handoff.check readbackPolicy .posted (fnOf [storeStmt, callStmt "rb" []],
    fnOf [storeStmt, callStmt "rb" []]) [("entry", true)] = false := by decide

-- A branch must land on a listed `(label, dirty)` point, with the flag
-- the block actually exits with.
private def branchFn : Fn :=
  { name := "f", params := [], ret := .void, blocks := [
      { label := "entry", body := [fenceStmt "drain"], term := .br "next" },
      retBlock "next" [] ] }

example : Handoff.check drainPolicy .cpu (branchFn, branchFn)
    [("entry", true), ("next", false)] = true := by decide
-- Dropping the successor point leaves the branch unclosed.
example : Handoff.check drainPolicy .cpu (branchFn, branchFn)
    [("entry", true)] = false := by decide
-- Listing the successor as dirty makes its clean return fail.
example : Handoff.check drainPolicy .cpu (branchFn, branchFn)
    [("entry", true), ("next", true)] = false := by decide
-- A successor whose body writes starts dirty at the listed point and must
-- drain again before returning.
private def branchDirtyFn : Fn :=
  { name := "f", params := [], ret := .void, blocks := [
      { label := "entry", body := [fenceStmt "drain"], term := .br "next" },
      retBlock "next" [storeStmt] ] }
example : Handoff.check drainPolicy .cpu (branchDirtyFn, branchDirtyFn)
    [("entry", true), ("next", false)] = false := by decide
example : Handoff.check drainPolicy .cpu (branchDirtyFn, branchDirtyFn)
    [("entry", true), ("next", false), ("next", true)] = false := by decide
-- A conditional branch must list both targets.
private def cbrFn : Fn :=
  { name := "f", params := [("c", .i 1)], ret := .void, blocks := [
      { label := "entry", body := [fenceStmt "drain"], term := .cbr (.reg "c") "a" "b" },
      retBlock "a" [], retBlock "b" [] ] }
example : Handoff.check drainPolicy .cpu (cbrFn, cbrFn)
    [("entry", true), ("a", false), ("b", false)] = true := by decide
example : Handoff.check drainPolicy .cpu (cbrFn, cbrFn)
    [("entry", true), ("a", false)] = false := by decide

-- The entry point must be listed, and every listed point must be a block
-- of both functions.
example : Handoff.check drainPolicy .cpu (fnOf [fenceStmt "drain"], fnOf [fenceStmt "drain"])
    [] = false := by decide
example : Handoff.check drainPolicy .cpu (fnOf [fenceStmt "drain"], fnOf [fenceStmt "drain"])
    [("entry", true), ("ghost", false)] = false := by decide
-- A `callbr` terminator never closes, even after a drain.
private def callbrFn : Fn :=
  { name := "f", params := [], ret := .void, blocks := [
      { label := "entry", body := [fenceStmt "drain"],
        term := .callbr { callee := .fn "g", args := [], ret := none } "entry" [] } ] }
example : Handoff.check drainPolicy .cpu (callbrFn, callbrFn)
    [("entry", true)] = false := by decide
