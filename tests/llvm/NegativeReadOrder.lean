import Solver.Flow.AccessOrder
import Solver.Flow.ReadOnly

/-/ Negative soundness tests for the `ReadOnly` and `AccessOrder` checkers
(`Solver.Flow.ReadOnly.check`/`checkReturning` and
`Solver.Flow.AccessOrder.check`), the two flow checkers that certify a
function writes nothing, respectively that every read precedes every
write. This suite contains 32 assertions; `tests/llvm/OrderReturning.lean`
already checks the external-call, memcpy and memset cases for the
returning checkers. A tampered body, entry, mark set or `returns` flag
could have been accepted while its proof obligations still discharged.
Each rejection below is paired with the untampered function, so the checker
is shown to reject the tampering rather than to reject everything. -/

open Klean.Llvm Solver.EndToEnd

private def entryFn (name : String) (body : List Stmt) (term : Term := .ret none) :
    Fn :=
  { name := name, params := [("p", .ptr)], ret := .void,
    blocks := [{ label := "entry", body := body, term := term }] }

private def pureLoad : Stmt :=
  { result := some "v", body := .load (.i 8) (.reg "p") 1 }

private def pureStore : Stmt :=
  { result := none, body := .store (.i 8) (.reg "p") (.int 0 8) 1 }

private def ctpopStmt : Stmt :=
  { result := some "c", body := .call { callee := .fn "llvm.ctpop.i64",
      args := [.int 42 64], ret := some (.i 64) } }

private def binopStmt : Stmt :=
  { result := some "b", body := .binop .add {} 8 (.int 0 8) (.int 1 8) }

private def extramStmt : Stmt :=
  { result := none, body := .extram "foo" 8 (.reg "p") (.int 1 8) }

private def callStmt (callee : Callee) : Stmt :=
  { result := none, body := .call { callee := callee, args := [], ret := none } }

private def callbrTerm : Term :=
  .callbr { callee := .fn "external", args := [], ret := none } "entry" []

/-- The untampered load-only function: both checkers accept it. -/
example : ReadOnly.check (entryFn "loadOnly" [pureLoad]) = true := by decide +kernel
example : ReadOnly.checkReturning (entryFn "loadOnly" [pureLoad]) = true := by
  decide +kernel
example : AccessOrder.check (entryFn "loadOnly" [pureLoad]) [] = true := by
  decide +kernel
example : AccessOrder.check (entryFn "loadOnly" [pureLoad]) [] true = true := by
  decide +kernel

/- ReadOnly: a store, an extra-memory instruction or a non-local call
in any body breaks the write exclusion. A scalar intrinsic is local and
accepted, an external call is accepted only by the returning checker. -/
example : ReadOnly.check (entryFn "store" [pureStore]) = false := by decide +kernel
example : ReadOnly.checkReturning (entryFn "store" [pureStore]) = false := by
  decide +kernel
example : ReadOnly.check (entryFn "extra" [extramStmt]) = false := by decide +kernel
example : ReadOnly.check (entryFn "local" [ctpopStmt]) = true := by
  decide +kernel
example : ReadOnly.check (entryFn "ext" [callStmt (.fn "external")]) = false := by
  decide +kernel
example : ReadOnly.checkReturning (entryFn "ext" [callStmt (.fn "external")]) = true := by
  decide +kernel
example : ReadOnly.checkReturning (entryFn "ext" [callStmt (.fn "llvm.memcpy.p0.p0.i64")]) =
    false := by decide +kernel
example : ReadOnly.checkReturning (entryFn "ext" [callStmt (.asm "mfence" true)]) = false := by
  decide +kernel
example : ReadOnly.checkReturning (entryFn "ext" [callStmt (.asm "  \n\t" true)]) = true := by
  decide +kernel

/- ReadOnly requires an `entry` block and a local terminator: renaming
the entry block, or ending the entry block in a `callbr`, rejects. -/
example : ReadOnly.check
    { name := "noEntry", params := [], ret := .void,
      blocks := [{ label := "start", body := [], term := .ret none }] } = false := by
  decide +kernel
example : ReadOnly.check (entryFn "callbr" [] callbrTerm) = false := by decide +kernel

/- AccessOrder: reads precede writes. A write-then-read in one block is
rejected, while read-then-write and a write-only body are accepted. -/
example : AccessOrder.check (entryFn "writeRead" [pureStore, pureLoad]) [] = false := by
  decide +kernel
example : AccessOrder.check (entryFn "writeRead" [pureStore, pureLoad]) [] true = false := by
  decide +kernel
example : AccessOrder.check (entryFn "readWrite" [pureLoad, pureStore]) [] = true := by
  decide +kernel
example : AccessOrder.check (entryFn "writeOnly" [pureStore]) [] = true := by decide +kernel

/- The phase carries across a join: a read in a block entered from a
store-bearing block is rejected unless the block is marked late. The
marked successor here is empty, so marking it accepts; adding a load to
that marked successor rejects, not accepts (see `markedReadFn` below).
A marked block ending in a read-bearing successor is also rejected:
the successor must be marked for the marked block's terminator, and
once marked its own load is a late read (see `markedSuccFn` below). -/
private def joinFn (markedLabel : String) : Fn :=
  { name := "join", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry", body := [pureStore], term := .br "join" },
      { label := markedLabel, body := [], term := .ret none } ] }

example : AccessOrder.check (joinFn "join") [] = false := by decide +kernel
example : AccessOrder.check (joinFn "join") ["join"] = true := by decide +kernel
example : AccessOrder.check (joinFn "join") ["other"] = false := by decide +kernel

/- A marked block starts already late, so a read placed in it is
rejected even when the mark names it. -/
private def markedReadFn : Fn :=
  { name := "markedRead", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry", body := [pureStore], term := .br "join" },
      { label := "join", body := [pureLoad], term := .ret none } ] }

example : AccessOrder.check markedReadFn ["join"] = false := by decide +kernel

/- A marked block with a read-bearing successor: `join` is entered
from two predecessors (one store-bearing), and its terminator's
successor `tail` must be marked too. Marking only `join` rejects on
the terminator; marking both rejects on `tail`'s load. -/
private def markedSuccFn : Fn :=
  { name := "markedSucc", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry", body := [pureStore], term := .br "join" },
      { label := "alt", body := [], term := .br "join" },
      { label := "join", body := [], term := .br "tail" },
      { label := "tail", body := [pureLoad], term := .ret none } ] }

example : AccessOrder.check markedSuccFn ["join"] = false := by decide +kernel
example : AccessOrder.check markedSuccFn ["join", "tail"] = false := by
  decide +kernel

/- A `callbr` or a branch to an undefined block rejects the whole
function, even when every body is read-only. -/
example : AccessOrder.check (entryFn "callbr" [] callbrTerm) [] = false := by decide +kernel
example : AccessOrder.check (entryFn "dangling" [] (.br "ghost")) [] = false := by
  decide +kernel

/- AccessOrder admits an external call only when `returns` is set: the
same indirect call rejects at `returns = false` and accepts at `true`,
while a memory intrinsic rejects at both settings. Returning-call
acceptance is scoped to the caller's own accesses; the returning machine
permits arbitrary callee memory effects, not a silent void-call no-op. -/
example : AccessOrder.check (entryFn "ind" [callStmt (.indirect (.reg "p"))]) [] = false := by
  decide +kernel
example : AccessOrder.check (entryFn "ind" [callStmt (.indirect (.reg "p"))]) [] true = true := by
  decide +kernel
example : AccessOrder.check (entryFn "mem" [callStmt (.fn "llvm.memset.p0.i64")]) [] true =
    false := by decide +kernel
example : AccessOrder.check (entryFn "scalar" [ctpopStmt]) [] = true := by
  decide +kernel
example : AccessOrder.check (entryFn "extra" [extramStmt]) [] = false := by decide +kernel

/- Non-memory statements do not change the phase: a pure binop between a
write and a read leaves the rejection in place. -/
example : AccessOrder.check (entryFn "pure" [pureStore, binopStmt, pureLoad]) [] = false := by
  decide +kernel
example : AccessOrder.check (entryFn "pure" [binopStmt, pureLoad]) [] = true := by decide +kernel
