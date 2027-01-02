import Solver.Flow.DefinedStores

/-! Negative soundness tests for `Solver.EndToEnd.DefinedStores.check`, the
checker that certifies every binding in a named key set is concrete at every
store. The other negative suites pin the read-order, read-only and step-bound
checkers; nothing pinned this one, although its soundness is consumed under a
`check fn ns = true` hypothesis. Every rejection is paired with the untampered
function at the same width and key set, so a change that flips a source test, a
flag test, or the call test breaks this file. -/

open Klean.Llvm Solver.EndToEnd.DefinedStores

private def ns (loads : Bool) : Sources := { keys := ["v", "w"], loads := loads }

private def single (st : Stmt) : Fn :=
  { name := "single", params := [("p", .ptr)], ret := .i 32,
    blocks := [⟨"entry", [st], .ret (some (.reg "w"))⟩] }

-- The honest function: keyed bindings from total, unflagged operations on
-- keyed or literal operands, a guarded load-free store, a scalar intrinsic
-- and a lifetime marker. All of it checks.
private def good : Fn :=
  { name := "good", params := [("p", .ptr)], ret := .i 32,
    blocks := [⟨"entry", [
      ⟨some "v", .binop .add {} 32 (.reg "v") (.int 32 1)⟩,
      ⟨some "w", .binop .add {} 32 (.reg "v") (.int 32 1)⟩,
      ⟨some "z", .select (.reg "v") (.i 32) (.reg "w") (.int 32 0)⟩,
      ⟨some "f", .icmp .eq 32 (.reg "v") (.int 32 0)⟩,
      ⟨some "u", .zext 8 32 (.reg "v") false⟩,
      ⟨some "s", .sext 8 32 (.reg "v")⟩,
      ⟨some "t", .trunc 64 32 (.reg "v") {}⟩,
      ⟨some "q", .phi (.i 32) [((.int 32 1), "entry"), ((.int 32 2), "entry")]⟩,
      ⟨some "c", .load (.i 32) (.reg "p") 4⟩,
      ⟨none, .store (.i 32) (.reg "p") (.reg "w") 4⟩,
      ⟨none, .call ⟨.fn "llvm.ctlz.i32", [.reg "v"], some (.i 32), false⟩⟩,
      ⟨none, .call ⟨.fn "llvm.lifetime.start.p0", [.reg "p"], some (.i 1), false⟩⟩],
      .ret (some (.reg "w"))⟩] }

example : check good (ns true) = true := by decide +kernel

-- A keyed binding from an operation on a poison, undef or unkeyed operand
-- is not a source: the operand may carry poison into the key set.
example : check (single ⟨some "w", .binop .add {} 32 (.reg "v") (.int 32 1)⟩)
    (ns true) = true := by decide +kernel
example : check (single ⟨some "w", .binop .add {} 32 (.poison) (.int 32 1)⟩)
    (ns true) = false := by decide +kernel
example : check (single ⟨some "w", .binop .add {} 32 (.undef) (.int 32 1)⟩)
    (ns true) = false := by decide +kernel
example : check (single ⟨some "w", .binop .add {} 32 (.reg "y") (.int 32 1)⟩)
    (ns true) = false := by decide +kernel

-- Overflow flags and non-total operations do not produce a defined binding,
-- even on keyed operands: the result may be poison at the boundary.
example : check (single ⟨some "w", .binop .add { nsw := true } 32 (.reg "v")
    (.int 32 1)⟩) (ns true) = false := by decide +kernel
example : check (single ⟨some "w", .binop .add { nuw := true } 32 (.reg "v")
    (.int 32 1)⟩) (ns true) = false := by decide +kernel
example : check (single ⟨some "w", .binop .or { disjoint := true } 32 (.reg "v")
    (.int 32 1)⟩) (ns true) = false := by decide +kernel
example : check (single ⟨some "w", .binop .udiv {} 32 (.reg "v") (.int 32 1)⟩)
    (ns true) = false := by decide +kernel
example : check (single ⟨some "w", .binop .shl {} 32 (.reg "v") (.int 32 1)⟩)
    (ns true) = false := by decide +kernel
example : check (single ⟨some "w", .trunc 64 32 (.reg "v") { nsw := true }⟩)
    (ns true) = false := by decide +kernel
example : check (single ⟨some "u", .zext 8 32 (.reg "v") true⟩)
    (ns true) = true := by decide +kernel

-- A checked overflow pair and an unmodelled operation never produce a
-- defined binding for a keyed result.
example : check (single ⟨some "v", .checked .add false 32 (.int 32 1)
    (.int 32 2)⟩) (ns true) = false := by decide +kernel
example : check (single ⟨some "v", .extram "foo" 32 (.int 32 1) (.int 32 2)⟩)
    (ns true) = false := by decide +kernel

-- A phi fed by a register the certificate does not track may carry poison
-- along the incoming edge; literal incoming values are concrete.
example : check (single ⟨some "v", .phi (.i 32) [((.int 32 1), "entry")]⟩)
    (ns true) = true := by decide +kernel
example : check (single ⟨some "v", .phi (.i 32) [((.reg "y", "entry"))]⟩)
    (ns true) = false := by decide +kernel

-- A load produces a defined binding only when the certificate admits loads.
example : check (single ⟨some "v", .load (.i 32) (.reg "p") 4⟩)
    (ns true) = true := by decide +kernel
example : check (single ⟨some "v", .load (.i 32) (.reg "p") 4⟩)
    (ns false) = false := by decide +kernel

-- A store of a poison, undef or unkeyed value writes a possibly poison
-- payload, whatever the preceding bindings were.
private def stored (v : Val) : Fn :=
  { name := "stored", params := [("p", .ptr)], ret := .i 32,
    blocks := [⟨"entry", [
      ⟨some "w", .binop .add {} 32 (.reg "v") (.int 32 1)⟩,
      ⟨none, .store (.i 32) (.reg "p") v 4⟩],
      .ret (some (.reg "w"))⟩] }

example : check (stored (.reg "w")) (ns true) = true := by decide +kernel
example : check (stored .poison) (ns true) = false := by decide +kernel
example : check (stored .undef) (ns true) = false := by decide +kernel
example : check (stored (.reg "y")) (ns true) = false := by decide +kernel

-- A call is admitted only as a scalar intrinsic or a lifetime marker; a
-- call to an ordinary function may write through its arguments.
private def called (callee : Callee) : Fn :=
  { name := "called", params := [("p", .ptr)], ret := .i 32,
    blocks := [⟨"entry", [⟨none, .call ⟨callee, [], none, false⟩⟩], .ret none⟩] }

example : check (called (.fn "llvm.ctlz.i32")) (ns true) = true := by decide +kernel
example : check (called (.fn "helper")) (ns true) = false := by decide +kernel
example : check (called (.fn "llvm.memset.p0.i64")) (ns true) = false := by
  decide +kernel

-- A `callbr` terminator is not a local terminator, and a function without an
-- entry block has nothing to check.
private def terminated (term : Term) : Fn :=
  { name := "terminated", params := [], ret := .i 32,
    blocks := [⟨"entry", [], term⟩] }

example : check (terminated (.ret none)) (ns true) = true := by decide +kernel
example : check (terminated (.callbr ⟨.fn "helper", [], none, false⟩ "entry" []))
    (ns true) = false := by decide +kernel
example : check { good with blocks := good.blocks.map fun b => ⟨"start", b.body, b.term⟩ }
    (ns true) = false := by decide +kernel

-- The guard rescue: a load whose value is immediately compared against the
-- branch condition may be poison, because then no successor executes. It
-- rescues only when the comparison uses the loaded register and the branch
-- tests the comparison's result.
private def guardedFn (icmpOperand : Val) (cond : Val) : Fn :=
  { name := "guarded", params := [("p", .ptr)], ret := .i 32,
    blocks := [⟨"entry", [
      ⟨some "v", .load (.i 32) (.reg "p") 4⟩,
      ⟨some "flag", .icmp .eq 32 icmpOperand (.int 32 0)⟩],
      .cbr cond "entry" "entry"⟩] }

example : check (guardedFn (.reg "v") (.reg "flag")) (ns false) = true := by
  decide +kernel
example : check (guardedFn (.reg "w") (.reg "flag")) (ns false) = false := by
  decide +kernel
example : check (guardedFn (.reg "v") (.reg "other")) (ns false) = false := by
  decide +kernel
