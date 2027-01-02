import Solver.Llvm.ReducedProduct

/-! Negative soundness tests for the whole-program plan gates in
`Solver.Llvm.ReducedProduct` (`checkPlan`, `checkTable`, and the
`Plan` fields they consult): a body that reads an unbound register,
divides by zero, returns a register it never binds, branches on a
selector with no incoming fact, or stores through an unknown pointer
must be rejected, while the untampered body is accepted. At the table
level, a postcondition the body cannot honour, a call with no summary
row, a caller ranked below its callee, or an unknown intrinsic must
be rejected, while the untampered table is accepted. Each rejection
is paired with the acceptance it was tampered from, so a gate that
rejected or accepted everything fails this file. Cut-mode arrivals
are pinned separately in `NegativeReducedProduct` (their `Array.any`
scan does not reduce in the kernel); these tests exercise the
uniform, empty-cut plan mode that `Row.plan` produces for a row with
no cuts. These are concrete fixed-input replays of the checkers, not
unbounded proofs: they pin the definitions that `checkPlan_sound`
lifts. -/

open Klean.Llvm Klean.Llvm.Reduced

/-- The uniform plan for a function: no cuts, the parameter invariant
at every block, no postcondition, selectors required. -/
private def uni (fn : Fn) : Plan :=
  { cuts := #[], uniform := some (fn.params.map fun p => (p.1, none)) }

/-- The uniform plan with a postcondition: the return check then
actually consults the returned value instead of passing vacuously. -/
private def uniPost (fn : Fn) (post : Bound) : Plan :=
  { cuts := #[], uniform := some (fn.params.map fun p => (p.1, none)), post }

-- `v = x && 7`, then return `v`. The mask keeps the result in
-- `[0,7]` for an unbounded `x`, so the uniform gate accepts it.
private def mask7 : Fn :=
  { name := "mask7", params := [("x", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [⟨some "v", .binop .and {} 8 (.reg "x") (.int 8 7)⟩],
        .ret (some (.reg "v"))⟩] }

example : checkPlan mask7 (uni mask7) = true := by decide +kernel

-- The same body reading an unbound register: `inferValue` binds
-- nothing, so the return has no value and the gate rejects it.
private def maskGhost : Fn :=
  { mask7 with blocks := [⟨"entry", [⟨some "v", .binop .and {} 8 (.reg "ghost")
      (.int 8 7)⟩], .ret (some (.reg "v"))⟩] }

example : checkPlan maskGhost (uniPost maskGhost (some ⟨0, 7⟩)) = false := by decide +kernel

-- A division by a zero divisor binds nothing, so the return is
-- rejected even though the function is otherwise identical.
private def divZero : Fn :=
  { mask7 with blocks := [⟨"entry", [⟨some "v", .binop .udiv {} 8 (.reg "x")
      (.int 8 0)⟩], .ret (some (.reg "v"))⟩] }

example : checkPlan divZero (uniPost divZero (some ⟨0, 7⟩)) = false := by decide +kernel

-- Returning a register the body never binds is rejected: the
-- parameter invariant gives no fact for it.
private def retGhost : Fn :=
  { name := "retGhost", params := [("x", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [], .ret (some (.reg "ghost"))⟩] }

example : checkPlan retGhost (uniPost retGhost (some ⟨0, 255⟩)) = false := by decide +kernel

-- Returning the parameter itself passes: the parameter invariant
-- covers it.
private def retParam : Fn :=
  { name := "retParam", params := [("x", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [], .ret (some (.reg "x"))⟩] }

example : checkPlan retParam (uni retParam) = true := by decide +kernel

-- A `callbr` terminator is not a local exit, so the gate rejects it
-- even with no body to check.
private def callbrFn : Fn :=
  { name := "callbrFn", params := [], ret := .i 8, blocks := [
      ⟨"entry", [], .callbr ⟨.fn "f", [], none, false⟩ "entry" []⟩] }

example : checkPlan callbrFn (uni callbrFn) = false := by decide +kernel

-- A conditional branch on a register with no incoming fact cannot
-- establish either successor, so the gate rejects it.
private def branchGhost : Fn :=
  { name := "branchGhost", params := [], ret := .i 8, blocks := [
      ⟨"entry", [], .cbr (.reg "ghost") "yes" "no"⟩,
      ⟨"yes", [], .ret none⟩, ⟨"no", [], .ret none⟩] }

example : checkPlan branchGhost (uni branchGhost) = false := by decide +kernel

-- The same branch on a parameter passes: the parameter invariant
-- gives the selector a value.
private def branchParam : Fn :=
  { name := "branchParam", params := [("c", .i 1)], ret := .i 8, blocks := [
      ⟨"entry", [], .cbr (.reg "c") "yes" "no"⟩,
      ⟨"yes", [], .ret none⟩, ⟨"no", [], .ret none⟩] }

example : checkPlan branchParam (uni branchParam) = true := by decide +kernel

-- A switch on a register with no incoming fact is rejected for the
-- same reason: the selector must be readable.
private def switchGhost : Fn :=
  { name := "switchGhost", params := [], ret := .i 8, blocks := [
      ⟨"entry", [], .switch (.reg "ghost") "d" [⟨1, "a"⟩]⟩,
      ⟨"a", [], .ret none⟩, ⟨"d", [], .ret none⟩] }

example : checkPlan switchGhost (uni switchGhost) = false := by decide +kernel

-- The same switch on a parameter passes.
private def switchParam : Fn :=
  { name := "switchParam", params := [("n", .i 64)], ret := .i 8, blocks := [
      ⟨"entry", [], .switch (.reg "n") "d" [⟨1, "a"⟩]⟩,
      ⟨"a", [], .ret none⟩, ⟨"d", [], .ret none⟩] }

example : checkPlan switchParam (uni switchParam) = true := by decide +kernel

-- A store of a register the uniform invariant does not know is
-- rejected once the plan licenses stores: `payload` requires the
-- stored value to be readable.
private def storeGhost : Fn :=
  { name := "storeGhost", params := [("x", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [⟨none, .store (.i 8) (.reg "x") (.reg "ghost") 1⟩],
        .ret (some (.reg "x"))⟩] }

example : checkPlan storeGhost ({ uni storeGhost with stores := true }) = false :=
  by decide +kernel

-- A store through the parameter register is accepted by the same
-- uniform invariant.
private def storeParam : Fn :=
  { name := "storeParam", params := [("x", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [⟨none, .store (.i 8) (.reg "x") (.int 8 1) 1⟩],
        .ret (some (.reg "x"))⟩] }

example : checkPlan storeParam ({ uni storeParam with stores := true }) = true :=
  by decide +kernel

-- A postcondition the mask body honours: `v` is always in `[0,7]`.
private def mask7Post : Row :=
  { fn := mask7, cuts := [], rank := 0, post := some (some ⟨0, 7⟩), selectors := true }

example : checkTable [mask7Post] = true := by decide +kernel

-- The same body claiming `v` is exactly `7`: the mask accepts any
-- input, so the singleton postcondition is rejected.
private def mask7PostSingleton : Row :=
  { fn := mask7, cuts := [], rank := 0, post := some (some ⟨7, 7⟩), selectors := true }

example : checkTable [mask7PostSingleton] = false := by decide +kernel

-- A callee row returning the constant `7`, called by a caller that
-- returns the call's value: the call's summary is the singleton, so
-- the caller passes against that row.
private def leafFn : Fn :=
  { name := "leaf", params := [], ret := .i 8, blocks := [
      ⟨"entry", [], .ret (some (.int 8 7))⟩] }

private def leafRow : Row :=
  { fn := leafFn, cuts := [], rank := 1, post := some (some ⟨7, 7⟩), selectors := true }

private def callLeaf : Fn :=
  { name := "callLeaf", params := [], ret := .i 8, blocks := [
      ⟨"entry", [⟨some "v", .call ⟨.fn "leaf", [], some (.i 8), false⟩⟩],
        .ret (some (.reg "v"))⟩] }

private def callLeafRow : Row :=
  { fn := callLeaf, cuts := [], rank := 2, post := some (some ⟨7, 7⟩), selectors := true }

example : checkTable [leafRow, callLeafRow] = true := by decide +kernel

-- Calling a function with no row in the table gives the call no
-- summary, so the caller's return is rejected.
example : checkTable [callLeafRow] = false := by decide +kernel

-- Widening the callee's postcondition to include values the caller
-- cannot rule out breaks the caller's singleton claim.
private def leafRowWide : Row :=
  { fn := leafFn, cuts := [], rank := 1, post := some (some ⟨0, 255⟩), selectors := true }

example : checkTable [leafRowWide, callLeafRow] = false := by decide +kernel

-- A caller ranked below its callee gets no summary at all: a
-- callee's postcondition is only visible to callers of higher rank,
-- so the caller's return is rejected.
private def callLeafLow : Row :=
  { fn := callLeaf, cuts := [], rank := 0, post := some (some ⟨7, 7⟩), selectors := true }

example : checkTable [leafRow, callLeafLow] = false := by decide +kernel

-- A scalar intrinsic call with a known result is accepted through
-- the same summary path: `ctpop` of a byte yields `[0,8]`.
private def popFn : Fn :=
  { name := "pop", params := [("x", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [⟨some "v", .call ⟨.fn "llvm.ctpop.i8", [.reg "x"], some (.i 8),
          false⟩⟩], .ret (some (.reg "v"))⟩] }

private def popRow : Row :=
  { fn := popFn, cuts := [], rank := 0, post := some (some ⟨0, 8⟩), selectors := true }

example : checkTable [popRow] = true := by decide +kernel

-- Claiming `ctpop` returns exactly `8` for an unbounded byte is
-- rejected: the intrinsic transfer gives `[0,8]`, not a singleton.
private def popRowSingleton : Row :=
  { fn := popFn, cuts := [], rank := 0, post := some (some ⟨8, 8⟩), selectors := true }

example : checkTable [popRowSingleton] = false := by decide +kernel

-- An unknown intrinsic has no scalar transfer, so the call binds
-- nothing and the return is rejected.
private def unknownFn : Fn :=
  { name := "unknown", params := [("x", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [⟨some "v", .call ⟨.fn "llvm.notanintrinsic.i8", [.reg "x"],
          some (.i 8), false⟩⟩], .ret (some (.reg "v"))⟩] }

private def unknownRow : Row :=
  { fn := unknownFn, cuts := [], rank := 0, post := some (some ⟨0, 8⟩), selectors := true }

example : checkTable [unknownRow] = false := by decide +kernel
