import Solver.CallGraph.ObjectFrame

/-! Negative soundness tests for the private-field layout checkers in
`Solver.Llvm.Symbolic.Reader.Fields`: `Layout.valid`, `checkEntry` and
`check` (the `checkWith` walk behind `checkWhole`/`closeWhole`). The
positive suites pin the accept path and a few walk failures, but no suite
pinned the layout validators themselves or several walk guards: a tampered
root set, a zero-width or overlapping cell, an out-of-range offset, a
branch to a missing block, a load of a not-yet-written cell, or a store
to an input-only cell could have been accepted while `entry`/`verified`
still discharged. Every rejection below is paired with the untampered
layout or function, so the checker is shown to reject the tampering
rather than to reject everything. -/

open Klean.Llvm Klean.Llvm.Symbolic Solver.CallGraph.ObjectFrame
open Klean.Llvm.Symbolic.Reader.Fields

private def fieldRoot : Reader.Fields.Key := ("p", false)
private def src : Reader.Fields.Cell := ⟨⟨fieldRoot, 2⟩, 16⟩
private def dst : Reader.Fields.Cell := ⟨⟨fieldRoot, 4⟩, 16⟩
private def fieldLayout : Reader.Fields.Layout :=
  ⟨[fieldRoot], [src], [dst], [src.toLocation, dst.toLocation]⟩

private def write (n : Int) : Stmt :=
  ⟨none, .store (.i 16) (.reg "out") (.int 16 n) 1⟩

/-- The untampered function: derive both declared offsets, read the input
field, then store a fresh value in the write-only field on both paths. -/
private def fieldUpdate (right : List Stmt) : Fn :=
  ⟨"update", [("p", .ptr)], .i 16, [
    ⟨"entry", [
      ⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "out", .gep (.i 8) (.reg "q") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "a", .load (.i 16) (.reg "q") 1⟩,
      ⟨some "c", .icmp .eq 16 (.reg "a") (.int 16 513)⟩],
      .cbr (.reg "c") "left" "right"⟩,
    ⟨"left", [write 7], .br "join"⟩,
    ⟨"right", right, .br "join"⟩,
    ⟨"join", [
      ⟨some "i", .phi (.i 16) [(.int 16 2, "left"), (.int 16 1, "right")]⟩,
      ⟨some "x", .load (.i 16) (.reg "out") 1⟩,
      ⟨some "sum", .binop .add { nuw := true } 16 (.reg "x") (.reg "i")⟩],
      .ret (some (.reg "sum"))⟩], false⟩

private def fieldGood := fieldUpdate [write 3]

/-- The untampered function, with the entry GEP delta tampered. -/
private def fieldUpdateGep (delta : Int) : Fn :=
  ⟨"update", [("p", .ptr)], .i 16, [
    ⟨"entry", [
      ⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 delta⟩]⟩,
      ⟨some "out", .gep (.i 8) (.reg "q") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "a", .load (.i 16) (.reg "q") 1⟩,
      ⟨some "c", .icmp .eq 16 (.reg "a") (.int 16 513)⟩],
      .cbr (.reg "c") "left" "right"⟩,
    ⟨"left", [write 7], .br "join"⟩,
    ⟨"right", [write 3], .br "join"⟩,
    ⟨"join", [
      ⟨some "i", .phi (.i 16) [(.int 16 2, "left"), (.int 16 1, "right")]⟩,
      ⟨some "x", .load (.i 16) (.reg "out") 1⟩,
      ⟨some "sum", .binop .add { nuw := true } 16 (.reg "x") (.reg "i")⟩],
      .ret (some (.reg "sum"))⟩], false⟩

/-- Load a field through the derived `q` pointer: accepted when `q` is
the declared input, rejected when it is the write-only field. -/
private def fieldLoadFrom (dstName : String) : Fn :=
  ⟨"load", [("p", .ptr)], .i 16, [
    ⟨"entry", [
      ⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "out", .gep (.i 8) (.reg "q") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "x", .load (.i 16) (.reg dstName) 1⟩],
      .ret (some (.reg "x"))⟩], false⟩

private def fieldBranchTo (target : String) : Fn :=
  ⟨"branch", [("c", .i 1)], .void, [
    ⟨"entry", [], .cbr (.reg "c") "left" target⟩,
    ⟨"left", [], .ret none⟩], false⟩

private def fieldBare : Fn := ⟨"bare", [], .void, [⟨"entry", [], .ret none⟩], false⟩
private def fieldRetMissing : Fn :=
  ⟨"ret", [("p", .ptr)], .i 16, [⟨"entry", [], .ret (some (.reg "missing"))⟩], false⟩
private def fieldRetLiteral : Fn :=
  ⟨"ret", [("p", .ptr)], .i 16, [⟨"entry", [], .ret (some (.int 16 5))⟩], false⟩
private def fieldCallFn : Fn :=
  ⟨"call", [("p", .ptr)], .void, [
    ⟨"entry", [⟨none, .call ⟨.fn "external", [], none, false⟩⟩], .ret none⟩], false⟩

/-- A lone GEP followed by a literal return: no later load or store can
mask removal of the GEP membership or sign guard. -/
private def fieldGepOnly (delta : Int) : Fn :=
  ⟨"gep", [("p", .ptr)], .i 16, [
    ⟨"entry", [⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 delta⟩]⟩],
      .ret (some (.int 16 5))⟩], false⟩

/-- A lone store followed by a literal return: no later load can mask
removal of the store write-membership guard. -/
private def fieldStoreTo (dstName : String) : Fn :=
  ⟨"store", [("p", .ptr)], .i 16, [
    ⟨"entry", [
      ⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨some "out", .gep (.i 8) (.reg "q") [⟨.i 64, .int 64 2⟩]⟩,
      ⟨none, .store (.i 16) (.reg dstName) (.int 16 5) 1⟩],
      .ret (some (.int 16 5))⟩], false⟩

/-! ## `Layout.valid`: every declared cell must name a root, and writes
must be separated from every declared cell. Adjacent (touching) cells
are disjoint and stay valid. -/

example : fieldLayout.valid = true := by decide +kernel
example : ({ fieldLayout with inputs := [(⟨⟨("q", false), 2⟩, 16⟩ : Reader.Fields.Cell)] } : Reader.Fields.Layout).valid = false := by
  decide +kernel
example : ({ fieldLayout with writes := [dst, (⟨⟨fieldRoot, 3⟩, 16⟩ : Reader.Fields.Cell)] } : Reader.Fields.Layout).valid = false := by
  decide +kernel
example : ({ fieldLayout with writes := [dst, (⟨⟨fieldRoot, 5⟩, 16⟩ : Reader.Fields.Cell)] } : Reader.Fields.Layout).valid = false := by
  decide +kernel
example : ({ fieldLayout with writes := [dst, (⟨⟨fieldRoot, 2⟩, 16⟩ : Reader.Fields.Cell)] } : Reader.Fields.Layout).valid = true := by
  decide +kernel
example : ({ fieldLayout with writes := [dst, (⟨⟨fieldRoot, 6⟩, 16⟩ : Reader.Fields.Cell)] } : Reader.Fields.Layout).valid = true := by
  decide +kernel

/-! ## `checkEntry`: the seeded invocation must bind every root, fit
every cell, keep inputs apart, and keep every offset below `2 ^ 64`. -/

example : Reader.Fields.checkEntry fieldLayout fieldGood = true := by decide +kernel
example : Reader.Fields.checkEntry ({ fieldLayout with roots := [] } : Reader.Fields.Layout) fieldGood = false := by decide +kernel
example : Reader.Fields.checkEntry ({ fieldLayout with inputs := [(⟨⟨fieldRoot, 2⟩, 0⟩ : Reader.Fields.Cell)] } : Reader.Fields.Layout) fieldGood = false := by
  decide +kernel
example : Reader.Fields.checkEntry ({ fieldLayout with writes := [], inputs := [src, (⟨⟨fieldRoot, 3⟩, 16⟩ : Reader.Fields.Cell)] } : Reader.Fields.Layout) fieldGood = false := by
  decide +kernel
example : Reader.Fields.checkEntry ({ fieldLayout with writes := [], inputs := [src, (⟨⟨fieldRoot, 4⟩, 16⟩ : Reader.Fields.Cell)] } : Reader.Fields.Layout) fieldGood = true := by
  decide +kernel
example : checkEntry
    ({ fieldLayout with offsets := [src.toLocation, dst.toLocation, ⟨fieldRoot, 2 ^ 64⟩] } : Reader.Fields.Layout) fieldGood =
    false := by decide +kernel
example : Reader.Fields.checkEntry fieldLayout fieldBare = false := by decide +kernel
example : Reader.Fields.checkEntry (⟨[], [], [], []⟩ : Reader.Fields.Layout) fieldBare = true := by decide +kernel

/-! ## `check`: the walk must reject undeclared GEP targets, stores to
input-only cells, loads of unwritten cells, dangling edges, undefined
returns and calls outside the scalar closure. -/

example : Reader.Fields.check [] fieldLayout (fieldGepOnly 3) = false := by decide +kernel
example : Reader.Fields.check [] ({ fieldLayout with offsets := [src.toLocation, dst.toLocation, ⟨fieldRoot, 3⟩] } : Reader.Fields.Layout) (fieldGepOnly 3) = true := by decide +kernel
example : Reader.Fields.check [] ({ fieldLayout with offsets := [⟨fieldRoot, 0⟩, src.toLocation, dst.toLocation] } : Reader.Fields.Layout) (fieldGepOnly 0) = true := by decide +kernel
example : Reader.Fields.check [] ({ fieldLayout with offsets := [⟨fieldRoot, 0⟩, src.toLocation, dst.toLocation] } : Reader.Fields.Layout) (fieldGepOnly (-1)) = false := by decide +kernel
example : Reader.Fields.check [] fieldLayout (fieldStoreTo "out") = true := by decide +kernel
example : Reader.Fields.check [] fieldLayout (fieldStoreTo "q") = false := by decide +kernel
example : Reader.Fields.check [] fieldLayout fieldGood = true := by decide +kernel
example : Reader.Fields.check [] fieldLayout (fieldUpdateGep 3) = false := by decide +kernel
example : Reader.Fields.check [] fieldLayout (fieldUpdateGep (-1)) = false := by decide +kernel
example : Reader.Fields.check [] fieldLayout (fieldLoadFrom "q") = true := by decide +kernel
example : Reader.Fields.check [] fieldLayout (fieldLoadFrom "out") = false := by decide +kernel
example : Reader.Fields.check [] (⟨[fieldRoot], [], [], []⟩ : Reader.Fields.Layout) fieldBare = true := by decide +kernel
example : Reader.Fields.check [] (⟨[], [], [], []⟩ : Reader.Fields.Layout) fieldBare = false := by decide +kernel
example : Reader.Fields.check [] fieldLayout (fieldBranchTo "left") = true := by decide +kernel
example : Reader.Fields.check [] fieldLayout (fieldBranchTo "nowhere") = false := by decide +kernel
example : Reader.Fields.check [] fieldLayout fieldRetLiteral = true := by decide +kernel
example : Reader.Fields.check [] fieldLayout fieldRetMissing = false := by decide +kernel
example : Reader.Fields.check [] fieldLayout fieldCallFn = false := by decide +kernel
