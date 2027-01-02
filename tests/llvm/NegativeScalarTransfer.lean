import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

/-! Negative soundness tests for the interval-level `scalarTransfer` in
`ReducedProduct`, the layer the concrete `ScalarOp.eval` suites do not
pin. A tampered operand must reject the whole transfer instead of
falling back to a widened interval: an unbound register, a count flag
that is not an `.int` literal (even a register bound to a valid flag),
a population call in the two-operand flag form, and `poison` / `undef`
/ `arg` operands in every transfer family. Each rejection is paired
with the untampered transfer at the same width, so a change that reads
an unbound register as the full word, guesses a flag, or drops a
surplus operand breaks this file. -/

-- An unbound register operand rejects every transfer family, paired
-- with the same call when the operand is bound to a one-point interval.
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.count .leading) [.reg "x", .int 1 0] =
    some (some ⟨7, 7⟩) := rfl
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.count .leading) [.reg "y", .int 1 0] = none := rfl
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.limit false true) [.reg "x", .reg "y"] = none := rfl
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.reverse .bits) [.reg "y"] = none := rfl
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.saturate false false) [.reg "x", .reg "y"] = none := rfl
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.funnelShift true) [.reg "x", .reg "y", .int 8 0] =
    none := rfl

-- The count flag must be an `.int` literal: a register bound to the
-- valid flag `0` still rejects, as do `null` and `undef` flags.
example : scalarTransfer [("x", some ⟨1, 1⟩), ("f", some ⟨0, 0⟩)] 8 (.count .leading)
    [.reg "x", .reg "f"] = none := rfl
example : scalarTransfer [("x", some ⟨1, 1⟩), ("f", some ⟨0, 0⟩)] 8 (.count .leading)
    [.reg "x", .int 1 0] = some (some ⟨7, 7⟩) := rfl
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.count .leading) [.reg "x", .null] = none := rfl
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.count .leading) [.reg "x", .undef] = none := rfl
-- A flag above `1` rejects the trailing count as well.
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.count .trailing) [.reg "x", .int 1 2] = none := rfl

-- Population takes exactly one operand: the two-operand flag form is
-- rejected, as are zero and three operands; one operand accepts.
example : scalarTransfer [("x", some ⟨255, 255⟩)] 8 (.count .population) [.reg "x", .int 1 0] =
    none := rfl
example : scalarTransfer [("x", some ⟨255, 255⟩)] 8 (.count .population) [.reg "x"] =
    some (some ⟨8, 8⟩) := rfl
example : scalarTransfer [("x", some ⟨255, 255⟩)] 8 (.count .population) [] = none := rfl
example : scalarTransfer [("x", some ⟨255, 255⟩)] 8 (.count .population)
    [.reg "x", .reg "x", .reg "x"] = none := rfl

-- Operands `read` cannot bound reject in every family, instead of
-- being read as the full word or as zero.
example : scalarTransfer [] 8 (.count .population) [.poison] = none := rfl
example : scalarTransfer [] 8 (.count .population) [.undef] = none := rfl
example : scalarTransfer [] 8 (.count .population) [.arg 0] = none := rfl
example : scalarTransfer [] 8 (.limit false true) [.int 8 1, .poison] = none := rfl
example : scalarTransfer [] 8 (.reverse .bits) [.undef] = none := rfl
example : scalarTransfer [] 8 (.funnelShift false) [.int 8 1, .int 8 2, .undef] = none := rfl
example : scalarTransfer [] 8 (.saturate true false) [.int 8 1, .arg 0] = none := rfl
