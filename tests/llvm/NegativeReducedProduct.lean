import Solver.Llvm.ReducedProduct

/-! Negative soundness tests for the abstract transfer and plan gates in
`Solver.Llvm.ReducedProduct` (`binary`, `inferValue`, `advance`,
`covers`/`subset`, `Cut.accepts`, `exhaustive`/`switchTargets`): a
tampered flag, divisor, shift count, disjointness claim, cut interval,
or switch case set must be rejected, while the untampered operation or
plan fragment is accepted. Each rejection is paired with the acceptance
it was derived from, so a gate that rejected or accepted everything
fails this file. These are concrete fixed-input replays of the checkers,
not unbounded proofs: they pin the definitions that `binary_sound`,
`covers_sound`, and `switchTargets_sound` lift. -/

open Klean.Llvm Klean.Llvm.Reduced

-- `binary`: a divisor interval that can be zero rejects, in either
-- direction of the division, even when the dividend is a singleton.
example : binary .udiv {} 8 ⟨5, 5⟩ ⟨0, 5⟩ = none := by decide +kernel
example : binary .udiv {} 8 ⟨5, 5⟩ ⟨2, 2⟩ = some (some ⟨2, 2⟩) := by decide +kernel
example : binary .urem {} 8 ⟨5, 5⟩ ⟨0, 0⟩ = none := by decide +kernel
example : binary .urem {} 8 ⟨5, 5⟩ ⟨2, 2⟩ = some (some ⟨1, 1⟩) := by decide +kernel
-- Signed division by minus one of the signed minimum overflows.
example : binary .sdiv {} 8 ⟨128, 128⟩ ⟨255, 255⟩ = none := by decide +kernel
example : binary .sdiv {} 8 ⟨127, 127⟩ ⟨255, 255⟩ = some (some ⟨129, 129⟩) := by decide +kernel
-- The `srem` range gate shares the signed-division overflow exclusion,
-- so the minimum divided by minus one is rejected here as well.
example : binary .srem {} 8 ⟨128, 128⟩ ⟨255, 255⟩ = none := by decide +kernel
example : binary .srem {} 8 ⟨127, 127⟩ ⟨255, 255⟩ = some (some ⟨0, 0⟩) := by decide +kernel
-- A zero divisor interval rejects signed remainder too.
example : binary .srem {} 8 ⟨5, 5⟩ ⟨0, 3⟩ = none := by decide +kernel

-- `binary`: a flag that the interval cannot honour rejects, while the
-- unflagged form of the same operation is accepted.
example : binary .add { nsw := true } 8 ⟨127, 127⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .add {} 8 ⟨127, 127⟩ ⟨1, 1⟩ = some (some ⟨128, 128⟩) := by decide +kernel
example : binary .add { nuw := true } 8 ⟨255, 255⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .add {} 8 ⟨255, 255⟩ ⟨1, 1⟩ = some (some ⟨0, 0⟩) := by decide +kernel
example : binary .sub { nuw := true } 8 ⟨0, 0⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .sub {} 8 ⟨0, 0⟩ ⟨1, 1⟩ = some (some ⟨255, 255⟩) := by decide +kernel
-- The `disjoint` flag on `or` is a bound, not a hint.
example : binary .or { disjoint := true } 8 ⟨1, 1⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .or {} 8 ⟨1, 1⟩ ⟨1, 1⟩ = some (some ⟨1, 1⟩) := by decide +kernel
example : binary .or { disjoint := true } 8 ⟨1, 1⟩ ⟨2, 2⟩ = some (some ⟨3, 3⟩) := by decide +kernel

-- `binary`: a shift count at or past the width rejects, and an `exact`
-- shift of an odd value loses the low bit the flag promised to keep.
example : binary .shl {} 8 ⟨1, 1⟩ ⟨8, 8⟩ = none := by decide +kernel
example : binary .shl {} 8 ⟨1, 1⟩ ⟨7, 7⟩ = some (some ⟨128, 128⟩) := by decide +kernel
example : binary .shl { nsw := true } 8 ⟨2, 2⟩ ⟨7, 7⟩ = none := by decide +kernel
example : binary .lshr { exact := true } 8 ⟨129, 129⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .lshr {} 8 ⟨129, 129⟩ ⟨1, 1⟩ = some (some ⟨64, 64⟩) := by decide +kernel
example : binary .lshr { exact := true } 8 ⟨128, 128⟩ ⟨1, 1⟩ = some (some ⟨64, 64⟩) := by decide +kernel
example : binary .ashr { exact := true } 8 ⟨129, 129⟩ ⟨1, 1⟩ = none := by decide +kernel

-- `inferValue`/`advance`: the same rejections fire through the state
-- machine, and a rejected result binds no register at all.
example : inferValue ⟨[], none⟩ (.binop .udiv {} 8 (.int 8 5) (.int 8 0)) = none :=
  by decide +kernel
example : inferValue ⟨[], none⟩ (.binop .udiv {} 8 (.int 8 5) (.int 8 2)) =
    some (some ⟨2, 2⟩) := by decide +kernel
example : inferValue ⟨[], none⟩ (.binop .add { nsw := true } 8 (.int 8 127) (.int 8 1)) = none :=
  by decide +kernel
example : (advance ⟨[], none⟩ ⟨some "r", .binop .udiv {} 8 (.int 8 5) (.int 8 0)⟩).regs = ([] : Env) :=
  by decide +kernel
example : (advance ⟨[], none⟩ ⟨some "r", .binop .udiv {} 8 (.int 8 5) (.int 8 2)⟩).regs =
    ([("r", some ⟨2, 2⟩)] : Env) := by decide +kernel

-- `covers`/`subset`: an interval that escapes the destination rejects,
-- an unknown source proves nothing, and a missing register rejects.
example : covers (some (some ⟨1, 5⟩)) (some ⟨1, 4⟩) = false := by decide +kernel
example : covers (some (some ⟨1, 5⟩)) (some ⟨0, 5⟩) = true := by decide +kernel
example : covers none (some ⟨0, 5⟩) = false := by decide +kernel
example : covers (some (some ⟨1, 5⟩)) none = true := by decide +kernel
example : subset ([("x", some ⟨1, 5⟩)] : Env) ([("x", some ⟨1, 4⟩)] : Env) = false :=
  by decide +kernel
example : subset ([("x", some ⟨1, 5⟩)] : Env) ([("x", some ⟨0, 5⟩)] : Env) = true :=
  by decide +kernel
example : subset ([] : Env) ([("x", some ⟨0, 5⟩)] : Env) = false := by decide +kernel

-- `Cut.accepts`: a cut names one predecessor and one destination, and
-- its register bounds must cover the arriving state.
example : (⟨"entry", "loop", [("q", some ⟨1, 25⟩)]⟩ : Cut).accepts "entry" "loop"
    ([("q", some ⟨1, 25⟩)] : Env) = true := by decide +kernel
example : (⟨"entry", "loop", [("q", some ⟨1, 25⟩)]⟩ : Cut).accepts "entry" "loop"
    ([("q", some ⟨0, 25⟩)] : Env) = false := by decide +kernel
example : (⟨"entry", "loop", [("q", some ⟨1, 25⟩)]⟩ : Cut).accepts "loop" "loop"
    ([("q", some ⟨1, 25⟩)] : Env) = false := by decide +kernel
example : (⟨"entry", "loop", [("q", some ⟨1, 25⟩)]⟩ : Cut).accepts "entry" "exit"
    ([("q", some ⟨1, 25⟩)] : Env) = false := by decide +kernel

-- `exhaustive`/`switchTargets`: only a case set covering the whole
-- bounded span suppresses the default; a missing case, an out-of-span
-- case, or an unbounded selector keeps it reachable.
example : exhaustive ⟨0, 1⟩ [⟨0, "a"⟩, ⟨1, "b"⟩] = true := by decide +kernel
example : exhaustive ⟨0, 1⟩ [⟨0, "a"⟩] = false := by decide +kernel
example : exhaustive ⟨0, 1⟩ [⟨0, "a"⟩, ⟨2, "b"⟩] = false := by decide +kernel
example : switchTargets (some (some ⟨0, 1⟩)) "d" [⟨0, "a"⟩, ⟨1, "b"⟩] = ["a", "b"] :=
  by decide +kernel
example : switchTargets (some (some ⟨0, 1⟩)) "d" [⟨0, "a"⟩] = ["d", "a"] := by decide +kernel
example : switchTargets none "d" [⟨0, "a"⟩, ⟨1, "b"⟩] = ["d", "a", "b"] := by decide +kernel
example : switchTargets (some (some ⟨0, 1⟩)) "d" [⟨0, "a"⟩, ⟨1, "b"⟩, ⟨5, "far"⟩] = ["a", "b"] :=
  by decide +kernel
