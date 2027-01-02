import Solver.Llvm.Semantics

/-! Negative soundness tests for descending loops, which the other negative
suites do not pin: every loop there counts up from zero under an unsigned
guard. A countdown starts from the argument, exits on a signed `sgt` guard
against zero, and steps down by one. Flipping the guard to `ult` returns
the start at once, widening it to `sge` wraps past zero into fuel
exhaustion, stepping by two overshoots into the signed-negative word,
and a width-8 start of 255 reads as -1 under the signed guard. Each
rejection is paired with the untampered countdown, which reaches zero. -/

open Klean.Llvm

-- The shared countdown: `i` starts at `n`, decrements by one, and exits
-- when `i` is no longer signed-greater than zero.
private def downWith (pred : IcmpPred) (step : Val) (start : Val) : Fn :=
  { name := "down", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(start, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp pred 32 (.reg "i") (.int 32 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .sub {} 32 (.reg "i") step⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }

private def down : Fn := downWith .sgt (.int 32 1) (.arg 0)

-- The untampered countdown reaches zero from any start, including zero.
example : runEntry down 20 [5] = some 0 := by decide
example : runEntry down 20 [3] = some 0 := by decide
example : runEntry down 20 [0] = some 0 := by decide

-- A flipped `ult` guard reads the start as already past the bound and
-- returns the start itself: the signedness and direction of the guard
-- are part of the bound, not a cosmetic choice.
example : runEntry (downWith .ult (.int 32 1) (.arg 0)) 20 [5] = some 5 := by decide
example : runEntry (downWith .ult (.int 32 1) (.arg 0)) 20 [0] = some 0 := by decide

-- Widening the guard to `sge` steps one past zero into the word
-- maximum, whose signed reading is -1: the run returns that wrapped
-- word instead of the bound, so the widened guard is visible in the
-- verdict. From zero the same single overshoot happens at once.
example : runEntry (downWith .sge (.int 32 1) (.arg 0)) 20 [3] = some 4294967295 := by decide
example : runEntry (downWith .sge (.int 32 1) (.arg 0)) 20 [0] = some 4294967295 := by decide

-- A step of two overshoots an odd start into the word maximum (signed
-- -1), which the signed guard reads as past the bound. An even start
-- still lands on zero, so the overshoot is attributable to the step.
example : runEntry (downWith .sgt (.int 32 2) (.arg 0)) 20 [5] = some 4294967295 := by decide
example : runEntry (downWith .sgt (.int 32 2) (.arg 0)) 20 [4] = some 0 := by decide

-- An unsigned guard on the same body reads the word maximum as huge,
-- so it never exits either: the signed guard is what lets the loop
-- stop after the overshoot.
example : runEntry (downWith .ugt (.int 32 2) (.arg 0)) 20 [5] = none := by decide

-- A countdown from a constant start ignores the argument entirely:
-- the phi's entry edge, not the parameter, fixes where counting begins.
example : runEntry (downWith .sgt (.int 32 1) (.int 32 3)) 20 [99] = some 0 := by decide

-- The width-8 countdown reads 255 as signed -1, so the guard fails on
-- the first visit and the word 255 is returned unchanged. An unsigned
-- guard would instead count down from 255.
private def narrowDown : Fn :=
  { name := "narrowDown", params := [("n", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 8) [(.arg 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .sgt 8 (.reg "i") (.int 8 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .sub {} 8 (.reg "i") (.int 8 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }

example : runEntry narrowDown 20 [3] = some 0 := by decide
example : runEntry narrowDown 20 [255] = some 255 := by decide
example : runEntry narrowDown 20 [0] = some 0 := by decide

-- With an unsigned guard the same width-8 body counts down from 255,
-- pinning that the 255 verdict above comes from the signed guard.
private def narrowDownU : Fn :=
  { narrowDown with blocks := narrowDown.blocks.map fun b =>
    if b.label = "head" then
      ⟨"head", [⟨some "i", .phi (.i 8) [(.arg 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ugt 8 (.reg "i") (.int 8 0)⟩], .cbr (.reg "c") "body" "done"⟩
    else b }
-- Counting down from 255 takes 512 block visits (256 head visits, 255
-- body visits, one return), so the fuel must cover the full descent.
example : runEntry narrowDownU 600 [255] = some 0 := by decide +kernel

-- A `nuw` step under the widened `sge` guard poisons at zero instead of
-- wrapping: the run rejects, and the poison is the step's, not the
-- guard's, since the plain step above wraps and exhausts fuel instead.
private def nuwDown : Fn :=
  let base := downWith .sge (.int 32 1) (.arg 0)
  { base with blocks := base.blocks.map fun b =>
    if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .sub { nuw := true } 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩
    else b }
example : runEntry nuwDown 20 [3] = none := by decide
example : runEntry nuwDown 20 [0] = none := by decide
-- The untampered `nuw` countdown under `sgt` never underflows and
-- reaches zero, so the rejection above is attributable to `sge`.
private def nuwSgt : Fn :=
  let base := downWith .sgt (.int 32 1) (.arg 0)
  { base with blocks := base.blocks.map fun b =>
    if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .sub { nuw := true } 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩
    else b }
example : runEntry nuwSgt 20 [3] = some 0 := by decide
