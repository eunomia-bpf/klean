import Solver.Llvm.Semantics
import Solver.Flow.SSA

/-! A `callbr` terminator leaves its destination to the assembly template, so
the word evaluator produces no result instead of taking the fallthrough. -/
namespace Klean.Tests.LlvmCallbr
open Klean.Llvm

def probe : Fn :=
  { name := "probe", params := [], ret := .i 32, blocks := [
      ⟨"entry", [], .callbr ⟨.asm "jmp ${0:l}" true, [], none, false⟩ "next" ["other"]⟩,
      ⟨"next", [], .ret (some (.int 32 0))⟩,
      ⟨"other", [], .ret (some (.int 32 1))⟩] }

example : runEntry probe 2 [] = none := by decide +kernel

/-- The SSA control projection lists the fallthrough and every indirect label. -/
example : Solver.EndToEnd.SSA.targets
    (.callbr ⟨.asm "jmp ${0:l}" true, [], none, false⟩ "next" ["other"]) = ["next", "other"] := rfl

example : "other" ∈ Solver.EndToEnd.SSA.targets
    (.callbr ⟨.asm "jmp ${0:l}" true, [], none, false⟩ "next" ["other"]) := by decide

/-- The same destination is reached by an ordinary branch. -/
def direct : Fn :=
  { probe with blocks := ⟨"entry", [], .br "next"⟩ :: probe.blocks.tail }

example : runEntry direct 2 [] = some 0 := by decide +kernel

end Klean.Tests.LlvmCallbr
