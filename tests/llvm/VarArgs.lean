import Solver.Llvm.Semantics

/-!
Writing a `va_list` object has no result in the word evaluator, so a later load
cannot read the earlier bytes. Ending the list leaves them unchanged.
-/
namespace Klean.Tests.LlvmVarArgs
open Klean.Llvm

/-- Store a word into a fresh object, call `intrinsic` on it, load it again. -/
def reload (intrinsic : String) (args : List Val) : Fn :=
  { name := "reload", params := [], ret := .i 64, blocks := [
      ⟨"entry", [⟨some "list", .alloca (.i 64) none⟩,
                 ⟨none, .store (.i 64) (.reg "list") (.int 64 7) 8⟩,
                 ⟨none, .call ⟨.fn intrinsic, args, none, false⟩⟩,
                 ⟨some "v", .load (.i 64) (.reg "list") 8⟩], .ret (some (.reg "v"))⟩] }

#guard runEntry (reload "llvm.va_start.p0" [.reg "list"]) 1 [] = none
#guard runEntry (reload "llvm.va_copy.p0" [.reg "list", .reg "list"]) 1 [] = none
-- A poisoned pointer argument does not turn the write into a no-op.
#guard runEntry (reload "llvm.va_start.p0" [.poison]) 1 [] = none
#guard runEntry (reload "llvm.va_end.p0" [.reg "list"]) 1 [] = some 7

end Klean.Tests.LlvmVarArgs
