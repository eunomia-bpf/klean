import Solver.EndToEnd.DefinedStores

open Klean.Llvm Solver.EndToEnd.DefinedStores

/-- The stored values come from a stack allocation and from a literal shift. -/
def addressed (op : BinOp) (flags : Flags) (amount : Val) : Fn :=
  { name := "addressed", params := [("x", .i 32), ("n", .i 32), ("p", .ptr)], ret := .void,
    blocks := [
      { label := "entry",
        body := [{ result := some "slot", body := .alloca (.i 32) none },
                 { result := some "shifted", body := .binop op flags 32 (.reg "x") amount },
                 { result := none, body := .store .ptr (.reg "p") (.reg "slot") 8 },
                 { result := none, body := .store (.i 32) (.reg "p") (.reg "shifted") 4 }],
        term := .ret none }] }

def tracked : Sources := ⟨["x", "slot", "shifted"], false⟩

theorem shiftLeft_defined : Verified (addressed .shl {} (.int 32 31)) tracked :=
  verified (by decide +kernel)

theorem logicalShift_defined : Verified (addressed .lshr {} (.int 32 12)) tracked :=
  verified (by decide +kernel)

theorem arithmeticShift_defined : Verified (addressed .ashr {} (.int 32 1)) tracked :=
  verified (by decide +kernel)

/-- An amount equal to the width gives poison. -/
example : check (addressed .shl {} (.int 32 32)) tracked = false := by decide +kernel

/-- So can an unknown amount, even a defined one. -/
example : check (addressed .shl {} (.reg "n")) ⟨["x", "n", "slot", "shifted"], false⟩ = false := by
  decide +kernel

example : check (addressed .shl { nsw := true } (.int 32 1)) tracked = false := by decide +kernel

example : check (addressed .shl { nuw := true } (.int 32 1)) tracked = false := by decide +kernel

example : check (addressed .lshr { exact := true } (.int 32 1)) tracked = false := by
  decide +kernel

/-- Division stays outside this check. -/
example : check (addressed .udiv {} (.int 32 2)) tracked = false := by decide +kernel
