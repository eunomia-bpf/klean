import Solver.Llvm.ReducedProduct

open Klean.Llvm Solver.EndToEnd

-- The same nonzero range justifies the divisor and excludes the late load.
private def guarded (n : Int) : Fn :=
  { name := "guarded", params := [("p", .ptr)], ret := .void, blocks :=
    [⟨"entry", [⟨some "d", .freeze (.i 64) (.int 64 n)⟩], .br "write"⟩,
     ⟨"write", [⟨some "q", .binop .udiv {} 64 (.int 64 7) (.reg "d")⟩,
                ⟨none, .store (.i 64) (.reg "p") (.reg "q") 1⟩,
                ⟨some "ptr", .zext 64 64 (.reg "d")⟩,
                ⟨some "ok", .icmp .ne .ptr (.reg "ptr") .null⟩],
       .cbr (.reg "ok") "done" "read"⟩,
     ⟨"read", [⟨some "x", .load (.i 64) (.reg "p") 1⟩], .br "done"⟩,
     ⟨"done", [], .ret none⟩] }

private def cuts (lo : Nat) : Reduced.Cert :=
  [⟨"", "entry", []⟩, ⟨"entry", "write", [("d", some ⟨lo, 7⟩)]⟩,
   ⟨"write", "done", []⟩]

example : AccessOrder.check (guarded 1) ["done"] = false := by decide +kernel
example : DefinedStores.check (guarded 1) ⟨["q", "d"], false⟩ = false := by decide +kernel

example : DefinedStores.Verified (guarded 1) ⟨[], false⟩ ∧ AccessOrder.Verified (guarded 1) := by
  have h := Reduced.localContracts (fn := guarded 1) (cuts := cuts 1)
    (pol := { definedStores := true, ordered := some ["done"] }) (by decide +kernel)
  exact ⟨h.1 rfl, h.2 rfl⟩

-- Widening through zero loses both proofs. Adding the missing edge restores
-- CFG coverage but cannot justify the read after the store.
private def both : Reduced.Cert :=
  cuts 0 ++ [⟨"write", "read", []⟩, ⟨"read", "done", []⟩]

example : Reduced.checkLocal (guarded 1) (cuts 0) { ordered := some ["done"] } = false := by
  decide +kernel
example : Reduced.checkLocal (guarded 0) both { ordered := some ["done", "read"] } = false := by
  decide +kernel

private def defined (fn : Fn) (cs : Reduced.Cert) :=
  Reduced.checkLocal fn cs { definedStores := true }

example : defined (guarded 1) both = false := by decide +kernel
example : defined (guarded 0) (cuts 1) = false := by decide +kernel

private def payload (v : Val) : Fn :=
  { name := "payload", params := [("p", .ptr)], ret := .void, blocks :=
    [⟨"entry", [⟨some "x", .load (.i 8) (.reg "p") 1⟩,
                ⟨none, .store (.i 8) (.reg "p") v 1⟩], .ret none⟩] }

example : defined (payload .poison) [⟨"", "entry", []⟩] = false := by
  decide +kernel

example : defined (payload (.reg "x")) [⟨"", "entry", []⟩] = false := by
  decide +kernel

-- The memory contracts do not assume the caller supplied every parameter.
private def paramCut : Reduced.Cert := [⟨"", "entry", [("p", none)]⟩]

example : Reduced.checkPlan (payload (.reg "p"))
    (Reduced.localPlan paramCut { definedStores := true }) = true := by decide +kernel

example : defined (payload (.reg "p")) paramCut = false := by decide +kernel
