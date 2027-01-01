import Solver.Machine.Bus
import Solver.AxiomGate

/-! Draining a posted queue is split-stable and invariant under one
flush. An order-sensitive register shows that the two parts are not
interchangeable: appending applies the first part before the second. -/
namespace Tests.BusDrain
open Solver.Core Solver.Machine Solver.Machine.Bus

/-- A register whose writes multiply the bank by ten and add the value. -/
def decReg : Register where
  space := .pio
  address := 0x3f8
  width := 1
  reset := 0
  r2c := false
  w1c := false
  posted := true
  nondeterministic := false

def decSpec : DeviceSpec where
  name := "decimal"
  State := Nat
  init := 0
  addressMap := [decReg]
  read s _ _ := some s
  write s _ v := s * 10 + v.toNat
  transition s _ t := t = s
  dmaAllowed _ _ _ := false
  invariant _ := True

abbrev entry (v : UInt64) : Register × UInt64 := (decReg, v)

example : drain decSpec (0 : Nat) [entry 3, entry 4] = (34 : Nat) := rfl
example : drain decSpec (0 : Nat) [entry 4, entry 3] = (43 : Nat) := rfl
example : drain decSpec (0 : Nat) [entry 3, entry 4] ≠
    drain decSpec (0 : Nat) [entry 4, entry 3] := by
  simp [drain, decSpec, entry]

example : drain decSpec (0 : Nat) ([entry 3] ++ [entry 4]) =
    drain decSpec (drain decSpec (0 : Nat) [entry 3]) [entry 4] :=
  drain_append decSpec (0 : Nat) [entry 3] [entry 4]

example (q₁ q₂ : Queue) (s : decSpec.State) :
    drain decSpec s (q₁ ++ q₂) = drain decSpec (drain decSpec s q₁) q₂ :=
  drain_append decSpec s q₁ q₂

example : flush decSpec (0 : Nat) [entry 3, entry 4] = some ((3 : Nat), [entry 4]) := rfl
example : drain decSpec (0 : Nat) [entry 3, entry 4] = drain decSpec (3 : Nat) [entry 4] := rfl

example (s t : decSpec.State) (q q' : Queue)
    (h : flush decSpec s q = some (t, q')) : drain decSpec s q = drain decSpec t q' :=
  drain_of_flush decSpec s t q q' h

example (s : decSpec.State) (q : Queue) :
    drain decSpec s q = drain decSpec (drain decSpec s q) [] := by
  rw [← drain_append decSpec s q []]; simp [drain]

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let cs := [``drain_append, ``drain_of_flush]
  let bad := Klean.badAxiomsOf env cs
  if !bad.isEmpty then throwError "bad axioms: {bad}"

end Tests.BusDrain
