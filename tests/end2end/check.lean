import Solver.EndToEnd
import Solver.AxiomGate

open Solver.EndToEnd

private def leaf : Leaf := ⟨.hardware, "device-state", "v1"⟩
private def ledger : TcbLedger := #[some leaf]
private def cycle : Array Node := #[
  ⟨true, #[.function 1]⟩,
  ⟨true, #[.function 0, .assumption 0]⟩]
private def cert : Certificate := ⟨#[true, true], ledger⟩

theorem cycleAccepted : checkClosure cycle cert = true := by decide +kernel

theorem scanAccepted :
    checkClosure cycle.toList.toArray ⟨Array.replicate 2 true, ledger⟩ = true := by
  apply checkFullClosure_sound
  decide +kernel

example : checkFullClosure 1 cycle.toList ledger = false := by decide +kernel
example : checkFullClosure 2 cycle.toList #[] = false := by decide +kernel
example : checkFullClosure 1 [⟨false, #[]⟩] #[] = false := by decide +kernel
example : checkFullClosure 1 [⟨true, #[.function 1]⟩] #[] = false := by decide +kernel

-- Shape, local evidence, graph bounds and ledger slots are all checked.
example : checkClosure cycle { cert with included := #[true] } = false := by decide +kernel
example : checkClosure #[⟨false, #[]⟩] ⟨#[true], #[]⟩ = false := by decide +kernel
example : checkClosure #[⟨true, #[.function 1]⟩] ⟨#[true], #[]⟩ = false := by decide +kernel
example : checkClosure cycle { cert with included := #[true, false] } = false := by decide +kernel
example : checkClosure cycle { cert with ledger := #[] } = false := by decide +kernel
example : checkClosure cycle { cert with ledger := #[none] } = false := by decide +kernel
example : checkClosure #[⟨true, #[.assumption 4]⟩] ⟨#[true], ledger⟩ = false := by decide +kernel
example : checkClosure #[⟨false, #[]⟩] ⟨#[false], #[]⟩ = true := by decide +kernel

-- A removed leaf is allowed, but its identity and stable slot cannot change.
example : checkMonotonic ledger #[none] = true := by decide +kernel
example : checkMonotonic ledger #[] = true := by decide +kernel
example : checkMonotonic ledger #[some leaf] = true := by decide +kernel
example : checkMonotonic #[] ledger = false := by decide +kernel
example : checkMonotonic ledger #[some {leaf with revision := "v2"}] = false := by decide +kernel
example : checkMonotonic ledger #[some {leaf with kind := .external}] = false := by decide +kernel
example : checkMonotonic ledger #[none, some leaf] = false := by decide +kernel

theorem ledgerScanAccepted : checkMonotonic ledger.toList.toArray [none].toArray = true := by
  apply checkLedgerScan_sound
  decide +kernel

example : checkLedgerScan [] [some leaf] = false := by decide +kernel
example : checkLedgerScan [] [none, some leaf] = false := by decide +kernel
example : checkLedgerScan [] [none, none] = true := by decide +kernel
example : checkLedgerScan [some leaf] [some {leaf with revision := "v2"}] = false := by decide +kernel

-- The composition theorem requires actual local semantic facts.
theorem cycleLocalSafe (LocalSafe : Nat → Prop)
    (facts : ∀ i node, cycle[i]? = some node → node.localChecked = true → LocalSafe i)
    {i : Nat} (walk : Reach cycle 0 i) {node : Node} (hn : cycle[i]? = some node) :
    LocalSafe i :=
  reachable_safe cycleAccepted LocalSafe facts (by decide +kernel) walk hn

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``cycleAccepted, ``scanAccepted, ``ledgerScanAccepted, ``cycleLocalSafe,
      ``checkFullClosure_sound, ``checkLedgerScan_sound,
      ``checkClosure_sound, ``reachable_selected, ``reachable_safe,
      ``reachable_assumption, ``checkMonotonic_sound, ``monotonic_trans] do
    unless Klean.constantOk env n do throwError "AxiomGate rejected {n}"
