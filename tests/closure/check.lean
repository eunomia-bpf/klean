import Solver.EndToEnd.Closure

/-! A two-contract ledger: ordered discharges close it, circular ones do not. -/
open Solver.Core Solver.EndToEnd

def slots : Array Assumption :=
  #[{ name := "device", kind := .deviceSpec, proposition := True },
    { name := "first", kind := .softwareContract, proposition := True },
    { name := "second", kind := .softwareContract, proposition := True }]

def ledger : TcbLedger := { slots := slots, active := #[7] }

def step (index : Nat) (needs : List Nat) (h : index < 3) : Discharge slots :=
  match index, h with
  | 0, _ => .ofProof 0 needs _ rfl fun _ => trivial
  | 1, _ => .ofProof 1 needs _ rfl fun _ => trivial
  | 2, _ => .ofProof 2 needs _ rfl fun _ => trivial

variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)

def view : View M where
  AbsState := Unit
  represents _ _ := True
  transfer _ _ _ := True
  sim _ _ _ _ _ _ := ⟨(), trivial, trivial⟩

def cert : Certificate M init ledger.slots where
  view := view M
  start := ()
  represents := trivial
  safe _ := True
  checked := true
  needs := [2]
  sound _ _ := ⟨fun _ => True, trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

def ordered : List (Discharge ledger.slots) :=
  [step 1 [0] (by decide), step 2 [1] (by decide)]

def circular : List (Discharge ledger.slots) :=
  [step 1 [2] (by decide), step 2 [1] (by decide)]

example : checkClosed ledger ordered [cert M init] = true := by rfl
example : openNeeds ledger ordered [cert M init] = some [] := by rfl
example : checkClosed ledger circular [cert M init] = false := by rfl
example : openNeeds ledger circular [cert M init] = none := by rfl
example : openNeeds ledger [] [cert M init] = some [2] := by rfl
example : checkClosed ledger ordered.reverse [cert M init] = false := by rfl

example : ledger.boundary.map (·.name) = ["device"] := by rfl

/-- Only the device specification remains as a premise. -/
example (device : AllAssumptionsHold ledger.boundary) :
    ∀ s, Reachable M init s → ∀ c ∈ [cert M init], c.safe s :=
  checkClosed_sound (ds := ordered) (by rfl) device
