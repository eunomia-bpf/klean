/-
  Solver.Core.Contract — Concurrent rely-guarantee contracts, explicit typed assumption
  ledgers, implementation-refinement discharge (ADR-008), and semantic certificate
  composition (ADR-009).
-/
import Solver.Core.View

namespace Solver.Core

/-- Trust-boundary classification for every residual assumption appearing in theorem premises. -/
inductive AssumptionKind where
  | softwareContract
  | deviceSpec
  | archPrivilege
  | memoryModel
  | binaryBinding
  | compilerFlag
  deriving Repr, DecidableEq

/-- An explicit, named assumption whose proposition enters the Lean theorem premises. -/
structure Assumption where
  name        : String
  kind        : AssumptionKind
  proposition : Prop

/-- Conjunction of all assumptions in an explicit ledger list. -/
def AllAssumptionsHold : List Assumption → Prop
  | []      => True
  | a :: as => a.proposition ∧ AllAssumptionsHold as

theorem allAssumptionsHold_append {xs ys : List Assumption}
    (hx : AllAssumptionsHold xs) (hy : AllAssumptionsHold ys) :
    AllAssumptionsHold (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih => exact ⟨hx.1, ih hx.2⟩

/-- ADR-008: Eliminating an assumption from a theorem's premise ledger requires an actual
    proof of `a.proposition` (e.g., `ContractSatisfied`), never an unchecked boolean flag. -/
theorem dischargeAssumption {a : Assumption} {rest : List Assumption} {Goal : Prop}
    (hwith : AllAssumptionsHold (a :: rest) → Goal)
    (hproof : a.proposition) :
    AllAssumptionsHold rest → Goal :=
  fun hrest => hwith ⟨hproof, hrest⟩

/-- Concurrent rely-guarantee contract over `MachineState P`. -/
structure Contract (P : Platform) where
  pre       : MachineState P → Prop
  post      : MachineState P → Prop
  rely      : MachineState P → MachineState P → Prop
  guarantee : MachineState P → MachineState P → Prop
  traceSafe : Trace → Prop

/-- Implementation satisfaction obligation for a concrete `MachineSemantics P`:
    every step from an invariant/pre-closed execution respects `guarantee`,
    every reachable state satisfies `post`, and every finite trace satisfies `traceSafe`. -/
structure ContractSatisfied {P : Platform}
    (M : MachineSemantics P) (init : MachineState P) (c : Contract P) : Prop where
  initPre   : c.pre init
  stepGuar  : ∀ s l s', Reachable M init s → M.step s l s' → c.guarantee s s'
  reachPost : ∀ s, Reachable M init s → c.post s
  traceOk   : ∀ t s, Steps M init t s → c.traceSafe t

/-- Discharging a software contract assumption promotes an `Assumption` from the
    residual ledger once `ContractSatisfied M init c` is proved. -/
theorem contract_discharge_sound {P : Platform}
    {M : MachineSemantics P} {init : MachineState P}
    {name : String} {c : Contract P} {rest : List Assumption} {Goal : Prop}
    (hwith : AllAssumptionsHold
      ({ name := name, kind := .softwareContract, proposition := ContractSatisfied M init c } :: rest) → Goal)
    (hsat : ContractSatisfied M init c) :
    AllAssumptionsHold rest → Goal :=
  dischargeAssumption hwith hsat
/-- Weaken a satisfied contract without rebuilding its implementation proof.
The postcondition, guarantee and trace implications are needed only on
executions reachable from the same initial state. -/
theorem ContractSatisfied.weaken {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} {strong weak : Contract P}
    (pre : strong.pre init → weak.pre init)
    (post : ∀ s, Reachable M init s → strong.post s → weak.post s)
    (guarantee : ∀ s t, Reachable M init s → strong.guarantee s t → weak.guarantee s t)
    (traceSafe : ∀ tr s, Steps M init tr s → strong.traceSafe tr → weak.traceSafe tr)
    (h : ContractSatisfied M init strong) : ContractSatisfied M init weak where
  initPre := pre h.initPre
  stepGuar s l s' hs step := guarantee s s' hs (h.stepGuar s l s' hs step)
  reachPost s hs := post s hs (h.reachPost s hs)
  traceOk tr s steps := traceSafe tr s steps (h.traceOk tr s steps)

/-- ADR-009: Semantic composition of two conditionally certified views over the SAME
    machine semantics `M` into one combined machine-safety theorem carrying the union
    of their residual assumptions directly in the theorem premises. -/
theorem semantic_certificate_compose {P : Platform} {M : MachineSemantics P}
    {Cert₁ Cert₂ : Type}
    {V₁ V₂ : View M}
    (check₁ : Cert₁ → Bool) (check₂ : Cert₂ → Bool)
    {init : MachineState P}
    {a₁ : V₁.AbsState} {a₂ : V₂.AbsState}
    {Safe₁ Safe₂ : MachineState P → Prop}
    {assums₁ assums₂ : List Assumption}
    (hsound₁ : ∀ c, check₁ c = true → AllAssumptionsHold assums₁ →
      ∃ Inv : V₁.AbsState → Prop,
        Inv a₁ ∧ (∀ a l a', Inv a → V₁.transfer a l a' → Inv a') ∧
        (∀ a s, Inv a → V₁.represents a s → Safe₁ s))
    (hsound₂ : ∀ c, check₂ c = true → AllAssumptionsHold assums₂ →
      ∃ Inv : V₂.AbsState → Prop,
        Inv a₂ ∧ (∀ a l a', Inv a → V₂.transfer a l a' → Inv a') ∧
        (∀ a s, Inv a → V₂.represents a s → Safe₂ s))
    {c₁ : Cert₁} {c₂ : Cert₂}
    (hc₁ : check₁ c₁ = true) (hc₂ : check₂ c₂ = true)
    (hrep₁ : V₁.represents a₁ init) (hrep₂ : V₂.represents a₂ init)
    (ha₁ : AllAssumptionsHold assums₁) (ha₂ : AllAssumptionsHold assums₂) :
    ∀ s, Reachable M init s → Safe₁ s ∧ Safe₂ s := by
  rcases hsound₁ c₁ hc₁ ha₁ with ⟨Inv₁, hi₁, hp₁, hs₁⟩
  rcases hsound₂ c₂ hc₂ ha₂ with ⟨Inv₂, hi₂, hp₂, hs₂⟩
  exact View.product_sound hrep₁ hrep₂ hi₁ hi₂ hp₁ hp₂ hs₁ hs₂

end Solver.Core
