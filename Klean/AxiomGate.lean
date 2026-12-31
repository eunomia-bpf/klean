import Lean
/-!
AxiomGate checks that declarations depend only on the standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`.
-/
namespace Klean

open Lean

/-- Axioms permitted in verified statements. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Use the same dependency information as Lean's `#print axioms`. Imported
declarations have precomputed dependencies, even when their bodies are hidden.
Local declarations are checked against the kernel environment. -/
def collectAxiomsOf (env : Environment) (c : Name) : Array Name :=
  letI : MonadEnv (StateM Environment) := { getEnv := get, modifyEnv := modify }
  (Lean.collectAxioms c : StateM Environment (Array Name)).run' env

/-- Check one constant, reporting a missing declaration under its own name. -/
def checkConstant (env : Environment) (c : Name) : Bool × Array Name × Array Name :=
  if !env.contains c then (false, #[], #[c])
  else
    let axs := collectAxiomsOf env c
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    (bad.isEmpty, axs, bad)

/-- `true` iff `c` exists and uses only allowed axioms. -/
def constantOk (env : Environment) (c : Name) : Bool :=
  (checkConstant env c).1

/-- Report forbidden dependencies and missing declarations in a batch. -/
def badAxiomsOf (env : Environment) (cs : List Name) : Array Name :=
  cs.foldl (fun acc c => acc ++ (checkConstant env c).2.2) #[]

/-- Coverage counts only source theorems. Dependencies include all declarations
in the proof modules, including helpers that no theorem uses. -/
structure ProofAudit where
  theoremCount : Nat := 0
  used : NameSet := {}
  axioms : NameSet := {}

/-- Bundle-wide totals in a stable order, independent of module traversal. -/
def ProofAudit.summary (audit : ProofAudit) : String :=
  let axs := allowedAxioms.filter audit.axioms.contains
  let names := if axs.isEmpty then "none" else String.intercalate ", " (axs.map toString)
  s!"Declared theorems: {audit.theoremCount}\n\nAxioms used by the proof bundle: {names}\n"

/-- Visit each imported proof module directly. Unrelated dependencies can
contain nonstandard declarations, so only follow them through actual uses. -/
def auditProofModules (mods : List Name) : CoreM ProofAudit := do
  let env ← getEnv
  let mut audit : ProofAudit := {}
  let mut bad := #[]
  for mod in mods do
    let some idx := env.getModuleIdx? mod
      | throwError "META-AUDIT FAIL: missing proof module {mod}"
    let some data := env.header.moduleData[idx.toNat]?
      | throwError "META-AUDIT FAIL: missing declaration data for {mod}"
    for ci in data.constants do
      let n := ci.name
      match ci with
      | .axiomInfo _ => bad := bad.push s!"axiom {n}"
      | .opaqueInfo _ => bad := bad.push s!"opaque {n}"
      | _ =>
        let (_, axs, rejected) := checkConstant env n
        for a in rejected do
          bad := bad.push s!"axiom-dep {a} in {n}"
        audit := { audit with axioms := axs.foldl (·.insert ·) audit.axioms }
      -- Unfolding a program generates equations mentioning every function.
      -- These have no source theorem declaration and cannot supply coverage.
      if let .thmInfo v := ci then
        if (← findDeclarationRanges? n).isSome then
          audit := { audit with
            theoremCount := audit.theoremCount + 1
            used := v.type.getUsedConstants.foldl (·.insert ·) audit.used }
  unless bad.isEmpty do
    throwError "META-AUDIT FAIL: {bad.toList.take 20}"
  return audit

/-! ## Forbidden proof constructs

`native_decide`/`bv_decide` are checked textually on module source as well: they
can produce proofs whose axioms are standard, so the axiom set alone does not
distinguish them.  `sorry`/`admit` are rejected both textually and via
`sorryAx`; `axiom`/`opaque` are rejected by `auditProofModules`. -/

/-- Strip `--` line comments from a piece of Lean source (approximate, adequate
for the tactic tokens we forbid). -/
def stripComments (s : String) : String :=
  String.intercalate "\n" (s.splitOn "\n" |>.map fun line =>
    match line.splitOn "--" with
    | x :: _ => x
    | [] => "")

/-- Tokens forbidden in proof modules (outside `AxiomSelftest.lean`). -/
def forbiddenTokens : List String :=
  ["sorry", "admit", "native_decide", "bv_decide"]

/-- `opaque` declarations in project sources (standard library uses opaque). -/
def scanOpaque (s : String) : Bool :=
  let code := stripComments s
  (code.splitOn "opaque ").length > 1

/-- Find forbidden tokens in a proof module's source, one entry per hit. -/
def scanForbidden (s : String) : List String :=
  let code := stripComments s
  forbiddenTokens.filter (fun tok => (code.splitOn tok).length > 1)

/-! ## Vacuity checks -/

/-- Strip leading lambdas from a predicate expression. -/
def stripLambdas (e : Expr) : Expr :=
  match e with
  | .lam _ _ b _ => stripLambdas b
  | _ => e

/-- With leading lambdas stripped, `True` is a trivial postcondition. -/
def isTriviallyTrue (e : Expr) : Bool :=
  match stripLambdas e with
  | .const ``True _ => true
  | _ => false

/-- With leading lambdas stripped, `False` is an unsatisfiable precondition. -/
def isTriviallyFalse (e : Expr) : Bool :=
  match stripLambdas e with
  | .const ``False _ => true
  | _ => false

/-- A specification's pre and post are checked for the two trivial vacuity shapes. -/
def specNonVacuous (pre post : Expr) : Bool :=
  !isTriviallyFalse pre && !isTriviallyTrue post

end Klean
