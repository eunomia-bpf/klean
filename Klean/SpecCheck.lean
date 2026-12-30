import Lean
import Klean.AxiomGate
import Klean.Proofs.Bounds
import Klean.Proofs.Posix
import EnvSpec

/-!
Specification vacuity checks on real bundle specs.

* `specNonVacuous` rejects a `Spec` whose postcondition is literally `True`
  or whose precondition is literally `False` (after stripping lambdas).
* `checkSpec` reads a `Spec` constant from the environment and projects its
  `Pre`/`Post` fields.

Negative selftests: a spec with `Post := fun _ => True`, and one with
`Pre := fun _ => False`.
-/
namespace Klean.SpecCheck

open Lean

/-- Project a `Spec` constant's `Pre` and `Post` expressions. -/
def specFields (env : Environment) (c : Name) : Option (Expr × Expr) :=
  match env.find? c with
  | some (.defnInfo v) =>
    match v.value with
    | .app (.app (.app (.const _ _) _) pre) post => some (pre, post)
    | .lam _ _ (.app (.app (.app (.const _ _) _) pre) post) _ => some (pre, post)
    | _ => none
  | _ => none

/-- `true` when the spec's pre/post are not the trivial vacuous shapes. -/
def specOk (env : Environment) (c : Name) : Bool :=
  match specFields env c with
  | some (pre, post) => specNonVacuous pre post
  | none => false

/-- A `Spec` constant whose fields cannot be read is reported as failing. -/
def specPresent (env : Environment) (c : Name) : Bool :=
  (specFields env c).isSome

-- Negative selftest specs (private to this module).
private def badPostSpec : SafeCompCert.CsemDirect.WP.Spec.{0} where
  X := PUnit
  Pre := fun _ _ _ => True
  Post := fun _ _ _ _ _ _ => True

private def badPreSpec : SafeCompCert.CsemDirect.WP.Spec.{0} where
  X := PUnit
  Pre := fun _ _ _ => False
  Post := fun _ _ _ _ _ _ => 1 = 1

end Klean.SpecCheck

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut ok := true
  -- Positive: real bundle specs are non-vacuous shapes.
  for c in [``Klean.Bounds.clampSpec, ``Klean.Bounds.slotSpec,
            ``Klean.Bounds.maskSpec, ``Klean.Posix.strlenCallSpec] do
    let pass := Klean.SpecCheck.specOk env c
    if !pass then
      IO.println s!"FAIL: {c} flagged vacuous"
      ok := false
    else
      IO.println s!"ok spec {c}"
  -- Negative: literal True post / False pre rejected.
  for (c, why) in [(``Klean.SpecCheck.badPostSpec, "True post"),
                    (``Klean.SpecCheck.badPreSpec, "False pre")] do
    if Klean.SpecCheck.specOk env c then
      IO.println s!"FAIL: {c} ({why}) accepted"
      ok := false
    else
      IO.println s!"ok rejected {c} ({why})"
  -- EnvSpec provenance: inferred assumptions are not verified; Posix library has
  -- both verified and assumed entries.
  let inferred := EnvSpec.Posix.inferredWrapper "wrap"
  if inferred.isVerified then
    IO.println "FAIL: inferred contract marked verified"
    ok := false
  if EnvSpec.Posix.lib.allVerified then
    IO.println "FAIL: Posix library allVerified with malloc assumed"
    ok := false
  if EnvSpec.Posix.boundsCheck.isVerified != true then
    IO.println "FAIL: boundsCheck should be verified"
    ok := false
  if !ok then panic! "SpecCheck failed"
  IO.println "SpecCheck passed"
