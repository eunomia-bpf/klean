import Lean
/-!
AxiomGate: checks that a theorem depends only on the standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`.
-/
namespace Klean

open Lean

/-- Axioms permitted in verified statements. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Traverse constants and collect every axiom used, with a visited set to terminate. -/
partial def collectAxiomsLoop (env : Environment) (c : Name)
    (seen : NameSet) (axs : NameSet) : NameSet × NameSet :=
  if seen.contains c then (seen, axs)
  else
    let seen := seen.insert c
    match env.find? c with
    | none => (seen, axs)
    | some ci =>
      let step (st : NameSet × NameSet) (e : Expr) : NameSet × NameSet :=
        e.getUsedConstants.foldl (fun st d => collectAxiomsLoop env d st.1 st.2) st
      match ci with
      | .axiomInfo v => step (seen, axs.insert c) v.type
      | .defnInfo v => step (step (seen, axs) v.type) v.value
      | .thmInfo v => step (step (seen, axs) v.type) v.value
      | .opaqueInfo v => step (step (seen, axs) v.type) v.value
      | .inductInfo v =>
        let st := step (seen, axs) v.type
        v.ctors.foldl (fun st ctor => collectAxiomsLoop env ctor st.1 st.2) st
      | .ctorInfo v => step (seen, axs) v.type
      | .recInfo v => step (seen, axs) v.type
      | .quotInfo _ => (seen, axs)

/-- The set of axiom dependencies of `c`. -/
def collectAxiomsOf (env : Environment) (c : Name) : Array Name :=
  (collectAxiomsLoop env c {} {}).2.toList.foldl (fun acc a => acc.push a) #[]

/-- Check one constant: `(ok, axioms, offending axioms)`. -/
def checkConstant (env : Environment) (c : Name) : Bool × Array Name × Array Name :=
  let axs := collectAxiomsOf env c
  let bad := axs.filter (fun a => !allowedAxioms.contains a)
  (env.contains c && bad.isEmpty, axs, bad)

/-- `true` iff `c` exists and uses only allowed axioms. -/
def constantOk (env : Environment) (c : Name) : Bool :=
  (checkConstant env c).1

/-- Check a list of constants; returns all offending axioms. -/
def badAxiomsOf (env : Environment) (cs : List Name) : Array Name :=
  cs.foldl (fun acc c => acc ++ (checkConstant env c).2.2) #[]

/-! ## Forbidden proof constructs

`native_decide`/`bv_decide` are checked textually on module source as well: they
can produce proofs whose axioms are standard, so the axiom set alone does not
distinguish them.  `sorry`/`admit` are rejected both textually and via
`sorryAx`; `axiom`/`opaque` are rejected via `collectAxiomsOf`. -/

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
  (forbiddenTokens.filter (fun tok => (code.splitOn tok).length > 1))
    |>.map (fun tok => tok)

/-! ## Vacuity checks -/

/-- Strip leading lambdas from a predicate expression. -/
partial def stripLambdas (e : Expr) : Expr :=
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
