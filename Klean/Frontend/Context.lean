import Klean.Frontend.Inspect

/-!
Fingerprints for the part of a Csyntax translation unit shared by all functions.
A function body refers to globals and composite types by identifier. Their
definitions can change independently, even in a unit containing only data.
-/
namespace Klean.Frontend

open CompCert Lean

deriving instance Repr for InitData, Globvar, CFundef, Globdef

/-- Keep the ordered symbol table, including the position of each internal
function. Its typed definition already has its own fingerprint. -/
private def contextDef : Globdef CFundefC CType → Globdef (CFundef Unit) CType
  | .Gvar v => .Gvar v
  | .Gfun (.External ef args res cc) => .Gfun (.External ef args res cc)
  | .Gfun (.Internal _) => .Gfun (.Internal ())

/-- The exporter constructs the composite environment from `progTypes` with
`makeProgram`. Fingerprint the ordered definitions that determine the layout. -/
def contextHash (p : CsyntaxProgram) : UInt64 :=
  let defs := p.progDefs.map fun (id, d) => (id, contextDef d)
  strHash (reprStr (p.progMain, p.progPublic, p.progTypes, defs))

/-- Extend the ordinary inspection report for the CI proof store. -/
def verifyProgramJson (p : CsyntaxProgram) (names : List (CompCert.Ident × String)) : Json :=
  (programJson p names).setObjVal! "context" (.str (toString (contextHash p)))

end Klean.Frontend
