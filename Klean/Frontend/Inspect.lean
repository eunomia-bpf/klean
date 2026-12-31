import CompCert.Cfrontend.Csyntax
import CompCert.Cfrontend.Ctypes
import Lean.Data.Json
import Lean.Data.Json.Parser

/-!
Inspection of an exported `CsyntaxProgram`: enumerate defined functions and
unresolved external symbols, and hash each function's AST for incremental
change detection.
-/
namespace Klean.Frontend

open CompCert Lean

/-- A defined function: identifier and structural key/hash. -/
structure FnInfo where
  id : CompCert.Ident
  name : String
  key : String
  hash : UInt64
  deriving Repr, BEq

/-- FNV-1a 64-bit hash of a string. -/
def strHash (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ (UInt64.ofNat b.toNat)) * 0x100000001b3) 0xcbf29ce484222325

-- Render the typed tree itself, independent of the exporter's Lean aliases,
-- source locations and whitespace. Floating constants retain their bit patterns.
deriving instance Repr for Val
deriving instance Repr for CompCert.Expr, Exprlist
deriving instance Repr for Statement, LabeledStatements
deriving instance Repr for CompCert.Function

/-- The return type, calling convention, declarations and entire statement tree. -/
def fnKey (f : CompCert.Function) : String := reprStr f

/-- Names from the exporter's identifier table. -/
def keyOfName? (names : List (CompCert.Ident × String)) (id : CompCert.Ident) : Option String :=
  names.find? (fun x => x.1 == id) |>.map (fun x => x.2)

/-- All defined (internal) functions of `p` with their C names. -/
def definedFunctions (p : CsyntaxProgram) (names : List (CompCert.Ident × String)) : List FnInfo :=
  p.progDefs.filterMap fun (id, d) =>
    match d with
    | .Gfun (.Internal f) =>
        let key := fnKey f
        some { id := id, name := (keyOfName? names id).getD (toString id),
               key := key, hash := strHash (key ++ (keyOfName? names id).getD "") }
    | _ => none

private def externalDecls (p : CsyntaxProgram) : List (CompCert.Ident × ExternalFunction × CType) :=
  p.progDefs.filterMap fun (id, d) =>
    match d with
    | .Gfun (.External ef _ res _) => some (id, ef, res)
    | _ => none

/-- All external functions referenced by `p`. -/
def externals (p : CsyntaxProgram) : List (CompCert.Ident × CType) :=
  (externalDecls p).map fun (id, _, res) => (id, res)

/-- CompCert emits its debug builtin as an ordinary external. Keep allocation
primitives and user declarations, even if they share a compiler prefix. -/
private def compilerProvided : ExternalFunction → Bool
  | .EF_builtin .. | .EF_runtime .. | .EF_external "__builtin_debug" _ => true
  | _ => false

/-- JSON report of functions and externals. -/
def programJson (p : CsyntaxProgram) (names : List (CompCert.Ident × String)) : Lean.Json :=
  let fns := definedFunctions p names
  let ext := externalDecls p
  Json.mkObj [
    ("functions", Json.arr (fns.toArray.map fun f => Json.mkObj [
      ("id", Json.num (Lean.JsonNumber.fromNat f.id)),
      ("name", Json.str f.name),
      ("hash", Json.str (toString f.hash))])),
    ("externals", Json.arr (ext.toArray.map fun (id, ef, _) => Json.mkObj [
      ("compilerProvided", Json.bool (compilerProvided ef)),
      ("id", Json.num (Lean.JsonNumber.fromNat id)),
      ("name", Json.str ((keyOfName? names id).getD (toString id)))]))]

end Klean.Frontend
