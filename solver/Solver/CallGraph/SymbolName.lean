/-! Identity of a printed LLVM global name without its sigil, following
`extract.symbol_identity`. LLVM spells one object as `g` or `"g"`, with hex byte
escapes inside quotes, while an unquoted number names a slot of its module and
differs from the quoted name with the same digits. -/
namespace Solver.CallGraph.SymbolName

private def hex (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def utf8 (c : Char) : List UInt8 := String.utf8EncodeChar c

/-- The bytes of a quoted name, starting after the opening quote. -/
def quotedBytes : List Char → List UInt8
  | [] | ['"'] => []
  | '\\' :: '\\' :: rest => 92 :: quotedBytes rest
  | '\\' :: a :: b :: rest =>
    match hex a, hex b with
    | some x, some y => UInt8.ofNat (16 * x + y) :: quotedBytes rest
    | _, _ => 92 :: quotedBytes (a :: b :: rest)
  | c :: rest => utf8 c ++ quotedBytes rest
termination_by s => s.length

/-- Whether the name is a numbered slot, and its bytes. -/
def identity (symbol : String) : Bool × List UInt8 :=
  match symbol.toList with
  | '"' :: rest => (false, quotedBytes rest)
  | chars => (!chars.isEmpty && chars.all Char.isDigit, chars.flatMap utf8)

/-- Two spellings that name one object of a module. -/
def same (a b : String) : Bool := identity a == identity b

theorem same_refl (a : String) : same a a = true := by simp [same]

end Solver.CallGraph.SymbolName
