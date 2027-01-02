/-! Identity of a printed LLVM global name without its sigil. LLVM spells one
object as `g` or `"g"`, with hex byte escapes inside quotes. This mirrors
`symbol_identity` in the extractor. -/
namespace Klean.Llvm.SymbolName

private def hex (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 65 ≤ c && c ≤ 70 then some (c - 55)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else none

-- `\\` is one backslash and `\XX` one byte. Any other backslash is literal.
-- One unit of fuel per input byte suffices: every step consumes at least one.
private def unescape : Nat → List UInt8 → List UInt8
  | 0, bytes => bytes
  | _ + 1, [] => []
  | fuel + 1, 92 :: 92 :: tail => 92 :: unescape fuel tail
  | fuel + 1, 92 :: h :: l :: after =>
    match hex h, hex l with
    | some a, some b => (16 * a + b) :: unescape fuel after
    | _, _ => 92 :: unescape fuel (h :: l :: after)
  | fuel + 1, c :: rest => c :: unescape fuel rest

/-- `(numbered, bytes)`. An unquoted number is a slot of its own module,
unlike the name `"0"`. -/
def identity (symbol : String) : Bool × List UInt8 :=
  match symbol.toUTF8.data.toList with
  | 34 :: rest => (false, unescape rest.length rest.dropLast)
  | bytes => (!bytes.isEmpty && bytes.all (fun c => 48 ≤ c && c ≤ 57), bytes)

/-- Two spellings of one symbol. -/
def same (a b : String) : Bool := a == b || identity a == identity b

example : same "walk" "\"walk\"" = true := by decide +kernel
example : same "walk" "\"\\77al\\6B\"" = true := by decide +kernel
example : same "\"a\\\\b\"" "\"a\\5Cb\"" = true := by decide +kernel
example : same "0" "\"0\"" = false := by decide +kernel
example : same "walk" "\"\\01walk\"" = false := by decide +kernel
example : same "walk" "other" = false := by decide +kernel

end Klean.Llvm.SymbolName
