/-
  Solver.Machine.Symbols — Function addresses from the symbol table of an ELF64
  little-endian file. Symbols only propose entry points. A property proved from
  an entry point does not depend on the name or size recorded for it.
-/
import Solver.Machine.Image

namespace Solver.Machine.Image

/-- Values of the function symbols in one table of 24-byte records. -/
def functionsIn (f : ByteArray) (off : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc =>
    match le f (off + 24 * n + 4) 1, le f (off + 24 * n + 8) 8 with
    | some info, some value =>
      functionsIn f off n (if info % 16 == 2 && value != 0 then value :: acc else acc)
    | _, _ => functionsIn f off n acc

/-- Function entry addresses, possibly repeated, from every `SHT_SYMTAB` section. -/
def functions (f : ByteArray) : Option (List Nat) := do
  let off ← le f 40 8
  let stride ← le f 58 2
  let count ← le f 60 2
  (List.range count).foldlM (init := []) fun acc i => do
    let header := off + stride * i
    if (← le f (header + 4) 4) != 2 then return acc
    let start ← le f (header + 24) 8
    let size ← le f (header + 32) 8
    return functionsIn f start (size / 24) acc

end Solver.Machine.Image
