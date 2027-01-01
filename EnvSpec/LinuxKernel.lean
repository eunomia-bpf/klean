import Lake.Toml
import EnvSpec.Provenance
/-!
Declarative manifest loading for one external-symbol contract pack.

The pack's contracts live in the TOML manifest `EnvSpec/linux-kernel.toml`
(next to this module); this file only decodes it. Adding, removing or
editing a contract is a manifest edit, not a Lean edit.
-/
namespace EnvSpec
namespace LinuxKernel

open Lake.Toml Lean

/-- A contract entry as written in the manifest. -/
private structure Entry where
  symbol : String
  summary : String
  provenance : Provenance
  deriving Repr

private def strField (t : Table) (k : Name) : Except String String := do
  let some (Value.string _ v) := t.find? k | throw s!"missing string field {k}"
  return v

private def entry (t : Lake.Toml.Table) : Except String Entry := do
  let symbol ← strField t `symbol
  let summary ← strField t `summary
  let provenance ← match t.find? `status with
    | some (Value.string _ "verified") => pure .verified
    | some (Value.string _ "assumed") => .assumed <$> strField t `reason
    | _ => throw s!"contract {symbol}: status must be \"verified\" or \"assumed\""
  if symbol.trimAscii.isEmpty || summary.trimAscii.isEmpty then
    throw s!"contract {symbol}: symbol and summary must be non-empty"
  return ⟨symbol, summary, provenance⟩

/-- Decode a manifest table into a `Library`, rejecting unknown keys,
duplicate symbols, and empty symbol lists. -/
def decode (root : Table) : Except String Library := do
  let mut keys := []
  for (k, _) in root.items do keys := k :: keys
  unless keys == [`library, `contract] || keys == [`contract, `library] do
    throw "manifest must contain exactly a [library] table and [[contract]] entries"
  let some (Value.table _ lib) := root.find? `library | throw "missing [library] table"
  let some (Value.string _ name) := lib.find? `name | throw "missing library name"
  if name.trimAscii.isEmpty then throw "library name must be non-empty"
  let some (Value.array _ entries) := root.find? `contract
    | throw "missing [[contract]] entries"
  if entries.isEmpty then throw "manifest has no [[contract]] entries"
  let mut contracts : List Contract := []
  for e in entries do
    let Value.table _ t := e | throw "contract entry must be a table"
    let c ← entry t
    if contracts.any (fun d => d.symbol == c.symbol) then
      throw s!"duplicate contract symbol {c.symbol}"
    contracts := ⟨c.symbol, c.summary, c.provenance⟩ :: contracts
  return ⟨name, contracts.reverse⟩

def load (path : System.FilePath) : IO Library := do
  let input := Lean.Parser.mkInputContext (← IO.FS.readFile path) path.toString
  match ← (Lake.Toml.loadToml input).toBaseIO with
  | .error _ => throw (IO.userError s!"invalid TOML in {path}")
  | .ok root =>
    match decode root with
    | .ok lib => return lib
    | .error msg => throw (IO.userError s!"{path} {msg}")

/-- The decoded pack, loaded from the manifest next to this module. -/
def lib : IO Library :=
  load (System.FilePath.mk "EnvSpec/linux-kernel.toml")

/-- Inferred bounds helper for a map lookup wrapper; flagged assumed. -/
def inferredLookup (name : String) : Contract :=
  Contract.inferred name "returns a live value while the map lock is held" "call-site shape"

end LinuxKernel
end EnvSpec
