import EnvSpec.Posix
import EnvSpec.LinuxKernel

/-! Report contract provenance for the external declarations of C translation units. -/
namespace Klean.Frontend.Contracts

open EnvSpec

/-- The built-in packs: `Posix` and the declarative manifest in
`EnvSpec/linux-kernel.toml`. -/
def defaultPacks : IO (List Library) := do
  let lib ← LinuxKernel.lib
  return [Posix.lib, lib]

/-- Select only the libraries named by the project. Resolve names before
extraction so a misspelled pack cannot silently change the inventory. -/
def select (names : List String) (available : IO (List Library) := defaultPacks) : IO (List Library) := do
  let available ← available
  let mut packs := []
  for name in names do
    let some lib := available.find? (·.name == name)
      | throw (IO.userError s!"unknown env_packs entry '{name}' (available: {String.intercalate ", " (available.map Library.name)})")
    if packs.any (fun (p : Library) => p.name == name) then
      throw (IO.userError s!"duplicate env_packs entry '{name}'")
    packs := lib :: packs
  return packs.reverse

/-- Keep the contract's own provenance. Matching a name supplies no evidence
about the implementation linked by the C project. -/
structure Entry where
  symbol : String
  pack : Option String
  provenance : Provenance

def lookup (packs : List Library) (symbol : String) : Entry :=
  match packs.findSome? (fun p => (p.find? symbol).map (p.name, ·.provenance)) with
  | some (pack, provenance) => ⟨symbol, some pack, provenance⟩
  | none => ⟨symbol, none, .assumed "no selected contract"⟩

/-- The input is the union of external declarations across the extracted
units. A definition elsewhere in the project does not establish linkage. -/
def inventory (packs : List Library) (names : Array String) : List Entry :=
  names.toList.mergeSort.map (lookup packs)

def totals (entries : List Entry) : String :=
  let verified := entries.countP fun e => e.provenance == .verified
  s!"Verified contracts: {verified}, assumed: {entries.length - verified}"

def markdown (packs : List Library) (entries : List Entry) : String := Id.run do
  let selected := if packs.isEmpty then "none" else String.intercalate ", " (packs.map Library.name)
  let mut text := s!"\n## External declarations\n\nSelected packs: {selected}\n\n{totals entries}\n"
  if entries.isEmpty then return text
  text := text ++ "\nProvenance applies to the named contract only. Signatures, linkage and implementations are unchecked.\n\n" ++
    "| Symbol | Pack | Contract provenance |\n|---|---|---|\n"
  for e in entries do
    let status := match e.provenance with
      | .verified => "verified"
      | .assumed reason => s!"assumed ({reason})"
    text := text ++ s!"| `{e.symbol}` | {e.pack.getD "—"} | {status} |\n"
  return text

end Klean.Frontend.Contracts
