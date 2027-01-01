import EnvSpec.Posix

/-! Report contract provenance for the external declarations of C translation units. -/
namespace Klean.Frontend.Contracts

open EnvSpec

private def trim (s : String) : String := s.trimAscii.toString

/-- Parse one contract line's provenance field. -/
private def parseProvenance (field : String) : Except String Provenance :=
  match trim field with
  | "verified" => .ok .verified
  | other =>
    match (other.splitOn "assumed:")[1]? with
    | some reason => .ok (.assumed (trim reason))
    | none => .error s!"malformed provenance: {field}"

/-- Parse a declarative env-spec manifest: `pack = <name>` lines and
`contract = <symbol> | <summary> | verified` or `| assumed:<reason>` lines.
Generic over pack/symbol names: no target-specific names appear here. -/
def parseManifest (text : String) : Except String Library := do
  let mut pack : Option String := none
  let mut contracts : List Contract := []
  for line in text.splitOn "\n" do
    let line := trim line
    if line.isEmpty || line.startsWith "#" then continue
    match (line.splitOn " = ")[1]? with
    | none => throw s!"malformed manifest line: {line}"
    | some rest =>
      if line.startsWith "pack" then
        if pack.isSome then throw "duplicate pack line in manifest"
        pack := some (trim rest)
      else if line.startsWith "contract" then
        let fields := rest.splitOn " | "
        if fields.length != 3 then throw s!"malformed contract line: {line}"
        let prov ← parseProvenance fields[2]!
        contracts := contracts ++ [⟨trim fields[0]!, trim fields[1]!, prov⟩]
      else throw s!"unknown manifest line: {line}"
  match pack with
  | some name => pure ⟨name, contracts⟩
  | none => throw "manifest has no pack line"

/-- Load a manifest file into a `Library`. -/
def loadLibrary (path : String) : IO (Except String Library) := do
  try
    pure (parseManifest (← IO.FS.readFile path))
  catch _ =>
    pure (.error s!"cannot read env-spec manifest '{path}'")

/-- Select only the libraries named by the project. Resolve names before
extraction so a misspelled pack cannot silently change the inventory. -/
def select (names : List String)
    (available : List Library := [Posix.lib]) : Except String (List Library) := do
  let mut packs := []
  for name in names do
    let some lib := available.find? (·.name == name)
      | throw s!"unknown env_packs entry '{name}' (available: {String.intercalate ", " (available.map Library.name)})"
    if packs.any (fun (p : Library) => p.name == name) then
      throw s!"duplicate env_packs entry '{name}'"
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
