import EnvSpec.Posix

/-! Report contract provenance for the external declarations of C translation units. -/
namespace Klean.Frontend.Contracts

open EnvSpec

private def trim (s : String) : String := s.trimAscii.toString

/-- Parse one contract line's provenance field. The field must be exactly
`verified` or `assumed:<nonempty reason>`; anything else, including a bare
`assumed:` or a value such as `verified = assumed:pending`, is malformed.
The reason may itself contain ` = `. -/
private def parseProvenance (field : String) : Except String Provenance :=
  let field := trim field
  if field == "verified" then
    .ok .verified
  else if field.startsWith "assumed:" then
    let reason := trim (field.drop (String.length "assumed:") |>.toString)
    if reason.isEmpty then .error s!"malformed provenance: {field}"
    else .ok (.assumed reason)
  else
    .error s!"malformed provenance: {field}"

/-- Split `line` at the first ` = `, returning the exact key and the rest
verbatim. Later ` = ` occurrences stay in the value. -/
private def splitKeyValue (line : String) : Option (String × String) :=
  match line.splitOn " = " with
  | [] => none
  | [_] => none
  | key :: rest => some (key, String.intercalate " = " rest)

/-- Parse a declarative env-spec manifest: `pack = <name>` lines and
`contract = <symbol> | <summary> | verified` or `| assumed:<reason>` lines.
Generic over pack/symbol names: no target-specific names appear here. -/
def parseManifest (text : String) : Except String Library := do
  let mut pack : Option String := none
  let mut contracts : List Contract := []
  for line in text.splitOn "\n" do
    let line := trim line
    if line.isEmpty || line.startsWith "#" then continue
    let some (key, rest) := splitKeyValue line
      | throw s!"malformed manifest line: {line}"
    if key == "pack" then
      if pack.isSome then throw "duplicate pack line in manifest"
      pack := some (trim rest)
    else if key == "contract" then
      let fields := rest.splitOn " | "
      if fields.length != 3 then throw s!"malformed contract line: {line}"
      let symbol := trim fields[0]!
      if contracts.any (fun c => c.symbol == symbol) then
        throw s!"duplicate contract symbol '{symbol}' in manifest"
      let prov ← parseProvenance fields[2]!
      contracts := contracts ++ [⟨symbol, trim fields[1]!, prov⟩]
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

/-- Like `select`, but a name not among the built-in `available` libraries is
first resolved from a declarative manifest `envspec-<name>.manifest`. The
manifest is looked up directly under `usecasesDir` (when a pack directory is
passed) and otherwise discovered as
`<usecasesDir>/<target>/packs/envspec-<name>.manifest` for each subdirectory
`<target>` of `usecasesDir`, in sorted order. A missing manifest leaves the
name unknown, so `select` still rejects it; a present but malformed manifest
is an error. -/
def selectWithManifests (names : List String) (usecasesDir : System.FilePath)
    (available : List Library := [Posix.lib]) : IO (Except String (List Library)) := do
  let mut libs := available
  for name in names do
    if libs.any (·.name == name) then continue
    let fileName := s!"envspec-{name}.manifest"
    let entries : Array IO.FS.DirEntry ← try usecasesDir.readDir catch _ => pure #[]
    let mut candidates := [usecasesDir / fileName]
    for entry in (entries.map (fun e => e.path.fileName)).filterMap id |>.qsort (· < ·) do
      candidates := candidates ++ [usecasesDir / entry / "packs" / fileName]
    let mut found : Option Library := none
    for path in candidates do
      if !(← path.pathExists) then continue
      match ← loadLibrary path.toString with
      | .ok lib => found := some lib; break
      | .error msg => return .error msg
    if let some lib := found then libs := libs ++ [lib]
  pure (select names libs)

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
