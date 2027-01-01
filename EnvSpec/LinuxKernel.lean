import EnvSpec.Provenance
import Lean.Elab.Tactic.Guard

namespace EnvSpec
namespace LinuxKernel

/-- Raw manifest text, embedded at build time from the sibling manifest file. -/
def manifestText : String := include_str "LinuxKernel.toml"

/-- Split `key = "value"` on the first `=`, trimming whitespace. -/
private def kv (line : String) : Except String (String × String) := do
  let (k, rest) ← match line.splitOn "=" with
    | first :: second :: rest => pure (first, String.intercalate "=" (second :: rest))
    | _ => throw s!"malformed line: {line}"
  let key := (k.trimAscii).toString
  let value := (rest.trimAscii).toString
  if key.isEmpty || !value.startsWith "\"" || !value.endsWith "\"" || value.length < 2 then
    throw s!"expected key = \"value\": {line}"
  return (key, (value.drop 1 |>.dropEnd 1).toString)

/-- Apply one assignment to the accumulator `(name?, entries)`. The second
component accumulates raw entries in reverse order. -/
private def apply
    (acc : Option String × List (Option String × Option String × Option Provenance × Option String))
    (key value : String) : Except String (Option String × List (Option String × Option String × Option Provenance × Option String)) := do
  match key with
  | "name" =>
    if acc.1.isSome then throw "duplicate name"
    return (some value, acc.2)
  | "symbol" | "summary" | "provenance" | "assumed" =>
    match acc.2 with
    | [] => throw s!"{key} outside a [[contracts]] section"
    | (sym, sum, prov, assumed) :: rest =>
      match key with
      | "symbol" => if sym.isSome then throw "duplicate symbol" else return (acc.1, (some value, sum, prov, assumed) :: rest)
      | "summary" => if sum.isSome then throw "duplicate summary" else return (acc.1, (sym, some value, prov, assumed) :: rest)
      | "provenance" =>
        if prov.isSome || assumed.isSome then throw "duplicate provenance"
        if value != "verified" then throw s!"unknown provenance: {value}"
        return (acc.1, (sym, sum, some .verified, assumed) :: rest)
      | "assumed" =>
        if prov.isSome || assumed.isSome then throw "duplicate provenance"
        return (acc.1, (sym, sum, prov, some value) :: rest)
      | _ => throw s!"unknown key: {key}"
  | _ => throw s!"unknown key: {key}"

/-- Finish an entry: all fields present, exactly one provenance source. -/
private def finish
    (e : Option String × Option String × Option Provenance × Option String) : Except String Contract :=
  match e with
  | (some sym, some sum, some prov, none) => return ⟨sym, sum, prov⟩
  | (some sym, some sum, none, some reason) => return ⟨sym, sum, .assumed reason⟩
  | _ => throw "contract entry needs symbol, summary, and exactly one of provenance/assumed"

/-- Parse manifest text into a `Library`. Rejects duplicate names, symbols,
unknown keys, malformed lines, empty packs, and incomplete entries. -/
def parse (text : String) : Except String Library := do
  let mut acc : Option String × List (Option String × Option String × Option Provenance × Option String) := (none, [])
  for raw in text.splitOn "\n" do
    let line := (raw.trimAscii).toString
    if line.isEmpty || line.startsWith "#" then continue
    if line == "[[contracts]]" then
      acc := (acc.1, (none, none, none, none) :: acc.2)
    else if line.startsWith "[[" || line.startsWith "[" then
      throw s!"unsupported section header: {line}"
    else
      let (k, v) ← kv line
      acc ← apply acc k v
  let some name := acc.1 | throw "manifest has no name"
  if name.trimAscii.isEmpty then throw "manifest name is empty"
  if acc.2.isEmpty then throw "manifest has no contracts"
  let mut contracts : List Contract := []
  for e in acc.2 do
    let c ← finish e
    if contracts.any (fun c' => c'.symbol == c.symbol) then
      throw s!"duplicate contract symbol {c.symbol}"
    contracts := c :: contracts
  return ⟨name, contracts.reverse⟩

/-- The bundled pack, loaded from the sibling manifest. A malformed manifest
yields an empty pack, which the `rfl` checks below reject at elaboration. -/
def lib : Library :=
  match parse manifestText with
  | .ok l => l
  | .error _ => ⟨"", []⟩

-- Compile-time gate: the bundled manifest parses and names its pack.
#guard lib.name == "linux-kernel"

-- Compile-time gate: the bundled manifest contributes every entry.
#guard lib.contracts.length == 7

/-- Inferred bounds helper for a map lookup wrapper; flagged assumed. -/
def inferredLookup (name : String) : Contract :=
  Contract.inferred name "returns a live value while the map lock is held" "call-site shape"

end LinuxKernel
end EnvSpec
