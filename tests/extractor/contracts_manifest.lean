import Lean
import Extractor.Contracts
import EnvSpec.Posix

open Klean.Frontend.Contracts

/-! Regression tests for declarative env-spec manifest loading: first-` = `
splitting, exact provenance, duplicate-symbol rejection, and manifest
selection. Generic pack and symbol names throughout. -/

private def expectOk {α} (label : String) (r : Except String α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{label}: expected success, got error: {e}")

private def expectErr (label : String) (needle : String) (r : Except String α) : IO Unit :=
  match r with
  | .error e =>
      if e.contains needle then pure ()
      else throw (IO.userError s!"{label}: expected error containing '{needle}', got '{e}'")
  | .ok _ => throw (IO.userError s!"{label}: expected error containing '{needle}', got success")

private def single (sym : String) (prov : String) : String :=
  s!"pack = test-pack\ncontract = {sym} | summary | {prov}\n"

run_cmd do
  -- (a) A valid manifest parses, and selection resolves its contracts
  -- while still rejecting unknown pack names.
  let lib ← expectOk "valid manifest" (parseManifest
    "pack = test-pack\ncontract = alpha | first | verified\ncontract = beta | second | assumed:reason one\n")
  unless lib.name == "test-pack" do throwError "valid manifest: wrong pack name"
  unless lib.contracts.length == 2 do throwError "valid manifest: expected 2 contracts"
  unless (lib.contracts.head?.map (·.provenance) == some .verified) do
    throwError "valid manifest: alpha must be verified"
  unless (lib.contracts.drop 1 |>.head?.map (·.provenance)) == some (EnvSpec.Provenance.assumed "reason one") do
    throwError "valid manifest: beta provenance lost"
  let packs ← expectOk "manifest selection" (select ["test-pack"] [lib])
  unless packs.length == 1 && (packs.head?.map (·.name) == some "test-pack") do
    throwError "manifest selection: wrong packs"
  expectErr "unknown pack" "unknown env_packs entry 'no-such-pack'" (select ["no-such-pack"] [lib])

  -- The repository manifest resolves all seven of its contracts.
  let kernel ← match ← loadLibrary "usecases/linux/packs/envspec-linux-kernel.manifest" with
    | .ok lib => pure lib
    | .error e => throwError s!"repository manifest: {e}"
  unless kernel.contracts.length == 7 do throwError s!"repository manifest: expected 7 contracts, got {kernel.contracts.length}"
  let _ ← expectOk "repository manifest selection" (select [kernel.name] [kernel])

  -- Discovery from the `usecases` root resolves the kernel pack by name,
  -- and still rejects unknown packs.
  let discovered ← match ← selectWithManifests ["linux-kernel"] "usecases" with
    | .ok packs => pure packs
    | .error e => throwError s!"usecases discovery: {e}"
  unless discovered.length == 1 && (discovered.head?.map (·.name) == some "linux-kernel") do
    throwError "usecases discovery: wrong packs"
  match ← selectWithManifests ["no-such-pack"] "usecases" with
  | .error e =>
      unless e.contains "unknown env_packs entry 'no-such-pack'" do
        throwError s!"usecases discovery unknown: {e}"
  | .ok _ => throwError "usecases discovery unknown: expected error, got success"

  -- (b) Provenance is exact: a bare `assumed:` and a value with an
  -- embedded ` = ` are rejected, while a reason containing ` = ` is
  -- preserved verbatim.
  expectErr "bare assumed:" "malformed provenance" (parseManifest (single "gamma" "assumed:"))
  expectErr "verified with embedded separator" "malformed provenance"
    (parseManifest (single "gamma" "verified = assumed:pending"))
  let eqReason ← expectOk "reason with equals" (parseManifest (single "gamma" "assumed:x = y"))
  unless (eqReason.contracts.head?.map (·.provenance)) == some (EnvSpec.Provenance.assumed "x = y") do
    throwError "reason with equals: provenance not preserved verbatim"

  -- A summary containing ` = ` is not discarded at the second separator.
  let withSummary ← expectOk "summary with equals" (parseManifest
    "pack = test-pack\ncontract = delta | flag = 1 enables the path | verified\n")
  unless (withSummary.contracts.head?.map (·.summary) == some "flag = 1 enables the path") do
    throwError "summary with equals: summary truncated at second separator"

  -- (c) A duplicate contract symbol is rejected regardless of row order.
  expectErr "duplicate symbol, forward order" "duplicate contract symbol 'alpha'" (parseManifest
    "pack = test-pack\ncontract = alpha | first | verified\ncontract = beta | second | verified\ncontract = alpha | again | verified\n")
  expectErr "duplicate symbol, reverse order" "duplicate contract symbol 'alpha'" (parseManifest
    "pack = test-pack\ncontract = alpha | again | verified\ncontract = beta | second | verified\ncontract = alpha | first | verified\n")
