import Lean
import Lake.Toml.Load
import Lake.Toml.Decode
import Lake.Util.FilePath
import Lean.Data.Json
import Klean.AxiomGate
import Klean.Frontend.Extract
import Klean.Frontend.Context
import Klean.Frontend.Inspect
import Klean.Frontend.Flow

/-!
# `Klean.Verify`: CI-first zero-generated-AST verification

`klean verify --config .klean.toml` extracts the target C sources fresh from the
current commit on every run into an ephemeral, gitignored work directory
(`.klean/work/verify`), compiles the proofs against the freshly extracted
`Csyntax` ASTs, and runs the meta-audit:

* no `sorry`, `admit`, `axiom`, `opaque`, `native_decide` or `bv_decide` in the
  proof bundle; only the standard axioms are allowed;
* every extracted target function is referenced by a standalone verified theorem
  statement (no dead or shadow-only extractions);
* function ASTs and shared declarations are compared with the proof-store hashes;
  any mismatch is a hard failure (never a stale proof accepted).

The LLVM backend instead replays Flow certificates over fresh IR, with
typed inline assembly obligations reported separately.
-/
namespace Klean.Verify

open Lean

/-- The tiny target config (`.klean.toml`). -/
structure Config where
  backend : Option String := none
  flowPack : Option String := none
  hasProofSettings : Bool := false
  compileCommands : String := "compile_commands.json"
  targets : List String := []
  requireCommands : Bool := false
  envPacks : List String := []
  specs : String := ""
  proofs : String := ""
  proofStore : String := "proofs"
  errors : List String := []
  deriving Repr

private def proofKeys : List Name := [`env_packs, `specs, `proofs, `proof_store]

/-- A single quoted target or pack also denotes a one-element list. -/
private def strings (table : Lake.Toml.Table) (key : Name) : Lake.Toml.DecodeM (List String) := do
  if let some (.string _ s) := table.find? key then return [s]
  let values : Array String ← Lake.Toml.tryDecode (table.decodeD key #[])
  return values.toList

private def decodeConfig (table : Lake.Toml.Table) : Lake.Toml.DecodeM Config := do
  let defaults : Config := {}
  let keys := [`backend, `compile_commands, `targets, `flow_pack] ++ proofKeys
  for (key, value) in table.items do
    unless keys.contains key do
      Lake.Toml.logDecodeErrorAt value.ref s!"unknown key {key}"
      continue
    -- Escaped NUL is valid TOML, but file and process APIs truncate at NUL.
    let values := match value with
      | .array _ xs => xs
      | v => #[v]
    for v in values do
      if let .string ref s := v then
        if s.contains '\x00' then
          Lake.Toml.logDecodeErrorAt ref s!"key {key}: unexpected NUL in string"
  return {
    backend := ← Lake.Toml.tryDecode (table.decode? `backend)
    flowPack := ← Lake.Toml.tryDecode (table.decode? `flow_pack)
    hasProofSettings := proofKeys.any (table.contains ·)
    compileCommands := ← Lake.Toml.tryDecode (table.decodeD `compile_commands defaults.compileCommands)
    requireCommands := table.contains `compile_commands
    targets := ← strings table `targets
    envPacks := ← strings table `env_packs
    specs := ← Lake.Toml.tryDecode (table.decodeD `specs "")
    proofs := ← Lake.Toml.tryDecode (table.decodeD `proofs "")
    proofStore := ← Lake.Toml.tryDecode (table.decodeD `proof_store defaults.proofStore)
  }

/-- Parse the flat verification schema with the toolchain's TOML reader.
Discard partially decoded settings on error, before selecting a backend. -/
def parseConfig (txt : String) (fileName := ".klean.toml") : IO Config := do
  let ctx := Parser.mkInputContext txt fileName
  match ← (Lake.Toml.loadToml ctx).toBaseIO with
  | .error log => return { errors := ← log.toList.mapM (·.toString) }
  | .ok table =>
    let .ok cfg errors := (decodeConfig table).run #[]
    if errors.isEmpty then return cfg
    return { errors := errors.toList.map fun e =>
      let pos := ctx.fileMap.toPosition (e.ref.getPos?.getD 0)
      s!"{fileName}:{pos.line}:{pos.column}: {e.msg}" }

def readConfig (root : System.FilePath) (path : String) : IO Config := do
  let p := root / path
  if !(← p.pathExists) then return { errors := [s!"missing config {p}"] }
  parseConfig (← IO.FS.readFile p) p.toString

/-- Locate the `klean` package root for an ephemeral Lake workspace: explicit env
`KLEAN_ROOT`, the project's `.lake/packages/klean`, or the current directory. -/
def kleanRoot (root : System.FilePath) : IO System.FilePath := do
  match (← IO.getEnv "KLEAN_ROOT") with
  | some p => return p
  | none =>
      let c1 := root / ".lake" / "packages" / "klean"
      if ← (c1 / "lakefile.toml").pathExists then return c1
      let c2 := root / ".lake" / "packages" / "klean" / ".lake" / "packages" / "klean"
      if ← (c2 / "lakefile.toml").pathExists then return c2
      return root

def modName (p : String) : String := Klean.Frontend.targetModule p

/-- FNV-1a 64-bit of a file, as a decimal string (same scheme as `klean`). -/
def fnv (path : System.FilePath) : IO String := do
  if !(← path.pathExists) then return ""
  if ← path.isDir then return ""
  let bytes ← IO.FS.readBinFile path
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in bytes.toList do
    h := (h ^^^ (UInt64.ofNat b.toNat)) * 0x100000001b3
  return toString h

/-- File-local C names may occur in several translation units. -/
structure FunctionHash where
  target : String
  name : String
  hash : String
  deriving FromJson, ToJson

/-- One entry per translation unit, including those with no functions. -/
structure ContextHash where
  target : String
  hash : String
  deriving FromJson, ToJson

structure ProofStore where
  functions : Array FunctionHash
  contexts : Array ContextHash
  deriving FromJson, ToJson

def readHashes (p : System.FilePath) : IO ProofStore := do
  if !(← p.pathExists) then return ⟨#[], #[]⟩
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
  if let .error _ := j.getObjVal? "contexts" then
    throw (IO.userError s!"{p} lacks translation unit hashes. Run verify --update-store and review the changes.")
  IO.ofExcept (fromJson? j)

def writeHashes (p : System.FilePath) (hs : ProofStore) : IO Unit := do
  let tmp := p.addExtension "tmp"
  IO.FS.writeFile tmp ((toJson hs).pretty ++ "\n")
  IO.FS.rename tmp p

/-- Run a shell command, returning `(exitCode, stdout ++ stderr)`. -/
def sh (root : System.FilePath) (cmd : String) : IO (UInt32 × String) := do
  let out ← IO.Process.output
    { cmd := "bash", args := #["-c", cmd], cwd := some root }
  return (out.exitCode, out.stdout ++ out.stderr)

/-- Copy a file by reading its bytes (IO.FS has no copyFile in this core). -/
def copyFile (src dst : System.FilePath) : IO Unit := do
  IO.FS.writeBinFile dst (← IO.FS.readBinFile src)

/-- Where `verify` puts ephemeral Lean files. -/
def verifyWork : System.FilePath := ".klean" / "work" / "verify"

def modOfTarget (t : String) : String := Klean.Frontend.targetModule t

/-- Discover proof modules by their paths under the configured source root.
Keep symlinked files under their local names, and stop directory cycles. -/
private def proofModules (root work : System.FilePath) : IO (List Name) := do
  let root ← IO.FS.realPath root
  let work ← IO.FS.realPath work
  let seen ← IO.mkRef ({} : Std.HashSet System.FilePath)
  let paths ← root.walkDir fun dir => do
    let real ← IO.FS.realPath dir
    if real == work || (dir != root && [some ".lake", some ".git"].contains dir.fileName) then
      return false
    if (← seen.get).contains real then
      throw (IO.userError s!"repeated proof directory {dir} resolves to {real}")
    seen.modify (·.insert real)
    return true
  let mut mods := #[]
  for path in paths do
    if path.extension != some "lean" || (← path.isDir) then continue
    let rel := Lake.relPathFrom root path
    let parts := (rel.withExtension "").components
    -- Exact Lake globs use dot-separated identifiers without escapes.
    unless parts.all (fun part => Name.escapePart part == some part) do
      throw (IO.userError s!"expected Lean identifiers in proof module path {rel}")
    let name := parts.foldl Name.str .anonymous
    if name.getRoot == `VerifyBundle || name == `MetaAudit then
      throw (IO.userError s!"proof module {name} conflicts with generated verification modules")
    mods := mods.push name
  return (mods.qsort Name.quickLt).toList

/-- Quote Lean imports and name literals even when a component is a keyword. -/
private def moduleId (n : Name) : String :=
  n.toStringWithSep "." true (fun _ => true)

/-- Bind only the proof modules to their local builds. Putting the entire
directory first on LEAN_PATH also shadows dependency submodules sharing a
root name, such as a local Specs.lean and an imported Specs.* library. -/
private def auditSetup (lakeDir : System.FilePath) (proofMods : List Name) : IO Unit := do
  let build := lakeDir / ".lake" / "build"
  let mut setup : ModuleSetup := { name := `MetaAudit }
  for name in proofMods do
    let mod ← ModuleSetup.load (modToFilePath (build / "ir") name "setup.json")
    unless mod.name == name do
      throw (IO.userError s!"expected proof module {name}, found {mod.name}")
    let file := modToFilePath (build / "lib" / "lean") name "olean"
    -- A non-modular audit needs the private declarations as well.
    let arts : ImportArtifacts := if mod.isModule then
        .ofArrays #[#[file, file.addExtension "server", file.addExtension "private"],
                    #[file.withExtension "ir.sig", file.withExtension "ir"]]
      else .ofArrays #[#[file]]
    setup := { setup with importArts := setup.importArts.insert mod.name arts }
  IO.FS.writeFile (lakeDir / "MetaAudit.setup.json") (toJson setup).compress

/-- Verify config at `root / cfgPath`: extract targets fresh, build the bundle
against the fresh ASTs, run the meta-audit, and fail hard on any mismatch. -/
def runVerify (root : System.FilePath) (cfgPath : String) (writeStore : Bool)
    (flowReport := false) : IO UInt32 := do
  let root ← IO.FS.realPath root
  let summaryPath := root / "klean-summary.md"
  if ← summaryPath.pathExists then IO.FS.removeFile summaryPath
  Klean.Frontend.Flow.clearReports (root / verifyWork)
  let cfg ← readConfig root cfgPath
  if !cfg.errors.isEmpty then
    for msg in cfg.errors do IO.eprintln s!"verify: {msg.trimAscii}"
    return 1
  let build ← IO.getEnv "KLEAN_LLVM_BUILD_DIR"
  let discovery := cfg.targets.isEmpty && !cfg.hasProofSettings
  let defaultBackend := if build.isSome && discovery then "llvm" else "csyntax"
  match cfg.backend.getD defaultBackend with
  | "llvm" =>
    if writeStore || cfg.hasProofSettings then
      IO.println "verify: LLVM generates fresh certificates and cannot use Csyntax proof settings or --update-store"
      return 1
    let db := root / build.getD "." / cfg.compileCommands
    let kroot ← IO.FS.realPath (← kleanRoot root)
    try
      return ← Klean.Frontend.Flow.verify kroot root (root / verifyWork) db cfg.targets flowReport cfg.flowPack
    catch e =>
      IO.eprintln s!"verify: {e}"
      return 1
  | "csyntax" =>
    if cfg.flowPack.isSome then
      IO.println "verify: flow_pack requires the LLVM backend"
      return 1
    if flowReport then
      IO.println "verify: --flow-report requires the LLVM backend"
      return 1
  | other =>
    IO.println s!"verify: unsupported backend {other}"
    return 1
  -- 1. compile_commands: targets list; if omitted, all translated C files
  let ccPath := if cfg.compileCommands.startsWith "/" then cfg.compileCommands
                else toString (root / cfg.compileCommands)
  let inputs ← try
      Klean.Frontend.CompileUnit.read root ccPath cfg.targets cfg.requireCommands
    catch e =>
      IO.eprintln s!"verify: {e}"
      return 1
  let targets := inputs.toList.map (·.target)
  if targets.isEmpty then
    IO.println "verify: no targets"
    return 1
  let moduleNames ← match Klean.Frontend.targetModules targets.toArray with
    | .ok names => pure names
    | .error msg =>
      IO.eprintln s!"verify: {msg}"
      return 1
  -- 2. ephemeral work dir (gitignored), fresh AST extraction on every run
  let work := root / verifyWork
  let astDir := work / "ast"
  let lakeDir := work / "lake"
  if ← astDir.pathExists then IO.FS.removeDirAll astDir
  if ← lakeDir.pathExists then IO.FS.removeDirAll lakeDir
  IO.FS.createDirAll astDir
  IO.FS.createDirAll lakeDir
  let kroot ← IO.FS.realPath (← kleanRoot root)
  let pc ← match (← Klean.Frontend.proofcertDir kroot) with
    | some d => pure d
    | none => match (← Klean.Frontend.proofcertDir root) with
      | some d => pure d
      | none => throw (IO.userError "proofcert checkout not found")
  let pc ← IO.FS.realPath pc
  -- 3. extract each target in its compilation directory
  let mut mods : List String := []
  let mut fnHashes : Array FunctionHash := #[]
  let mut externals : Array String := #[]
  let mut failed := false
  for input in inputs do
    let t := input.target
    let m := moduleNames[t]!
    let ns := s!"VerifyBundle.{m}"
    if m != modName t then IO.println s!"verify: {t} → import {ns}.{m}Prog"
    let (ok, out) ← Klean.Frontend.extractUnit pc root input ns m astDir
    if !ok then
      IO.println s!"extract failed for {t}: {out}"
      failed := true
    else
      mods := mods ++ [m]
  if failed then return 1
  -- 4. ephemeral lake workspace
  let proofsPath := if cfg.proofs.isEmpty then "proofs" else cfg.proofs
  let proot := root / proofsPath
  if !(← proot.pathExists) then
    IO.println s!"verify: missing proofs dir {proot}"
    return 1
  let proofNames ← try
      proofModules proot work
    catch e =>
      IO.eprintln s!"verify: {e}"
      return 1
  if proofNames.isEmpty then
    IO.println s!"verify: no proof modules in {proot}"
    return 1
  let proofMods := proofNames.map moduleId
  -- Reuse the pinned dependency checkouts when running from a built package.
  let packages := kroot / ".lake" / "packages"
  let packagesDir := if ← packages.pathExists then s!"packagesDir = {repr (toString packages)}\n" else ""
  let lf := s!"name = \"klean-verify\"\nversion = \"0.1.0\"\n\n" ++
    packagesDir ++
    s!"[[require]]\nname = \"klean\"\npath = {repr (toString kroot)}\n\n" ++
    "[[lean_lib]]\nname = \"VerifyBundle\"\nglobs = [\"VerifyBundle\", \"VerifyBundle.+\"]\n\n" ++
    "[[lean_lib]]\nname = \"VerifyProofs\"\nsrcDir = \"proofs\"\nglobs = [" ++
    String.intercalate ", " (proofNames.map (fun n => s!"\"{n}\"")) ++ "]\n"
  IO.FS.writeFile (lakeDir / "lakefile.toml") lf
  if ← (kroot / "lean-toolchain").pathExists then
    copyFile (kroot / "lean-toolchain") (lakeDir / "lean-toolchain")
  -- link the extracted ASTs in
  let bundle := lakeDir / "VerifyBundle"
  IO.FS.createDirAll bundle
  for m in mods do
    let sub := bundle / m
    IO.FS.createDirAll sub
    for suff in ["Src", "Prog", "Names"] do
      let src := astDir / s!"{m}{suff}.lean"
      if ← src.pathExists then copyFile src (sub / s!"{m}{suff}.lean")
  -- Keep proof sources separate from the generated inspection and audit files.
  let proofDir := lakeDir / "proofs"
  for name in proofNames do
    let dst := modToFilePath proofDir name "lean"
    if let some parent := dst.parent then IO.FS.createDirAll parent
    copyFile (modToFilePath proot name "lean") dst
  -- 5. Inspect typed functions and their translation unit contexts
  let mut ilst : List String := ["import Klean.Frontend.Context"]
  for m in mods do
    ilst := ilst ++ [s!"import VerifyBundle.{m}.{m}Src", s!"import VerifyBundle.{m}.{m}Prog"]
  let reports := mods.map fun m =>
    s!"verifyProgramJson VerifyBundle.{m}.{m}.p VerifyBundle.{m}.{m}Src.names"
  ilst := ilst ++ ["open Klean.Frontend",
    "#eval IO.FS.writeFile \"report.json\" (Lean.Json.arr #[" ++
      String.intercalate ", " reports ++ "]).compress"]
  IO.FS.writeFile (lakeDir / "Inspect.lean") (String.intercalate "\n" ilst ++ "\n")
  -- 6. lake update + build fresh AST
  let (uc, uo) ← sh lakeDir "lake update --keep-toolchain"
  if uc != 0 then
    IO.println s!"lake update failed:\n{uo}"
    return 1
  let mut bargs : List String := []
  for m in mods do bargs := bargs ++ [s!"VerifyBundle.{m}.{m}Prog"]
  let (bc, bo) ← sh lakeDir ("lake build " ++ String.intercalate " " bargs)
  if bc != 0 then
    IO.println s!"build of fresh AST failed:\n{bo}"
    return 1
  -- Read exactly one inspection report per fresh translation unit.
  let (ic, io) ← sh lakeDir "lake env lean Inspect.lean"
  if ic != 0 then
    IO.println s!"AST inspect failed:\n{io}"
    return 1
  let report ← IO.ofExcept (Json.parse (← IO.FS.readFile (lakeDir / "report.json")))
  let units ← IO.ofExcept report.getArr?
  if units.size != targets.length then
    IO.println "verify: incomplete AST report"
    return 1
  let mut contexts : Array ContextHash := #[]
  for target in targets, unit in units do
    let hash ← IO.ofExcept (unit.getObjValAs? String "context")
    contexts := contexts.push { target, hash }
    for fn in (← IO.ofExcept (unit.getObjValAs? (Array Json) "functions")) do
      let name ← IO.ofExcept (fn.getObjValAs? String "name")
      let hash ← IO.ofExcept (fn.getObjValAs? String "hash")
      fnHashes := fnHashes.push { target, name, hash }
    for ext in (← IO.ofExcept (unit.getObjValAs? (Array Json) "externals")) do
      let name ← IO.ofExcept (ext.getObjValAs? String "name")
      if !externals.contains name then externals := externals.push name
  if fnHashes.isEmpty then
    IO.println "verify: no defined functions"
    return 1
  let storeDir := if cfg.proofStore.startsWith "/" then (cfg.proofStore : System.FilePath)
                  else root / cfg.proofStore
  let store := storeDir / "ast-hashes.json"
  if !writeStore then
    let stored ← try
        readHashes store
      catch e =>
        IO.eprintln s!"verify: cannot read proof store: {e}"
        return 1
    for f in fnHashes do
      match stored.functions.find? (fun x => x.target == f.target && x.name == f.name) with
      | some old =>
          if old.hash != f.hash then
            IO.println s!"FAIL: stale/mismatched AST for {f.name} in {f.target}: proof-store {old.hash} != fresh {f.hash}"
            return 1
      | none =>
          IO.println s!"FAIL: function {f.name} in {f.target} has no proof-store hash"
          return 1
    if stored.functions.size != fnHashes.size then
      IO.println "FAIL: extra or duplicate proof-store entries"
      return 1
    for ctx in contexts do
      let some old := stored.contexts.find? (·.target == ctx.target)
        | IO.println s!"FAIL: missing translation unit hash for {ctx.target}"
          return 1
      if old.hash != ctx.hash then
        IO.println s!"FAIL: stale translation unit context for {ctx.target}: proof-store {old.hash} != fresh {ctx.hash}"
        return 1
    if stored.contexts.size != contexts.size then
      IO.println "FAIL: extra or duplicate translation unit hashes"
      return 1
  let fnNames := fnHashes.toList.map fun f =>
    let m := moduleNames[f.target]!
    s!"``VerifyBundle.{m}.{m}Src.fn_{f.name}"
  -- Build proofs + meta-audit (AxiomGate + coverage + forbid list)
  let mut ax : List String := ["import Lean", "import Klean.AxiomGate", "import EnvSpec.LinuxKernel", "import EnvSpec.Posix"]
  ax := ax ++ proofMods.map (fun st => s!"import {st}")
  ax := ax ++ [
    "open Lean",
    "#eval show CoreM Unit from do",
    "  let audit ← Klean.auditProofModules [" ++
      String.intercalate ", " (proofMods.map (fun st => "`" ++ st)) ++ "]",
    "  let fnNames : List Name := [" ++ String.intercalate ", " fnNames ++ "]",
    "  let uncovered := fnNames.filter fun f => !audit.used.contains f",
    "  if !uncovered.isEmpty then",
    "    throwError (\"COVERAGE FAIL (not referenced in any theorem type): \" ++ toString uncovered)",
    "  else",
    "    -- match unresolved externals against built-in EnvSpec packs",
    "    let packs : List (String × EnvSpec.Library) := [",
    "      (\"posix\", EnvSpec.Posix.lib), (\"linux-kernel\", EnvSpec.LinuxKernel.lib)]",
    "    let extNames : List String := [" ++ String.intercalate ", " (externals.toList.map (fun n => s!"\"{n}\"")) ++ "]",
    "    let ignore (n : String) : Bool :=",
    "      n.startsWith \"__compcert\" || n.startsWith \"__builtin\" || n == \"main\"",
    "    let mut matched : List String := []",
    "    let mut assumed : List String := []",
    "    for e in extNames do",
    "      if ignore e then continue",
    "      let hit := packs.any (fun (_, L) => (L.find? e).isSome)",
    "      if hit then matched := matched ++ [e] else assumed := assumed ++ [e]",
    "    IO.println s!\"envspec: {matched.length} matched, {assumed.length} assumed [{String.intercalate \", \" assumed}]\"",
    "    IO.FS.writeFile \"audit.md\" audit.summary"]
  -- Scan the same source files that Lake builds.
  let mut badText : List String := []
  for st in proofNames do
    let txt ← IO.FS.readFile (modToFilePath proofDir st "lean")
    for tok in Klean.scanForbidden txt do
      badText := s!"{st}: {tok}" :: badText
  if !badText.isEmpty then
    IO.println s!"META-AUDIT FAIL (forbidden constructs): {badText}"
    return 1
  IO.FS.writeFile (lakeDir / "MetaAudit.lean") (String.intercalate "\n" ax ++ "\n")
  let (pbc, pbo) ← sh lakeDir "lake build VerifyProofs"
  if pbc != 0 then
    IO.println s!"proof build failed:\n{pbo}"
    return 1
  auditSetup lakeDir proofNames
  let (pc, po) ← sh lakeDir "lake env lean --setup=MetaAudit.setup.json MetaAudit.lean"
  for ln in po.splitOn "\n" do
    if ln.startsWith "envspec:" then IO.println ln
  let auditPath := lakeDir / "audit.md"
  if pc != 0 || !(← auditPath.pathExists) then
    IO.println s!"proof build/meta-audit failed:\n{po}"
    return 1
  if writeStore then
    IO.FS.createDirAll storeDir
    writeHashes store ⟨fnHashes, contexts⟩
    IO.println s!"wrote proof-store hashes for {fnHashes.size} functions"
  IO.println s!"verify ok: {mods.length} targets, {fnHashes.size} functions, 100% covered"
  -- concise summary
  let audit ← IO.FS.readFile auditPath
  let mut summary := "# klean verify summary\n\n" ++ audit ++
    "\n| Target | Module | Fresh AST | Functions | Uncovered |\n|---|---|---|---|---|\n"
  for target in targets, m in mods do
    let count := (fnHashes.filter fun f => f.target == target).size
    summary := summary ++ s!"| {target} | VerifyBundle.{m} | fresh | {count} | 0 |\n"
  IO.FS.writeFile summaryPath summary
  return 0

end Klean.Verify
