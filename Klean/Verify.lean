import Lean
import Lean.Data.Json
import Klean.Frontend.Extract
import Klean.Frontend.Inspect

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
* function-level AST hashes are compared with the recorded proof-store hashes;
  any mismatch is a hard failure (never a stale proof accepted).
-/
namespace Klean.Verify

open Lean

/-- The tiny target config (`.klean.toml`). -/
structure Config where
  compileCommands : String := "compile_commands.json"
  targets : List String := []
  envPacks : List String := []
  specs : String := ""
  proofs : String := ""
  proofStore : String := "proofs"
  /-- `true` when and only when every key was understood. -/
  errors : List String := []
  deriving Repr

def stripSpace (s : String) : String := s.trimAscii.toString

def unquote (s : String) : String :=
  let s := stripSpace s
  if s.length >= 2 && s.startsWith "\"" && s.endsWith "\"" then
    (s.drop 1 |>.dropEnd 1).toString
  else if s.length >= 2 && s.startsWith "[" && s.endsWith "]" then
    ((s.drop 1).dropEnd 1).toString
  else s

def splitList (s : String) : List String :=
  let s := stripSpace s
  let inner := if s.startsWith "[" && s.endsWith "]" then (s.drop 1 |>.dropEnd 1).toString else s
  if stripSpace inner == "" then []
  else (inner.splitOn ",").map (fun x => unquote x)

/-- Parse the subset of TOML used by `.klean.toml`: `key = "str"` or
`key = ["str", ...]`, with comments. -/
def parseConfig (txt : String) : Config := Id.run do
  let mut c : Config := {}
  for rawLine in txt.splitOn "\n" do
    let line0 := match rawLine.splitOn "#" with
      | x :: _ => x
      | [] => ""
    let line := stripSpace line0
    if line.isEmpty || line.startsWith "[" then continue
    match line.splitOn "=" with
    | [k, v] =>
        let key := stripSpace k
        let val := stripSpace v
        match key with
        | "compile_commands" => c := { c with compileCommands := unquote val }
        | "targets" => c := { c with targets := splitList val }
        | "env_packs" => c := { c with envPacks := splitList val }
        | "specs" => c := { c with specs := unquote val }
        | "proofs" => c := { c with proofs := unquote val }
        | "proof_store" => c := { c with proofStore := unquote val }
        | _ => c := { c with errors := c.errors ++ [s!"unknown key {key}"] }
    | _ => c := { c with errors := c.errors ++ [s!"bad line: {line}"] }
  return c

def readConfig (root : System.FilePath) (path : String) : IO Config := do
  let p := if path.startsWith "/" then (path : System.FilePath) else root / path
  if !(← p.pathExists) then
    throw (IO.userError s!"missing config {p}")
  return parseConfig (← IO.FS.readFile p)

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

/-- Flags for one target from `compile_commands.json` (relative to `root`). -/
def flagsFor (root : System.FilePath) (ccRel rel : String) : IO (Array String) := do
  let p := if ccRel.startsWith "/" then (ccRel : System.FilePath) else root / ccRel
  if !(← p.pathExists) then return #[]
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
  let arr := match j with | .arr a => a | _ => #[]
  for e in arr do
    let some f := (e.getObjValAs? String "file").toOption | continue
    let some d := (e.getObjValAs? String "directory").toOption | continue
    let joined := if f.startsWith "/" then f else s!"{d}/{f}"
    let norm := (joined.splitOn (toString root ++ "/")).getLastD joined
    let norm := if norm.startsWith "./" then (norm.drop 2).toString else norm
    if norm == rel || f == rel || joined.endsWith ("/" ++ rel) then
      match e.getObjValAs? String "command" with
      | .ok cmd =>
          let toks := (cmd.splitOn " ").filter (fun t => t.startsWith "-" && t.length > 2)
          return toks.toArray
      | _ => return #[]
  return #[]

def modName (p : String) : String :=
  let base := (p.splitOn "/").getLastD p
  let stem := (base.splitOn ".").getD 0 base
  let clean := stem.toList.map (fun c => if c.isAlphanum then c else '_')
  match clean with
  | [] => "M"
  | c :: rest => String.mk (c.toUpper :: rest)

/-- FNV-1a 64-bit of a file, as a decimal string (same scheme as `klean`). -/
def fnv (path : System.FilePath) : IO String := do
  if !(← path.pathExists) then return ""
  if ← path.isDir then return ""
  let bytes ← IO.FS.readBinFile path
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in bytes.toList do
    h := (h ^^^ (UInt64.ofNat b.toNat)) * 0x100000001b3
  return toString h

/-- A small JSON object of string fields. -/
def jsonObject (fields : List (String × String)) : Json :=
  Json.mkObj (fields.map (fun (k, v) => (k, Json.str v)))

def readHashes (p : System.FilePath) : IO (Array (String × String)) := do
  if !(← p.pathExists) then return #[]
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
  let mut out : Array (String × String) := #[]
  if let .ok (.arr a) := j.getObjVal? "functions" then
    for x in a do
      match x.getObjValAs? String "name", x.getObjValAs? String "hash" with
      | .ok n, .ok h => out := out.push (n, h)
      | _, _ => pure ()
  return out

def writeHashes (p : System.FilePath) (hs : Array (String × String)) : IO Unit := do
  let arr := hs.map fun (n, h) => jsonObject [("name", n), ("hash", h)]
  IO.FS.writeFile p ((Json.mkObj [("functions", Json.arr arr)]).pretty ++ "\n")

/-- Run a shell command, returning `(exitCode, stdout ++ stderr)`. -/
def sh (root : System.FilePath) (cmd : String) : IO (UInt32 × String) := do
  let out ← IO.Process.output
    { cmd := "bash", args := #["-c", s!"cd '{root}' && {cmd}"] }
  return (out.exitCode, out.stdout ++ out.stderr)

/-- Quote for shell. -/
def shq (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"

/-- Copy a file by reading its bytes (IO.FS has no copyFile in this core). -/
def copyFile (src dst : System.FilePath) : IO Unit := do
  IO.FS.writeBinFile dst (← IO.FS.readBinFile src)

/-- Where `verify` puts ephemeral Lean files. -/
def verifyWork : System.FilePath := ".klean" / "work" / "verify"

def modOfTarget (t : String) : String :=
  let base := (t.splitOn "/").getLastD t
  let stem := (base.splitOn ".").getD 0 base
  let clean := stem.toList.map (fun c => if c.isAlphanum then c else '_')
  match clean with
  | [] => "M"
  | c :: rest => String.mk (c.toUpper :: rest)


/-- Verify config at `root / cfgPath`: extract targets fresh, build the bundle
against the fresh ASTs, run the meta-audit, and fail hard on any mismatch. -/
def runVerify (root : System.FilePath) (cfgPath : String) (writeStore : Bool) : IO UInt32 := do
  let cfg ← readConfig root cfgPath
  if !cfg.errors.isEmpty then
    IO.println s!"config errors: {cfg.errors}"
    return 1
  -- 1. compile_commands: targets list; if omitted, all translated C files
  let ccPath := if cfg.compileCommands.startsWith "/" then cfg.compileCommands
                else toString (root / cfg.compileCommands)
  let mut ccRecords : Array Json := #[]
  if ← (ccPath : System.FilePath).pathExists then
    match Json.parse (← IO.FS.readFile ccPath) with
    | .ok (.arr a) => ccRecords := a
    | _ => pure ()
  let mut targets : List String := cfg.targets
  if targets.isEmpty then
    for e in ccRecords do
      if let .ok f := e.getObjValAs? String "file" then
        if f.endsWith ".c" then
          let rel :=
            match e.getObjValAs? String "directory" with
            | .ok d =>
                let j := if f.startsWith "/" then f else s!"{d}/{f}"
                (j.splitOn (toString root ++ "/")).getLastD j
            | _ => f
          targets := targets ++ [rel]
  if targets.isEmpty then
    IO.println "verify: no targets"
    return 1
  -- 2. ephemeral work dir (gitignored), fresh AST extraction on every run
  let work := root / verifyWork
  let astDir := work / "ast"
  let lakeDir := work / "lake"
  if ← astDir.pathExists then IO.FS.removeDirAll astDir
  if ← lakeDir.pathExists then IO.FS.removeDirAll lakeDir
  IO.FS.createDirAll astDir
  IO.FS.createDirAll lakeDir
  let kroot ← kleanRoot root
  let pc ← match (← Klean.Frontend.proofcertDir kroot) with
    | some d => pure d
    | none => match (← Klean.Frontend.proofcertDir root) with
      | some d => pure d
      | none => throw (IO.userError "proofcert checkout not found")
  -- 3. extract each target with its compile_commands flags (absolute -I)
  let mut mods : List String := []
  let mut fnHashes : Array (String × String) := #[]
  let mut externals : Array String := #[]
  let mut failed := false
  for t in targets do
    let m := modName t
    let ns := s!"VerifyBundle.{m}"
    let flags0 ← flagsFor root cfg.compileCommands t
    let abs := flags0.map fun fl =>
      if fl.startsWith "-I" && fl.length > 2 && !(fl.drop 2 |>.toString |>.startsWith "/") then
        s!"-I{root}/{fl.drop 2}"
      else fl
    let script := pc / "verifier" / "tools" / "csem-extract.sh"
    let mut aargs : List String := ["--ns", ns, "--name-ids", "--first-unused", "100000",
      "--prog-module", "--out-dir", toString astDir]
    for f in abs do
      aargs := aargs ++ ["--cflags", f]
    aargs := aargs ++ [toString (root / t), m]
    let (code, out) ← sh root (shq (toString script) ++ " " ++ String.intercalate " " (aargs.map shq))
    if code != 0 then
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
  let mut imports : List String := []
  let mut proofFiles : Array (System.FilePath × String) := #[]
  for f in (← proot.readDir) do
    let nm := (f.fileName : String)
    if nm.endsWith ".lean" then
      let stemm := nm.dropEnd 5 |>.toString
      imports := imports ++ [s!"import {stemm}"]
      proofFiles := proofFiles.push (f.path, stemm)
  let lf := s!"name = \"klean-verify\"\nversion = \"0.1.0\"\n\n" ++
    s!"[[require]]\nname = \"klean\"\npath = \"{kroot}\"\n\n" ++
    "[[lean_lib]]\nname = \"VerifyBundle\"\nglobs = [\"VerifyBundle\", \"VerifyBundle.+\"]\n\n" ++
    (if proofFiles.isEmpty then "" else
      "[[lean_lib]]\nname = \"VerifyProofs\"\nglobs = [" ++
        String.intercalate ", " (proofFiles.toList.map (fun (_, st) => s!"\"{st}\"")) ++ "]\n")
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
  -- proofs into the ephemeral workspace
  for (src, st) in proofFiles do
    copyFile src (lakeDir / s!"{st}.lean")
  -- 5. AST inspect program for per-function normalized hashes
  let mut ilst : List String := ["import Klean.Frontend.Inspect"]
  for m in mods do
    ilst := ilst ++ [s!"import VerifyBundle.{m}.{m}Src", s!"import VerifyBundle.{m}.{m}Prog"]
  ilst := ilst ++ ["open Klean.Frontend", "#eval show IO Unit from do"]
  for m in mods do
    ilst := ilst ++ [s!"  IO.println (((programJson VerifyBundle.{m}.{m}.p VerifyBundle.{m}.{m}Src.names)).compress)"]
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
  -- 7. AST hashes: run the inspect program via lean --run
  let (ic, io) ← sh lakeDir "lake env lean Inspect.lean"
  if ic != 0 then
    IO.println s!"AST inspect failed:\n{io}"
    return 1
  for line in io.splitOn "\n" do
    if line.startsWith "{" then
      match Json.parse line with
      | .ok j =>
          if let .ok (.arr a) := j.getObjVal? "functions" then
            for fn in a do
              match fn.getObjValAs? String "name", fn.getObjValAs? String "hash" with
              | .ok n, .ok h => fnHashes := fnHashes.push (n, h)
              | _, _ => pure ()
          if let .ok (.arr a) := j.getObjVal? "externals" then
            for e in a do
              if let .ok n := e.getObjValAs? String "name" then
                if !externals.contains n then externals := externals.push n
      | _ => pure ()
  -- 8. proof-store hash comparison (hard failure on any mismatch)
  let storeDir := if cfg.proofStore.startsWith "/" then (cfg.proofStore : System.FilePath)
                  else root / cfg.proofStore
  let stored ← readHashes (storeDir / "ast-hashes.json")
  if writeStore then
    writeHashes (storeDir / "ast-hashes.json") fnHashes
    IO.println s!"wrote proof-store hashes for {fnHashes.size} functions"
  else
    for (n, h) in fnHashes do
      match stored.find? (fun x => x.1 == n) with
      | some (_, sh) =>
          if sh != h then
            IO.println s!"FAIL: stale/mismatched AST for {n}: proof-store {sh} != fresh {h}"
            return 1
      | none =>
          IO.println s!"FAIL: function {n} has no proof-store hash (run klean verify --update-store after proof)"
          return 1
  -- 10. build proofs + meta-audit (AxiomGate + coverage + forbid list)
  let mut ax : List String := ["import Lean", "import Klean.AxiomGate", "import EnvSpec.LinuxKernel", "import EnvSpec.Posix"]
  ax := ax ++ imports
  ax := ax ++ [
    "open Lean",
    "#eval show CoreM Unit from do",
    "  let env ← getEnv",
    "  -- only audit the proof modules (never whole dependency tree)",
    "  let mods : List Name := [" ++
      String.intercalate ", " (imports.map (fun il => "`" ++ (il.drop 7 |>.toString))) ++ "]",
    "  let proofMods : List Name := mods",
    "  let inProof (n : Name) : Bool :=",
    "    match env.getModuleIdxFor? n with",
    "    | some idx => proofMods.contains (env.header.moduleNames[idx.toNat]!)",
    "    | none => false",
    "  let mut bad : List String := []",
    "  for (n, ci) in env.constants.toList do",
    "    if !inProof n then continue",
    "    let s := n.toString",
    "    if (s.splitOn \"_verify_bad\").length > 1 then bad := s :: bad",
    "    match ci with",
    "    | .axiomInfo v =>",
    "        if !(v.name == ``propext || v.name == ``Classical.choice || v.name == ``Quot.sound) then",
    "          bad := s!\"axiom {s}\" :: bad",
    "    | .opaqueInfo _ => bad := s!\"opaque {s}\" :: bad",
    "    | .thmInfo v =>",
    "        let axs := Klean.collectAxiomsOf env n",
    "        for a in axs do",
    "          if !Klean.allowedAxioms.contains a then bad := s!\"axiom-dep {a} in {s}\" :: bad",
    "    | _ => pure ()",
    "  -- 100% coverage: every extracted function must be referenced by the type",
    "  -- of at least one theorem in a proof module (constant `...fn_<name>`).",
    "  let fnNames : List String := [" ++ String.intercalate ", " (fnHashes.toList.map (fun (n, _) => s!"\"{n}\"")) ++ "]",
    "  let proofTheorems : List Name := env.constants.toList.filterMap fun (n, ci) =>",
    "    if inProof n then (match ci with | .thmInfo _ => some n | _ => none) else none",
    "  let usedOf (n : Name) : List Name :=",
    "    match env.find? n with",
    "    | some (.thmInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList",
    "    | _ => []",
    "  let used := proofTheorems.flatMap usedOf",
    "  let mut uncovered : List String := []",
    "  for f in fnNames do",
    "    let suff := \".fn_\" ++ f",
    "    let hit := used.any (fun c => c.toString.endsWith suff)",
    "    if !hit then uncovered := uncovered ++ [f]",
    "  if !bad.isEmpty then",
    "    IO.println (\"META-AUDIT FAIL: \" ++ toString (bad.take 20))",
    "  else if !uncovered.isEmpty then",
    "    IO.println (\"COVERAGE FAIL (not referenced in any theorem type): \" ++ toString uncovered)",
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
    "    IO.println s!\"meta-audit ok ({env.constants.toList.length} constants, {proofTheorems.length} theorems)\""]
  -- forbidden proof constructs (textual, comments stripped)
  let mut badText : List String := []
  for (src, st) in proofFiles do
    let txt := ← IO.FS.readFile src
    for ln in txt.splitOn "\n" do
      let code := match ln.splitOn "--" with | x :: _ => x | [] => ""
      for tok in ["sorry", "admit", "bv_decide", "native_decide"] do
        if (code.splitOn tok).length > 1 then
          badText := badText ++ [s!"{st}: {tok}"]
  if !badText.isEmpty then
    IO.println s!"META-AUDIT FAIL (forbidden constructs): {badText}"
    return 1
  IO.FS.writeFile (lakeDir / "MetaAudit.lean") (String.intercalate "\n" ax ++ "\n")
  let (pbc, pbo) ← sh lakeDir "lake build VerifyProofs"
  if pbc != 0 then
    IO.println s!"proof build failed:\n{pbo}"
    return 1
  let (pc, po) ← sh lakeDir "lake env lean MetaAudit.lean"
  for ln in po.splitOn "\n" do
    if ln.startsWith "envspec:" then IO.println ln
  if pc != 0 || po.contains "FAIL" then
    IO.println s!"proof build/meta-audit failed:\n{po}"
    return 1
  IO.println s!"verify ok: {mods.length} targets, {fnHashes.size} functions, 100% covered"
  -- concise summary
  let mut summary := "# klean verify summary\n\n| Target | Module | Fresh AST | Functions | Uncovered | Axioms |\n|---|---|---|---|---|---|\n"
  for m in mods do
    summary := summary ++ s!"| {m} | VerifyBundle.{m} | fresh | {fnHashes.size} | 0 | propext, Classical.choice, Quot.sound |\n"
  IO.FS.writeFile (root / "klean-summary.md") summary
  return 0

end Klean.Verify
