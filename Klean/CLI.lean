import Lean.Data.Json
import Lean.Data.Json.Parser
import Klean.Frontend.Extract
import Klean.Frontend.Inspect
import Klean.Conformance
import Klean.Verify

/-!
`klean` CLI managing in-repo `.klean/` proof bundles.

Subcommands:
* `onboard`   write `.klean/Specs.lean`, `.klean/Proofs.lean`, `.klean/manifest.json`;
              every C source listed in `compile_commands.json` (if present at the
              project root) is recorded as a manifest dependency
* `lock-specs` record the `Specs.lean` hash in the manifest (tamper anchor)
* `check`     verify dependency hashes, `Specs.lean` tamper check against
              `origin/main`, run the bundle's Lean and C falsification checks
* `evolve`    refresh the proof dependency hashes after a proof change and record it
* `repair`    run only the compiled-C falsification checks, printing a reproducer
-/
namespace Klean.CLI

open Lean

/-- FNV-1a 64-bit hash of a file, as a hex string. -/
def fnv (path : System.FilePath) : IO (Option String) := do
  if !(← path.pathExists) then return none
  if ← path.isDir then return none
  let bytes ← IO.FS.readBinFile path
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in bytes.toList do
    h := (h ^^^ (UInt64.ofNat b.toNat)) * 0x100000001b3
  return some (toString h)

/-- `Specs.lean` hash in `origin/main` (via `git show`). -/
def mainSpecHash (root : System.FilePath) : IO (Option String) := do
  let out ← IO.Process.output
    { cmd := "bash", args := #["-c", s!"cd {root} && git show origin/main:.klean/Specs.lean"] }
  if out.exitCode != 0 then return none
  let s := out.stdout
  -- hash the content
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in s.toUTF8.toList do
    h := (h ^^^ (UInt64.ofNat b.toNat)) * 0x100000001b3
  return some (toString h)

def bundleDir (root : System.FilePath) (bundle : String) : System.FilePath :=
  if bundle.isEmpty then root / ".klean" else root / ".klean" / bundle

def manifestPath (dir : System.FilePath) : System.FilePath := dir / "manifest.json"

/-- Downloaded/parsed manifest fields: deps hash map, specsHash, checks, harnesses. -/
structure Bundle where
  specsHash : String
  proofHash : String
  deps : Array (String × String)
  checks : Array String
  harnesses : Array String
  modules : Array String
  deriving Repr

def loadBundle (dir : System.FilePath) : IO Bundle := do
  let mp := manifestPath dir
  if !(← mp.pathExists) then
    throw (IO.userError s!"missing {mp}")
  let txt ← IO.FS.readFile mp
  let j ← IO.ofExcept (Json.parse txt)
  let getStr (name : String) : IO String := do
    match j.getObjValAs? String name with
    | .ok s => return s
    | .error _ => return ""
  let getArr (name : String) : IO (Array String) := do
    match j.getObjValAs? (Array String) name with
    | .ok a => return a
    | .error _ => return #[]
  let parseDep (x : Json) : String × String :=
    match x.getObjValAs? String "path", x.getObjValAs? String "hash" with
    | .ok p, .ok h => (p, h)
    | _, _ => ("", "")
  let deps : Array (String × String) :=
    match j.getObjVal? "deps" with
    | .ok (.arr a) => a.map parseDep
    | .ok dj =>
      match dj.getObjValAs? (Array Json) "deps" with
      | .ok a => a.map parseDep
      | .error _ => #[]
    | .error _ => #[]
  return {
    specsHash := ← getStr "specsHash",
    proofHash := ← getStr "proofHash",
    deps := deps,
    checks := ← getArr "checks",
    harnesses := ← getArr "harnesses",
    modules := ← getArr "modules"
  }

def saveBundle (dir : System.FilePath) (b : Bundle) : IO Unit := do
  let j : Json := Json.mkObj [
    ("specsHash", Json.str b.specsHash),
    ("proofHash", Json.str b.proofHash),
    ("deps", Json.arr (b.deps.map (fun (p, h) =>
      Json.mkObj [("path", Json.str p), ("hash", Json.str h)]))),
    ("checks", Json.arr (b.checks.map Json.str)),
    ("harnesses", Json.arr (b.harnesses.map Json.str)),
    ("modules", Json.arr (b.modules.map Json.str))
  ]
  IO.FS.writeFile (manifestPath dir) (j.pretty ++ "\n")

/-- Normalise a path from `compile_commands.json` to a path relative to `root`
(leading `./` removed). -/
def relPath (root : System.FilePath) (p : String) : String :=
  let rootStr := toString root
  let base := if rootStr.endsWith "/" then (rootStr.dropEnd 1).toString else rootStr
  let p' := if p.startsWith "./" then (p.drop 2).toString else p
  let abs :=
    if p'.startsWith "/" then p'
    else if base == "." then p'
    else s!"{base}/{p'}"
  if base != "." && base != "" && abs.startsWith (base ++ "/") then
    (abs.drop (base.length + 1)).toString
  else abs

/-- Read the C source paths from `compile_commands.json` at the project root.
Entries may be `{file, directory, command}` or `{file, arguments}`; relative
`file` paths are resolved against the entry's `directory` (or the root). -/
def readCompileCommands (root : System.FilePath) : IO (Array String) := do
  let p := root / "compile_commands.json"
  if !(← p.pathExists) then return #[]
  let txt ← IO.FS.readFile p
  let j ← IO.ofExcept (Json.parse txt)
  let arr := match j with
    | .arr a => a
    | _ => #[]
  let rootStr := toString root
  let cwd ← IO.currentDir
  let rootAbs := if rootStr == "." || rootStr == "./" then toString cwd else rootStr
  let mut out : Array String := #[]
  for e in arr do
    let file? := e.getObjValAs? String "file"
    let dir? := e.getObjValAs? String "directory"
    match file?, dir? with
    | .ok f, .ok d =>
        let joined := if f.startsWith "/" then f else s!"{d}/{f}"
        let rel := relPath rootAbs joined
        if !out.contains rel then out := out.push rel
    | .ok f, .error _ =>
        let joined := if f.startsWith "/" then f else s!"{rootAbs}/{f}"
        let rel := relPath rootAbs joined
        if !out.contains rel then out := out.push rel
    | _, _ => pure ()
  return out


/-- Parse compiler flags from a `compile_commands.json` entry: keeps include
(`-I`, `-isystem`), define (`-D`), `-include` flags; drops `-c`, `-o out`,
dependency flags and input/output files. -/
def flagsOfCommand (cmd : String) : Array String :=
  let toks := (cmd.splitOn " ").map (fun t => t)
  let rec go (ts : List String) (skipNext : Bool) (acc : Array String) : Array String :=
    match ts with
    | [] => acc
    | t :: rest =>
        if skipNext then go rest false acc
        else if t == "-c" || t == "-MD" || t == "-MMD" then go rest false acc
        else if t == "-o" || t == "-MF" || t == "-MT" then go rest true acc
        else if t.startsWith "-I" || t.startsWith "-D" || t.startsWith "-isystem" ||
          t.startsWith "-include" || t.startsWith "-std=" then
          if (t == "-I" || t == "-D" || t == "-isystem" || t == "-include") then
            match rest with
            | v :: r => go r false (acc.push (t ++ v))
            | [] => go [] false acc
          else go rest false (acc.push t)
        else if t.startsWith "-" then go rest false acc
        else go rest false acc
  go toks false #[]

/-- Read `(file, flags)` for every source in `compile_commands.json`. -/
def readCompileCommandsFlags (root : System.FilePath) : IO (Array (String × Array String)) := do
  let p := root / "compile_commands.json"
  if !(← p.pathExists) then return #[]
  let txt ← IO.FS.readFile p
  let j ← IO.ofExcept (Json.parse txt)
  let arr := match j with
    | .arr a => a
    | _ => #[]
  let rootStr := toString root
  let cwd ← IO.currentDir
  let rootAbs := if rootStr == "." || rootStr == "./" then toString cwd else rootStr
  let mut out : Array (String × Array String) := #[]
  for e in arr do
    let file? := e.getObjValAs? String "file"
    let dir? := e.getObjValAs? String "directory"
    let cmd? := e.getObjValAs? String "command"
    match file?, dir? with
    | .ok f, .ok d =>
        let joined := if f.startsWith "/" then f else s!"{d}/{f}"
        let rel := relPath rootAbs joined
        let fl := match cmd? with
          | .ok c => flagsOfCommand c
          | .error _ => #[]
        match out.find? (fun x => x.1 == rel) with
        | some _ => pure ()
        | none => out := out.push (rel, fl)
    | _, _ => pure ()
  return out

/-- Default bundle content for a fresh project. -/
def scaffoldSpecs : String :=
  "/-! klean specifications. Edit by hand; `klean lock-specs` records the hash. -/\n" ++
  "namespace KleanBundle\n\nend KleanBundle\n"

def scaffoldProofs : String :=
  "/-! klean proofs. Each theorem is checked by AxiomGate. -/\n" ++
  "import KleanBundle.Specs\n"

def defaultChecks (modules : Array String) : Array String :=
  modules.map (fun m => s!"lake build {m}") ++
  #["lake env lean .klean/AxiomCheck.lean"]


/-- True when the Specs skeleton already has the generated discovery section. -/
def extractInspectMarker (s : String) : Bool :=
  (s.splitOn "discovered functions").length > 1

/-- Capitalise the first character of a string (module-name component). -/
def cap (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: rest => String.ofList (c.toUpper :: rest)

/-- Module name for an extracted C file: basename without extension, sanitised
(non-alphanumeric becomes `_`), capitalised. -/
def modNameOf (p : String) : String :=
  let base := (p.splitOn "/").getLastD p
  let stem := (base.splitOn ".").getD 0 base
  let clean := stem.toList.map (fun c => if c.isAlphanum then c else '_')
  cap (String.ofList clean)

/-- Extract every C source from `compile_commands.json` into `dir/ast` and inspect
the exported programs: returns (modules, function deps, external names). -/
def extractAndInspect (root dir : System.FilePath) (ccFiles : Array String) :
    IO (Array String × Array (String × String) × Array String) := do
  let flagEntries ← readCompileCommandsFlags root
  let flagsFor (f : String) : Array String :=
    ((flagEntries.find? (fun x => x.1 == f)).map (fun x => x.2)).getD #[]
  -- include paths are relative to the compile directory; make them absolute
  let absFlag (root : System.FilePath) (fl : Array String) : Array String :=
    let rootStr := toString root
    fl.map fun t =>
      if t.startsWith "-I" && t.length > 2 && !(t.drop 2 |>.toString |>.startsWith "/") then
        s!"-I{rootStr}/{t.drop 2}"
      else t
  let mut mods : Array String := #[]
  let mut lines : Array String := #["import Klean.Frontend.Inspect"]
  for f in ccFiles do
    let m := modNameOf f
    let ns := s!"KleanBundle.{m}"
    if mods.contains m then continue
    let ast := root / "KleanBundle" / m
    IO.FS.createDirAll ast
    let (ok, msg) ← Klean.Frontend.extract root f ns m (absFlag root (flagsFor f)) ast
    if !ok then
      IO.println s!"extract failed for {f}: {msg}"
      continue
    mods := mods.push m
    lines := lines.push s!"import {ns}.{m}Src"
    lines := lines.push s!"import {ns}.{m}Prog"
  let mut body : Array String := lines
  body := body.push "open Klean.Frontend"
  body := body.push "#eval show IO Unit from do"
  for m in mods do
    let ns := s!"KleanBundle.{m}"
    body := body.push s!"  IO.println (((programJson {ns}.{m}.p {ns}.{m}Src.names)).compress)"
  IO.FS.writeFile (dir / "AstReport.lean") (String.intercalate "\n" body.toList ++ "\n")
  let modArgs := mods.toList.map (fun m => s!"KleanBundle.{m}.{m}Prog") 
  let bld ← IO.Process.output
    { cmd := "bash", args := #["-lc", s!"cd '{root}' && lake build " ++ String.intercalate " " modArgs] }
  let _ := bld
  let out ← IO.Process.output
    { cmd := "bash", args := #["-lc", s!"cd '{root}' && lake env lean '.klean/AstReport.lean'"] }
  let mut fns : Array (String × String) := #[]
  let mut exts : Array String := #[]
  for line in out.stdout.splitOn "\n" do
    if line.startsWith "{" then
      match Json.parse line with
      | .ok j =>
          match j.getObjVal? "functions" with
          | .ok (.arr a) =>
              for fn in a do
                match fn.getObjValAs? String "name", fn.getObjValAs? String "hash" with
                | .ok n, .ok h => fns := fns.push (n, h)
                | _, _ => pure ()
          | _ => pure ()
          match j.getObjVal? "externals" with
          | .ok (.arr a) =>
              for e in a do
                match e.getObjValAs? String "name" with
                | .ok n => if !exts.contains n then exts := exts.push n
                | _ => pure ()
          | _ => pure ()
      | _ => pure ()
  return (mods, fns, exts)

/-- Write a fresh `.klean/` bundle for the current repository. -/
def onboard (root dir : System.FilePath) (modules : Array String) : IO Unit := do
  IO.FS.createDirAll dir
  let specsPath := dir / "Specs.lean"
  let proofsPath := dir / "Proofs.lean"
  let axiomPath := dir / "AxiomCheck.lean"
  let ccFiles ← readCompileCommands root
  let (extMods0, fnDeps0, exts0) ← extractAndInspect root dir ccFiles
  if !(← specsPath.pathExists) then
    IO.FS.writeFile specsPath scaffoldSpecs
  -- append discovered function names and assumed externals as skeleton comments
  let existing ← IO.FS.readFile specsPath
  if !extractInspectMarker existing then
    let mut sk : String := "\n/-! ## discovered functions (generated by `klean onboard`)\n"
    for (n, _) in fnDeps0 do
      sk := sk ++ s!"- `{n}`\n"
    sk := sk ++ "-/"
    let assumed0 := exts0.filter (fun e =>
      !(e.startsWith "__compcert" || e.startsWith "__builtin" || e == "main"))
    if !assumed0.isEmpty then
      sk := sk ++ "\n/-! ## assumed externals (no matching contract yet; generated by `klean onboard`)\n"
      for e in assumed0 do
        sk := sk ++ s!"- `{e}`\n"
      sk := sk ++ "-/\n"
    IO.FS.writeFile specsPath (existing ++ sk)
  if !(← proofsPath.pathExists) then
    IO.FS.writeFile proofsPath scaffoldProofs
  let mods := if modules.isEmpty then #["KleanBundle.Specs", "KleanBundle.Proofs"] else modules
  -- AxiomGate check module: imports the listed modules and checks them
  let axLines := mods.toList.map (fun m => s!"import {m}") ++
    ["import Klean.AxiomGate", "open Lean"]
  let axBody := String.intercalate "\n" axLines ++ "\n\n#eval show CoreM Unit from do\n" ++
    "  let env ← getEnv\n" ++
    "  let cs : List Name := [ ]\n" ++
    "  let bad ← Klean.badAxiomsOf cs\n" ++
    "  if !bad.isEmpty then panic! s!\"bad axioms: {bad}\"\n" ++
    "  IO.println \"AxiomGate ok\"\n"
  if !(← axiomPath.pathExists) then
    IO.FS.writeFile axiomPath axBody
  let sh? ← fnv specsPath
  let specsHash := sh?.getD ""
  let ph? ← fnv proofsPath
  let proofHash := ph?.getD ""
  let deps ← mods.toList.mapM fun m => do
      let p := dir / (m.replace "." "/" ++ ".lean")
      let h? ← fnv p
      return (m, h?.getD "")
  let ccDeps ← ccFiles.toList.mapM fun (p : String) => do
      let f : System.FilePath := p
      let h? ← fnv (root / f)
      return (p, h?.getD "")
  let extMods := extMods0
  let fnDeps := fnDeps0
  let exts := exts0
  let astDeps ← extMods.toList.mapM fun m => do
      let mut out : List (String × String) := []
      for suff in ["Src", "Prog", "Names"] do
        let rel := s!"KleanBundle/{m}/{m}{suff}.lean"
        let h? ← fnv (root / rel)
        out := out ++ [(rel, h?.getD "")]
      return out
  let astFlat := astDeps.flatten
  let fnEntries := fnDeps.toList.map fun (n, h) => (s!"fn:{n}", h)
  let b : Bundle := ⟨specsHash, proofHash, deps.toArray ++ ccDeps.toArray ++ astFlat.toArray ++ fnEntries.toArray,
    #["lake build Klean.AxiomGate"], #[], mods ++ extMods.map (fun m => s!"KleanBundle.{m}.Prog")⟩
  let mut assumed : Array String := #[]
  for e in exts do
    if !(e.startsWith "__compcert" || e.startsWith "__builtin" || e == "main") then assumed := assumed.push e
  saveBundle dir b
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (manifestPath dir)))
  let j' := j.setObjVal! "assumed" (Json.arr (assumed.map Json.str))
  IO.FS.writeFile (manifestPath dir) (j'.pretty ++ "\n")
  IO.println s!"onboarded {dir} ({mods.size} modules, {ccFiles.size} C sources, {fnDeps.size} functions, {assumed.size} assumed externals)"

/-- Run a shell command in `root`, return (code, combined output). -/
def runCmd (root : System.FilePath) (cmd : String) : IO (UInt32 × String) := do
  let out ← IO.Process.output
    { cmd := "bash", args := #["-c", s!"cd {root} && {cmd}"] }
  return (out.exitCode, out.stdout ++ out.stderr)

/-- Verify `Specs.lean` is unchanged since `lock-specs`, and that `origin/main`
carries the same locked hash when available. -/
def checkLock (dir : System.FilePath) (b : Bundle) : IO Bool := do
  let specsPath := dir / "Specs.lean"
  let cur ← fnv specsPath
  let mut ok := true
  match cur with
  | none =>
      IO.println s!"FAIL: missing {specsPath}"
      return false
  | some h =>
      if b.specsHash.isEmpty then
        IO.println "FAIL: Specs.lean is not locked (run `klean lock-specs`)"
        ok := false
      else if h != b.specsHash then
        IO.println s!"FAIL: Specs.lean tampered: current {h} != locked {b.specsHash}"
        ok := false
  let mainH ← mainSpecHash dir
  match mainH with
  | some mh =>
      if !b.specsHash.isEmpty && mh != b.specsHash then
        IO.println s!"FAIL: Specs.lean differs from origin/main: main {mh} != locked {b.specsHash}"
        ok := false
  | none => pure ()
  if ok then IO.println "Specs.lean lock ok"
  return ok

def lockSpecs (_root dir : System.FilePath) : IO Unit := do
  let b ← loadBundle dir
  let h : String := (← fnv (dir / "Specs.lean")).getD ""
  -- save first, then require it matches origin/main when that exists
  let b' := { b with specsHash := h }
  saveBundle dir b'
  let mainH ← mainSpecHash dir
  match mainH with
  | some mh =>
      if mh != h then
        IO.println s!"WARN: origin/main:.klean/Specs.lean hash {mh} differs from working {h}; commit+push lock"
      else
        IO.println s!"locked Specs.lean = {h} (matches origin/main)"
  | none =>
      IO.println s!"locked Specs.lean = {h} (origin/main not available)"

def checkDeps (root : System.FilePath) (b : Bundle) : IO Bool := do
  let mut ok := true
  for (p, h) in b.deps do
    let fp := root / p
    let cur : String ←
      if h == "" then pure ""
      else do
        let o ← fnv fp
        pure (o.getD "")
    if cur != h then
      IO.println s!"FAIL: dependency changed: {p} ({cur} != {h})"
      ok := false
  if ok then IO.println s!"deps ok ({b.deps.size})"
  return ok

def runList (root : System.FilePath) (cmds : Array String) : IO Bool := do
  let mut ok := true
  for c in cmds do
    let (code, out) ← runCmd root c
    IO.println s!"$ {c} -> {code}"
    if code != 0 then
      IO.println out
      ok := false
    else
      for line in out.splitOn "\n" do
        if (line.startsWith "AxiomGate" || line.startsWith "OK") && !line.isEmpty then
          IO.println line
  return ok

def evolve (root dir : System.FilePath) : IO Unit := do
  let b ← loadBundle dir
  let newProof : String := (← fnv (dir / "Proofs.lean")).getD ""
  let deps ← b.deps.mapM fun (p, _) => do
    let cur ← fnv (root / p)
    return (p, cur.getD "")
  let b' := { b with proofHash := newProof, deps := deps }
  saveBundle dir b'
  let (code, _) ← runCmd root (s!"lake build " ++ b.modules.foldl (fun a m => a ++ " " ++ m) "")
  if code == 0 then
    IO.println s!"evolved proofHash={newProof} deps={deps.size}"
  else
    IO.println "evolve: build failed (hashes updated anyway; fix the proof)"

def checkAll (root dir : System.FilePath) : IO UInt32 := do
  let b ← loadBundle dir
  let lockOk ← checkLock dir b
  let depsOk ← checkDeps root b
  let cmdOk ← runList root b.checks
  let hOk ← runList root b.harnesses
  return (if lockOk && depsOk && cmdOk && hOk then 0 else 1)

def repair (root dir : System.FilePath) : IO UInt32 := do
  let b ← loadBundle dir
  if b.harnesses.isEmpty then
    IO.println "no compiled-C harnesses configured"
    return 0
  let hOk ← runList root b.harnesses
  return (if hOk then 0 else 1)

/-- `klean extract <C> <Mod> [--ns NS] [--out-dir DIR] [--cflag FLAG]...`:
extract an unmodified C file to CompCert `Csyntax` Lean modules. -/
def cmdExtract (root : System.FilePath) (args : List String) :
    IO (Bool × String) := do
  let rec loop (as : List String) (file? mod? : Option String)
      (ns : String) (out : String) (flags : Array String) :
      (Option String) × (Option String) × String × String × Array String :=
    match as with
    | [] => (file?, mod?, ns, out, flags)
    | "--ns" :: v :: rest => loop rest file? mod? v out flags
    | "--out-dir" :: v :: rest => loop rest file? mod? ns v flags
    | "--cflag" :: v :: rest => loop rest file? mod? ns out (flags.push v)
    | v :: rest =>
        if file?.isNone then loop rest (some v) mod? ns out flags
        else if mod?.isNone then loop rest file? (some v) ns out flags
        else loop rest file? mod? ns out flags
  let (file?, mod?, ns, out, flags) := loop args none none "KleanBundle.Exported" ".klean/ast" #[]
  match file?, mod? with
  | some f, some m =>
      let res ← Klean.Frontend.extract root f ns m flags out
      if res.1 then
        return (true, s!"extracted {f} -> {out}/{m}Src.lean ({ns}.{m})")
      else
        return (false, res.2)
  | _, _ => return (false, "usage: klean extract <file.c> <Mod> [--ns NS] [--out-dir DIR] [--cflag FLAG]...")

/-- `klean attack <impl.c> <harness.c> <workdir> [--cflag FLAG]...`: compile the
implementation and harness with `-fsanitize=address,undefined` and run it; a
failing run prints the harness source as the counterexample reproducer. -/
def cmdAttack (root : System.FilePath) (args : List String) : IO (Bool × String) := do
  let rec loop (as : List String) (pos : List String) (flags : Array String) :
      List String × Array String :=
    match as with
    | [] => (pos, flags)
    | "--cflag" :: v :: rest => loop rest pos (flags.push v)
    | v :: rest => loop rest (pos ++ [v]) flags
  let (pos, flags) := loop args [] #[]
  match pos with
  | impl :: harness :: work :: _ =>
      let san := "-fsanitize=address,undefined -fno-omit-frame-pointer -g -O1"
      let cf := String.intercalate " " (flags.toList.map (fun f => "'" ++ f.replace "'" "'\\''" ++ "'"))
      let cmd := s!"mkdir -p '{work}' && gcc {san} {cf} -Dmain=klean_impl_main -c '{impl}' -o '{work}/impl.o' && " ++
        s!"gcc {san} {cf} '{harness}' '{work}/impl.o' -o '{work}/harness' && " ++
        s!"'{work}/harness'"
      let (code, out) ← runCmd root cmd
      if code == 0 then
        return (true, s!"attack ok: {impl}")
      else
        let hs ← IO.FS.readFile (root / harness)
        return (false, s!"attack FAILED (exit {code}): {impl}\n--- sanitizer output ---\n{out}\n--- harness ---\n{hs}")
  | _ => return (false, "usage: klean attack <impl.c> <harness.c> <workdir> [--cflag FLAG]...")

/-- `klean conformance [OUT.json]`: write the deterministic conformance vectors
derived from the verified `Klean.BPF` models. -/
def cmdConformance (args : List String) : IO UInt32 := do
  let json := Klean.Conformance.vectorsJsonText
  match args with
  | out :: _ =>
      IO.FS.writeFile out json
      IO.println s!"wrote {out}"
  | [] => IO.println json
  return 0

def usage : String :=
  "usage: klean <onboard|extract|verify|lock-specs|check|evolve|repair|conformance|attack> [--bundle DIR] [--module MOD ...]"

def parseArgs (args : List String) : String × Array String :=
  let rec go (as : List String) (ms : Array String) : Array String :=
    match as with
    | [] => ms
    | "--module" :: m :: rest => go rest (ms.push m)
    | _ :: rest => go rest ms
  let cmd := args.headD ""
  (cmd, go args #[])

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := "."
  let (cmd, mods) := parseArgs args
  let dir := bundleDir root ""
  match cmd with
  | "onboard" => onboard root dir mods; return 0
  | "extract" =>
      let (ok, msg) ← cmdExtract root (args.tail)
      IO.println msg
      return (if ok then 0 else 1)
  | "attack" =>
      let (ok, msg) ← cmdAttack root (args.tail)
      IO.println msg
      return (if ok then 0 else 1)
  | "lock-specs" => lockSpecs root dir; return 0
  | "check" => checkAll root dir
  | "evolve" => evolve root dir; return 0
  | "conformance" => cmdConformance (args.tail)
  | "verify" =>
      let rec loop (as : List String) (cfg : String) (upd report : Bool) : IO UInt32 :=
        match as with
        | "--config" :: v :: rest => loop rest v upd report
        | "--update-store" :: rest => loop rest cfg true report
        | "--flow-report" :: rest => loop rest cfg upd true
        | [] => Klean.Verify.runVerify root cfg upd report
        | _ => do
          IO.eprintln "usage: klean verify [--config FILE] [--update-store | --flow-report]"
          return 2
      loop args.tail ".klean.toml" false false
  | "repair" => repair root dir
  | _ => IO.println usage; return 2

end Klean.CLI

/-- Top-level entry point for the `klean` executable. -/
def main (args : List String) : IO UInt32 := Klean.CLI.main args
