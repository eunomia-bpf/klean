import EnvSpec.Asm
import EnvSpec.Flow
import Solver.Flow
import Solver.AxiomGate

/-! Fresh LLVM extraction and replay of Flow certificates with local contracts. -/
namespace Klean.Frontend.Flow

open Lean Klean.Flow

deriving instance FromJson, ToJson for EnvSpec.Asm.Kind
deriving instance FromJson, ToJson for EnvSpec.Asm.Site
deriving instance FromJson for Klean.Flow.Cfg

private structure Function where
  source : String
  function : String
  cfg : Option Cfg
  entry : List String
  post : List String
  sites : List EnvSpec.Asm.Site
  deriving FromJson

/-- Assign each reachable block its unique incoming state. Only an explicit
contract can grant resources on entry or allow a handoff on return. -/
def inferInv (cfg : Cfg) (entry : List String := []) (post : List String := []) : Except String Inv := do
  if cfg.entry >= cfg.n then throw "missing entry"
  let mut inv : Inv := Array.replicate cfg.n none
  inv := inv.set! cfg.entry (some entry)
  let mut queue := #[cfg.entry]
  -- Each block enters the queue at most once, on the transition from none.
  for i in [:cfg.n] do
    let some b := queue[i]? | break
    let some held := invAt inv b | throw "missing incoming state"
    let mut next := held
    for act in actionsAt cfg b do
      if !excludes next act then throw s!"sleep-in-atomic at block {b}"
      if !EnvSpec.Flow.permits next act then
        let why := if act.startsWith "req:" then "missing-required" else "forbidden-held"
        throw s!"{why} at block {b}: {act}"
      let some after := balanceStepK next act | throw s!"release-unheld at block {b}: {act}"
      next := after
    if isExit cfg b && next != post then
      if post.isEmpty then throw s!"held on return at block {b}: {next}"
      throw s!"exit-conflict at block {b}: expected {post}, got {next}"
    for dst in succs cfg b do
      if dst >= cfg.n then throw s!"invalid successor of block {b}"
      match invAt inv dst with
      | none =>
        inv := inv.set! dst (some next)
        queue := queue.push dst
      | some old =>
        if old != next then throw s!"state conflict at block {dst}"
  return inv

-- Use only typed certificate data in Lean syntax, never file or symbol names.
private def theoremText (i : Nat) (cfg : Cfg) (inv : Inv) (entry post : List String) : String :=
  s!"def graph{i} : Cfg :=\n  Cfg.mk {cfg.n} {cfg.entry}\n" ++
  s!"    {repr cfg.edges}\n    {repr cfg.actions}\n" ++
  s!"def states{i} : Inv := {repr inv}\n" ++
  s!"theorem cert{i} : EnvSpec.Flow.check graph{i} states{i} {repr entry} {repr post} = true := by decide\n"

private def replay (root tmp : System.FilePath) (proofs : Array String) : IO Unit := do
  if proofs.isEmpty then return
  let path := tmp / "Certificates.lean"
  IO.FS.writeFile path <| "import EnvSpec.Flow\nimport Klean.AxiomGate\nopen Lean Klean.Flow\n" ++
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n" ++
    String.join proofs.toList ++
    "#eval show CoreM Unit from do\n  let env ← getEnv\n" ++
    s!"  for i in [:{proofs.size}] do\n" ++
    "    let n := Name.mkSimple (\"cert\" ++ toString i)\n" ++
    "    unless Klean.constantOk env n do throwError m!\"audit failed for {n}\"\n" ++
    "  IO.println \"Flow audit passed\"\n"
  let result ← IO.Process.output {
    cmd := "lake", cwd := some root,
    args := #["env", "lean", "-j2", toString path] }
  if result.exitCode != 0 || !result.stdout.contains "Flow audit passed" then
    throw (IO.userError s!"Flow certificate replay failed:\n{result.stdout}\n{result.stderr}")

private def check (root tmp asmPath flowPath : System.FilePath) (units : Nat)
    (report : Bool) (pack : Option String) : IO (UInt32 × String) := do
  let input ← IO.FS.Handle.mk (tmp / "functions.jsonl") .read
  let sites ← IO.FS.Handle.mk asmPath .write
  let results ← IO.FS.Handle.mk flowPath .write
  let mut functions := 0
  let mut assembly := 0
  let mut unknown := 0
  let mut proofs := #[]
  let mut checked := 0
  let mut findings := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Json.parse line)
    let fn : Function ← IO.ofExcept (fromJson? j)
    functions := functions + 1
    let key := [("source", toJson fn.source), ("function", toJson fn.function)]
    for site in fn.sites do
      assembly := assembly + 1
      if site.kind == .unknown then unknown := unknown + 1
      sites.putStrLn (Json.mkObj (("site", toJson site) :: key)).compress
    let some cfg := fn.cfg | continue
    let key := match pack with
      | none => key
      | some path => [("flow_pack", toJson path), ("entry", toJson fn.entry),
          ("exit", toJson fn.post), ("actions", toJson cfg.actions)] ++ key
    let verdict ← match inferInv cfg fn.entry fn.post with
      | .error msg => do
        findings := findings + 1
        if findings <= 10 then IO.println s!"{fn.source} {fn.function}: {msg}"
        pure msg
      | .ok inv => do
        if !EnvSpec.Flow.check cfg inv fn.entry fn.post then
          throw (IO.userError s!"invalid certificate for {fn.function}")
        proofs := proofs.push (theoremText proofs.size cfg inv fn.entry fn.post)
        if proofs.size == 64 then
          replay root tmp proofs
          proofs := #[]
        checked := checked + 1
        pure (if fn.entry.isEmpty && fn.post.isEmpty then "balanced" else "contract-satisfied")
    results.putStrLn (Json.mkObj (("verdict", toJson verdict) :: key)).compress
  replay root tmp proofs
  sites.flush
  results.flush
  let ok := checked > 0 && (report || findings == 0)
  let label := if !ok then "verify failed" else if report then "Flow report" else "verify ok"
  let summary := s!"{label}: {units} targets, {functions} functions, {checked} kernel-checked Flow certificates, {findings} findings"
  let asmInfo := s!"{assembly} inline assembly sites ({unknown} unknown), no ISA contracts discharged"
  IO.println summary
  IO.println asmInfo
  let mut md := s!"# klean LLVM\n\n{summary}\n\n{asmInfo}\n"
  if let some path := pack then
    md := md ++ s!"\nFlow pack: {repr path}. Local contracts assume the declared entry state.\n"
  if checked == 0 then
    IO.eprintln "no verified Flow certificates"
    md := md ++ "\nNo verified Flow certificates. Both modes require at least one.\n"
  return (if ok then 0 else 1, md)

private def removeReport (path : System.FilePath) : IO Unit := do
  try IO.FS.removeFile path
  catch
    | .noFileOrDirectory .. => pure ()
    | e => throw e

/-- Invalidate the previous run before config parsing, even on a backend change. -/
def clearReports (work : System.FilePath) : IO Unit := do
  removeReport (work / "asm.jsonl")
  removeReport (work / "flow.jsonl")

def verify (root project work db : System.FilePath) (targets : List String) (report : Bool)
    (pack : Option String := none) : IO UInt32 := do
  IO.FS.createDirAll work
  let summary := project / "klean-summary.md"
  IO.FS.writeFile summary "# klean LLVM\n\nVerification incomplete.\n"
  IO.FS.withTempDir fun tmp => do
    let helper := root / "extractor" / "llvm" / "verify_bridge.py"
    let result ← IO.Process.output {
      cmd := "python3", cwd := some project,
      args := #["-B", toString helper, toString db, (toJson targets).compress,
                toString (tmp / "functions.jsonl")] ++ pack.toArray }
    if result.exitCode != 0 then
      throw (IO.userError s!"LLVM extraction failed:\n{result.stderr}")
    let some units := result.stdout.trimAscii.toString.toNat?
      | throw (IO.userError "missing LLVM extraction count")
    if units == 0 then throw (IO.userError "no LLVM targets")
    -- Keep provisional verdicts private until the last shard passes replay.
    -- Stage beside the outputs since the system temp directory can be on
    -- another filesystem. Publish the summary last.
    let suffix := s!"{← IO.Process.getPID}.tmp"
    let asmPath := work / "asm.jsonl"
    let flowPath := work / "flow.jsonl"
    let asmTmp := asmPath.addExtension suffix
    let flowTmp := flowPath.addExtension suffix
    try
      let (status, md) ← check root tmp asmTmp flowTmp units report pack
      IO.FS.rename asmTmp asmPath
      IO.FS.rename flowTmp flowPath
      IO.FS.writeFile summary md
      return status
    catch e =>
      clearReports work
      throw e
    finally
      removeReport asmTmp
      removeReport flowTmp

end Klean.Frontend.Flow
