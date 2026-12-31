import Klean.Frontend.CompileCommands

/-!
`klean` frontend: C source -> CompCert `Csyntax` Lean modules.

Given a C file and an optional set of compiler flags, this module invokes the
proofcert exporter (`csem-extract.sh` + `csyntax2sexp-rs`) directly, so target C
is never edited by hand.  The exporter writes `<Mod>Src.lean`, `<Mod>Prog.lean`
and `<Mod>Names.lean` into the output directory.
-/
namespace Klean.Frontend

open Lean

/-- Locate the proofcert checkout: explicit path, `KLEAN_PROOFCERT` env var, or
the Lake package directory. -/
def proofcertDir (root : System.FilePath) : IO (Option System.FilePath) := do
  match (← IO.getEnv "KLEAN_PROOFCERT") with
  | some p => return some p
  | none =>
      let cands := [
        root / ".lake" / "packages" / "compcertlean-verifier",
        root / ".lake" / "packages" / "klean" / ".lake" / "packages" / "compcertlean-verifier",
        root / "third_party" / "proofcert"
      ]
      for c in cands do
        if ← (c / "verifier" / "tools" / "csem-extract.sh").pathExists then
          return some c
      return none

private def runExporter (pc cwd cfile : System.FilePath) (ns mod : String)
    (cflags : Array String) (outDir : System.FilePath) : IO (Bool × String) := do
  let script := pc / "verifier" / "tools" / "csem-extract.sh"
  let mut args : Array String := #[toString script, "--ns", ns, "--name-ids",
    "--first-unused", "100000", "--prog-module", "--out-dir", toString outDir]
  for f in cflags do
    args := args.push "--cflags" |>.push f
  let out ← IO.Process.output
    { cmd := "bash", args := args.push (toString cfile) |>.push mod, cwd := some cwd }
  if out.exitCode != 0 then return (false, out.stdout ++ out.stderr)
  return (true, out.stdout)

/-- Extract a standalone file with explicit exporter flags. -/
def extract (root cfile : System.FilePath) (ns mod : String)
    (cflags : Array String) (outDir : System.FilePath) : IO (Bool × String) := do
  match (← proofcertDir root) with
  | none => return (false, "proofcert checkout not found (set KLEAN_PROOFCERT)")
  | some pc => runExporter pc root cfile ns mod cflags outDir

/-- The exporter script splits its flags on whitespace. Pass the preprocessor
a temporary GCC response file to preserve argument boundaries and order. -/
def extractUnit (pc root : System.FilePath) (unit : CompileUnit) (ns mod : String)
    (outDir : System.FilePath) : IO (Bool × String) := do
  let run := fun flags => runExporter pc unit.directory (root / unit.target) ns mod flags (root / outDir)
  if unit.cpp.isEmpty then return ← run unit.exporter
  IO.FS.withTempFile fun handle path => do
    if path.toString.toList.any (fun c => c.isWhitespace || ",*?[".contains c) then
      return (false, "use a temporary directory without spaces, commas or glob characters")
    for arg in unit.cpp do
      let escaped := (arg.replace "\\" "\\\\").replace "\"" "\\\""
      handle.putStrLn ("\"" ++ escaped ++ "\"")
    handle.flush
    run (unit.exporter.push s!"-Wp,@{path}")

end Klean.Frontend
