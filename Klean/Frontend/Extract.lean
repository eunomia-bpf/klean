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
    (cflags : Array String) (outDir : System.FilePath)
    (env : Array (String × Option String) := #[]) : IO (Bool × String) := do
  let script := pc / "verifier" / "tools" / "csem-extract.sh"
  let mut args : Array String := #[toString script, "--ns", ns, "--name-ids",
    "--first-unused", "100000", "--prog-module", "--out-dir", toString outDir]
  for f in cflags do
    args := args.push "--cflags" |>.push f
  let out ← IO.Process.output
    { cmd := "bash", args := args.push (toString cfile) |>.push mod, cwd := some cwd, env }
  if out.exitCode != 0 then return (false, out.stdout ++ out.stderr)
  return (true, out.stdout)

/-- Extract a standalone file with explicit exporter flags. -/
def extract (root cfile : System.FilePath) (ns mod : String)
    (cflags : Array String) (outDir : System.FilePath) : IO (Bool × String) := do
  match (← proofcertDir root) with
  | none => return (false, "proofcert checkout not found (set KLEAN_PROOFCERT)")
  | some pc => runExporter pc root cfile ns mod cflags outDir

/-- ProofCert resolves the source to an absolute path before invoking its
preprocessor. Restore the checked operand in the compilation directory so
file macros and quoted headers see the same spelling as the C build.
Keep all project data out of the script, including compiler arguments. -/
private def cppAdapter : String := r#"#!/bin/bash
set -euo pipefail
if [[ ! ${!#} -ef "$KLEAN_SOURCE" ]]; then
  echo "unexpected preprocessor input: ${!#}" >&2
  exit 1
fi
mapfile -d '' -t flags < "$0.args"
exec "${KLEAN_CPP:-gcc}" "${@:1:$#-1}" "${flags[@]}" "$KLEAN_SOURCE"
"#

/-- Use the Rust exporter's preprocessor hook. The exporter's shell driver
splits --cflags on whitespace, so pass the ordered arguments separately. -/
def extractUnit (pc root : System.FilePath) (unit : CompileUnit) (ns mod : String)
    (outDir : System.FilePath) : IO (Bool × String) := do
  if unit.source.startsWith "-" || unit.source.startsWith "@" then
    return (false, s!"use a path starting with ./ for source {unit.source}")
  if (← IO.getEnv "CSYNTAX2SEXP_LGPL").getD "" != "" then
    return (false, "Csyntax compilation units require the Rust exporter. Unset CSYNTAX2SEXP_LGPL.")
  IO.FS.withTempDir fun dir => do
    let adapter := (← IO.FS.realPath dir) / "cpp"
    IO.FS.writeFile adapter cppAdapter
    IO.setAccessRights adapter { user := { read := true, execution := true } }
    IO.FS.writeFile (adapter.addExtension "args") (String.join (unit.cpp.toList.map (·.push '\x00')))
    let env := #[("CSYNTAX2SEXP_CPP", some adapter.toString),
                 ("KLEAN_CPP", ← IO.getEnv "CSYNTAX2SEXP_CPP"),
                 ("KLEAN_SOURCE", some unit.source)]
    runExporter pc unit.directory (root / unit.target) ns mod unit.exporter (root / outDir) env

end Klean.Frontend
