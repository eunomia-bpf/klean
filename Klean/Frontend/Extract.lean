import Lean.Data.Json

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

/-- Extract `cfile` into namespace `ns` with module name `mod`, writing into
`outDir`.  Returns the generated file paths on success. -/
def extract (root cfile : System.FilePath) (ns mod : String)
    (cflags : Array String) (outDir : System.FilePath) : IO (Bool × String) := do
  match (← proofcertDir root) with
  | none => return (false, "proofcert checkout not found (set KLEAN_PROOFCERT)")
  | some pc =>
      let script := pc / "verifier" / "tools" / "csem-extract.sh"
      let mut args : Array String := #["--ns", ns, "--name-ids", "--first-unused", "100000",
        "--prog-module", "--out-dir", toString outDir]
      for f in cflags do
        args := args ++ #["--cflags", f]
      args := args ++ #[toString cfile, mod]
      let out ← IO.Process.output
        { cmd := "bash", args := #["-c", toString script ++ " " ++
            String.intercalate " " (args.toList.map fun a => "'" ++ a.replace "'" "'\\''" ++ "'")]
          cwd := some root }
      if out.exitCode != 0 then
        return (false, out.stdout ++ out.stderr)
      return (true, out.stdout)

end Klean.Frontend
