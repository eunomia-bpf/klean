import Extractor.Extract
import Extractor.Inspect

/-! Standalone generic extractor command (`klean-extract` / `klean extract`). -/
namespace Extractor.CLI

def usage : String :=
  String.intercalate "\n" [
    "usage: klean-extract <csyntax|llvm> [ARGS...]",
    "  csyntax <file.c> <Mod> [--ns NS] [--out-dir DIR] [--cflag FLAG]...  Extract Csyntax AST to Lean",
    "  llvm [args...]                                                        Extract LLVM IR / CFG / ASM sites (extractor/llvm/extract.py)"
  ]

private def resolveRoot (cwd : System.FilePath) : IO System.FilePath := do
  match (← IO.getEnv "KLEAN_ROOT") with
  | some p => if p.isEmpty then return cwd else return ⟨p⟩
  | none => return cwd

private def runPython (root : System.FilePath) (script : System.FilePath)
    (args : List String) : IO UInt32 := do
  let full := root / script
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #[toString full] ++ args.toArray
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  child.wait

private def runCsyntax (root : System.FilePath) (args : List String) : IO UInt32 := do
  let rec parse (xs : List String) (pos : List String) (ns out : Option String)
      (flags : Array String) : List String × Option String × Option String × Array String :=
    match xs with
    | [] => (pos.reverse, ns, out, flags)
    | "--ns" :: v :: rest => parse rest pos (some v) out flags
    | "--out-dir" :: v :: rest => parse rest pos ns (some v) flags
    | "--cflag" :: v :: rest => parse rest pos ns out (flags.push v)
    | x :: rest => parse rest (x :: pos) ns out flags
  let (pos, nsOpt, outOpt, flags) := parse args [] none none #[]
  match pos with
  | [cfile, modName] =>
      let ns := nsOpt.getD "Klean.Extracted"
      let out : System.FilePath := match outOpt with | some o => o | none => ".klean/ast"
      let (ok, msg) ← Klean.Frontend.extract root cfile ns modName flags out
      if ok then IO.println msg; return 0
      else IO.eprintln msg; return 1
  | _ =>
      IO.eprintln "usage: klean-extract csyntax <file.c> <Mod> [--ns NS] [--out-dir DIR] [--cflag FLAG]..."
      return 2

def run (cwd : System.FilePath) (args : List String) : IO UInt32 := do
  let root ← resolveRoot cwd
  match args with
  | [] | ["-h"] | ["--help"] | ["help"] =>
      IO.println usage
      return 0
  | "csyntax" :: rest =>
      runCsyntax root rest
  | "llvm" :: rest =>
      runPython root ("extractor" / "llvm" / "extract.py") rest
  | rest =>
      runCsyntax root rest

end Extractor.CLI

