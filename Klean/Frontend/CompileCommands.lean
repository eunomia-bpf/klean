import Lean.Data.Json

/-! Compilation database inputs for the Csyntax frontend. -/
namespace Klean.Frontend
open Lean System

structure CompileUnit where
  target : String
  directory : FilePath
  cpp : Array String := #[]
  exporter : Array String := #[]
  deriving BEq, Repr

namespace CompileUnit

/-- Tokenize the quoted command form without evaluating a shell command. -/
def splitCommand (s : String) : Except String (Array String) := do
  let mut out := #[]
  let mut word := ""
  let mut started := false
  let mut quoteChar : Option Char := none
  let mut escape := false
  for ch in s.toList do
    if escape then
      if quoteChar == some '"' && !['"', '\\', '$', '`'].contains ch then
        word := word.push '\\'
      word := word.push ch
      escape := false
    else if ch == '\\' && quoteChar != some '\'' then
      escape := true
      started := true
    else if quoteChar == some ch then
      quoteChar := none
    else if quoteChar.isSome then
      word := word.push ch
    else if ch == '"' || ch == '\'' then
      quoteChar := some ch
      started := true
    else if ch.isWhitespace then
      if started then out := out.push word
      started := false
      word := ""
    else
      started := true
      word := word.push ch
  if escape || quoteChar.isSome then throw "unterminated quote or escape in command"
  return if started then out.push word else out

private def arguments (entry : Json) : Except String (Array String) := do
  if let .ok args := entry.getObjVal? "arguments" then
    return ← fromJson? args
  splitCommand (← entry.getObjValAs? String "command")

/-- Collect the primary input in the same pass that consumes option values.
An include, macro value or output can itself be the name of a C file. -/
private def parseInvocation (target : String) (directory : FilePath) (args : Array String) :
    Except String (CompileUnit × String) := do
  if (args[0]?.getD "").isEmpty then throw "empty compiler invocation"
  let mut unit : CompileUnit := { target, directory }
  let mut input : Option String := none
  let mut positional := false
  let mut pending : Option String := none
  let outputs := ["-o", "-MF", "-MT", "-MQ", "-MJ"]
  let paired := ["-I", "-D", "-U", "-include", "-imacros", "-iquote", "-isystem", "-idirafter"]
  for arg in args[1:] do
    if arg.startsWith "@" then throw "response files are unsupported"
    if let some opt := pending then
      if opt == "-x" then
        if arg != "c" then throw s!"unsupported input language {arg}"
      else if !outputs.contains opt then unit := { unit with cpp := unit.cpp.push arg }
      pending := none
    else if positional || !arg.startsWith "-" || arg == "-" then
      if arg.isEmpty || arg == "-" then throw "expected a named source input"
      if let some prev := input then
        throw s!"multiple source inputs: {prev} and {arg}"
      input := some arg
    else if arg == "--" then
      positional := true
    else if outputs.contains arg || arg == "-x" then
      pending := some arg
    else if outputs.any (arg.startsWith ·) ||
        ["-c", "-xc", "-MD", "-MMD", "-MP", "-MG", "-M", "-MM"].contains arg then
      continue
    else if paired.any (arg.startsWith ·) || arg.startsWith "-O" ||
        ["-pthread", "-nostdinc", "-undef"].contains arg then
      unit := { unit with cpp := unit.cpp.push arg }
      if paired.contains arg then pending := some arg
    else if ["-g", "-g0", "-g1", "-g2", "-g3"].contains arg then
      continue
    else
      if arg.startsWith "-Wp," || arg.toList.any (fun c => c.isWhitespace || "*?[".contains c) then
        throw s!"unsupported exporter argument {arg}"
      unit := { unit with exporter := unit.exporter.push arg }
  if let some opt := pending then throw s!"missing argument for {opt}"
  let some source := input | throw "missing source input"
  return (unit, source)

/-- Parse the flags of a single-input invocation. Database readers also check
the input against the entry's file in its compilation directory. -/
def ofArgs (target : String) (directory : FilePath) (args : Array String) :
    Except String CompileUnit :=
  (parseInvocation target directory args).map Prod.fst

/-- Keep the source basename, even when the file is a symlink. The directory
of the named file matters for relative includes. -/
private def sourcePath (p : FilePath) : IO FilePath := do
  let some name := p.fileName | throw (IO.userError s!"expected a source file: {p}")
  return (← IO.FS.realPath (p.parent.getD ".")) / name

/-- Read once for all targets. Resolve relative directories at the project
root and relative files at the compilation directory. Never match by suffix. -/
def read (project db : FilePath) (targets : List String := []) (required := false) :
    IO (Array CompileUnit) := do
  let root ← IO.FS.realPath project
  let path := root / db
  if !(← path.pathExists) then
    if required then throw (IO.userError s!"missing compilation database {path}")
    return targets.toArray.map fun target => { target, directory := root }
  let entries ← IO.ofExcept ((Json.parse (← IO.FS.readFile path)) >>= Json.getArr?)
  let mut requested : Std.HashMap FilePath String := {}
  for t in targets do
    requested := requested.insert (← sourcePath (root / t)) t
  let mut order := #[]
  let mut units : Std.HashMap String CompileUnit := {}
  for entry in entries do
    let file ← IO.ofExcept (entry.getObjValAs? String "file")
    if targets.isEmpty && !file.endsWith ".c" then continue
    let dir ← match entry.getObjVal? "directory" with
      | .ok d => IO.ofExcept d.getStr?
      | .error _ => pure "."
    let directory := root / dir
    let source := directory / file
    if !targets.isEmpty && !(← source.pathExists) then continue
    let resolved ← sourcePath source
    let some target := if targets.isEmpty then
        some (resolved.toString.dropPrefix (root.toString ++ "/")).toString
      else requested[resolved]? | continue
    let (unit, input) ← IO.ofExcept ((arguments entry >>= parseInvocation target (← IO.FS.realPath directory)).mapError
      fun msg => s!"{path}: {target}: {msg}")
    if (← sourcePath (directory / input)) != resolved then
      throw (IO.userError s!"{path}: {target}: compiler input {input} does not match file {file} in {directory}")
    if let some old := units[target]? then
      if old != unit then throw (IO.userError s!"ambiguous compile commands for {target}")
    else
      units := units.insert target unit
      order := order.push target
  (if targets.isEmpty then order else targets.toArray).mapM fun t => do
    let some unit := units[t]?
      | throw (IO.userError s!"no compile command for {t} in {path}")
    return unit

end CompileUnit
end Klean.Frontend
