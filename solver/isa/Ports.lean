import Solver.Certificate.LinkedPort
import Lean

/-! Read port instruction candidates from executable ELF windows. -/
open Lean (toJson)
open Solver.Certificate Solver.Machine.Image Solver.Isa.Jit

def main (args : List String) : IO Unit := do
  let [path, spans] := args | throw (IO.userError "expected ELF and span list")
  let file ← IO.FS.readBinFile path
  let some l := LinkedImage.layout file 0 | return ()
  unless LinkedImage.valid l (fun _ => 0) do return ()
  IO.println "layout"
  for line in ← IO.FS.lines spans do
    let some [pc, n] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid port span")
    unless pc < 2^64 && Elf.backed l.img (BitVec.ofNat 64 pc) n do
      IO.println (toJson (pc, "outside_executable_window")).compress
      continue
    let some bs := LinkedImage.project l pc n | throw (IO.userError "missing executable bytes")
    let some op := LinkedPort.decode bs
      | IO.println (toJson (pc, "unsupported_encoding")).compress
        continue
    unless LinkedPort.check pc bs do throw (IO.userError "invalid executable slice")
    let dir := match op.dir with | .input => "input" | .output => "output"
    IO.println (Lean.Json.arr #[toJson pc, toJson (bs.map UInt8.toNat), toJson dir,
      toJson op.width.size.bytes, toJson (op.immediate.map BitVec.toNat)]).compress
