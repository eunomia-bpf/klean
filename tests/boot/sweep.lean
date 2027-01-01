/-
  Sweep every function symbol of a linked ELF64 executable and write the
  accepted certificates to a Lean file for kernel checking:

    lake env lean --run tests/boot/sweep.lean <elf> <certificates.lean>
    lake env lean <certificates.lean>
-/
import Solver.EndToEnd.LinkedSweep

open Solver.Machine.Image Solver.EndToEnd.LinkedSweep

def main (args : List String) : IO UInt32 := do
  let [input, output] := args | do
    IO.eprintln "usage: sweep <elf> <certificates.lean>"
    return 2
  let file ← IO.FS.readBinFile input
  let some img := parse file false | do
    IO.eprintln "unsupported or malformed ELF image"
    return 1
  let some entries := functions file | do
    IO.eprintln "malformed symbol table"
    return 1
  let r := sweep img entries 256
  IO.FS.writeFile output (render r.accepted)
  let instructions := r.accepted.foldl (fun n p => n + p.2.length) 0
  IO.println s!"function addresses: {r.entries}"
  IO.println s!"accepted: {r.accepted.length} ({instructions} table entries)"
  IO.println s!"undecoded: {r.undecoded}, effects: {r.effects.values.sum}, \
    unbacked: {r.unbacked}, over limit: {r.large}"
  for (op, n) in r.effects.toList.mergeSort (fun a b => a.2 ≥ b.2) do
    IO.println s!"  {op}: {n}"
  return 0
