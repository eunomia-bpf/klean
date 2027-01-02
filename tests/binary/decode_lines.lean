import Solver.Binary.Decode

/-! Print the decoding of each hexadecimal byte string read from standard input.
Rejected strings print nothing. `test_decode_objdump.py` compares the output with
an independent disassembler. -/
open Solver.Binary

private def nibble (c : Char) : Nat := if c ≤ '9' then c.toNat - 48 else c.toNat - 87

private def bytes : List Char → List UInt8
  | a :: b :: rest => (nibble a * 16 + nibble b).toUInt8 :: bytes rest
  | _ => []

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let hex := line.takeWhile (· != '\n') |>.toString
    match decode (bytes hex.toList) with
    | some (.user i) =>
      output.putStrLn s!"{hex}\t{i.len}\t{(reprStr i.op).replace "\n" " "}"
    | some .trap => output.putStrLn s!"{hex}\t2\ttrap"
    | none => pure ()
