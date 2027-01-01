import Solver.Binary.Artifact
import Lean
/-! Embed the input once as a balanced tree of natural literals. Only the
file read is external. The kernel reduces all field and instruction reads. -/
open Solver.Machine.Image Solver.Binary.Artifact
open Lean in
private def literalTree (data : ByteArray) (pos n : Nat) : Expr :=
  if n ≤ 1024 then Id.run do
    let mut bits := 0
    for j in [:n] do
      bits := bits * 256 + data[pos+n-1-j]!.toNat
    return mkApp (mkConst ``Tree.leaf) (mkRawNatLit bits)
  else
    let k := n / 2
    mkApp3 (mkConst ``Tree.node) (mkRawNatLit k)
      (literalTree data pos k) (literalTree data (pos+k) (n-k))
termination_by n

open Lean in
elab "elf_literal" : term => do
  let some path ← IO.getEnv "LEANCC_ELF" | throwError "set LEANCC_ELF"
  let data ← IO.FS.readBinFile path
  return mkApp2 (mkConst ``File.mk) (mkRawNatLit data.size) (literalTree data 0 data.size)
