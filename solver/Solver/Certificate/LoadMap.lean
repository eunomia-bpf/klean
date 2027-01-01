import Solver.Binary.Artifact
import Lean

/-! Build a balanced file literal without generating a decimal source dump. -/
namespace Solver.Certificate.LoadMap
open Solver.Binary.Artifact

open Lean in
private def literal (data : ByteArray) (start : Nat) : Nat → Expr
  | 0 => mkApp (mkConst ``Tree.leaf) (mkRawNatLit 0)
  | n + 1 =>
    if n < 1024 then
      let packed := Id.run do
        let mut v := 0
        for j in [:n + 1] do
          v := (v <<< 8) + data[start + n - j]!.toNat
        return v
      mkApp (mkConst ``Tree.leaf) (mkRawNatLit packed)
    else
      let half := (n + 1) / 2
      mkApp3 (mkConst ``Tree.node) (mkRawNatLit half)
        (literal data start half) (literal data (start + half) (n + 1 - half))
termination_by n => n
decreasing_by all_goals omega

open Lean in
def fileExpr (data : ByteArray) : Expr :=
  mkApp2 (mkConst ``File.mk) (mkRawNatLit data.size) (literal data 0 data.size)

/- Like a source literal, this only supplies data. It never supplies a proof. -/
open Lean in
elab "load_map% " path:str : term => do
  let data ← IO.FS.readBinFile path.getString
  return fileExpr data

end Solver.Certificate.LoadMap
