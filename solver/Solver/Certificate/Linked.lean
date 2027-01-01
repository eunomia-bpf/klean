import Solver.Machine.Relocation
import Solver.ThirdParty.EDSL.ELF.Loader
import Lean

/-! Random access to large ELF literals during kernel reduction. Each leaf
holds a little-endian chunk. Offsets at internal nodes are absolute. -/
namespace Solver.Certificate.Linked
open Solver.Machine

inductive Chunks where
  | leaf (start data : Nat)
  | fork (split : Nat) (left right : Chunks)

def Chunks.get : Chunks → Nat → UInt8
  | .leaf start data, i => UInt8.ofNat (data >>> (8 * (i - start)))
  | .fork split left right, i => if i < split then left.get i else right.get i

structure File where
  size : Nat
  chunks : Chunks

open Lean in
private def literal (data : ByteArray) (start : Nat) : Nat → Expr
  | 0 => mkApp2 (mkConst ``Chunks.leaf) (mkRawNatLit start) (mkRawNatLit 0)
  | n + 1 =>
    if n < 1024 then
      let packed := Id.run do
        let mut v := 0
        for j in [:n + 1] do
          v := (v <<< 8) + data[start + n - j]!.toNat
        return v
      mkApp2 (mkConst ``Chunks.leaf) (mkRawNatLit start) (mkRawNatLit packed)
    else
      let half := (n + 1) / 2
      mkApp3 (mkConst ``Chunks.fork) (mkRawNatLit (start + half))
        (literal data start half) (literal data (start + half) (n + 1 - half))
termination_by n => n
decreasing_by all_goals omega

/- Like a source literal, this only supplies data. It never supplies a proof. -/
open Lean in
elab "linked_file% " path:str : term => do
  let data ← IO.FS.readBinFile path.getString
  return mkApp2 (mkConst ``File.mk) (mkRawNatLit data.size) (literal data 0 data.size)

def File.field (f : File) (off width : Nat) : Nat :=
  Relocation.number (Image.fetch (fun a => f.chunks.get a.toNat) off width)

/-- Read the selected PT_LOAD directly from the ELF64 program header table.
Unlike a user executable, a fixed-address system image may place text in
the upper half and enter at a physical address. -/
def segment (f : File) (i : Nat) : Option EDSL.ELF.Segment := do
  guard (64 ≤ f.size ∧ f.size ≤ 2^64)
  guard (f.field 0 7 == 0x010102464c457f && f.field 16 2 == 2 &&
    f.field 18 2 == 62 && f.field 20 4 == 1 && f.field 52 2 == 64)
  let base := f.field 32 8
  let stride := f.field 54 2
  let count := f.field 56 2
  guard (56 ≤ stride ∧ i < count ∧ base + count * stride ≤ f.size)
  let a := base + i * stride
  guard (f.field a 4 == 1)
  let g : EDSL.ELF.Segment := ⟨f.field (a+8) 8, f.field (a+16) 8,
    f.field (a+32) 8, f.field (a+40) 8, f.field (a+4) 4, f.field (a+48) 8⟩
  guard g.executable
  guard (g.offset + g.fileSize ≤ f.size ∧ g.fileSize ≤ g.memorySize ∧
    g.virtualAddress + g.memorySize ≤ 2^64)
  return g

end Solver.Certificate.Linked
