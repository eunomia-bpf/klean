import CompCert.Cfrontend.Csyntax

/-!
Byte views of CompCert machine words: `CompCert.Mem` loads are values, and
ISA models consume byte arrays.  `bytesOf` gives the little-endian byte list
of a 64-bit word; `wordBytes` is the `EnvSpec` version used by asm contracts.
-/
namespace Klean.Isa

open CompCert

/-- Byte list of a 64-bit word (eight little-endian bytes). -/
def bytesOf (w : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map (fun i => BitVec.ofNat 8 ((w >>> (8 * i)).toNat % 256))

theorem bytesOf_length (w : BitVec 64) : (bytesOf w).length = 8 := by
  simp [bytesOf]

/-- `bytesOf` of the first `n` bytes of a word. -/
def bytesOfWith (w : BitVec 64) (n : Nat) : List (BitVec 8) :=
  (List.range n).map (fun i => BitVec.ofNat 8 ((w >>> (8 * i)).toNat % 256))

theorem bytesOfWith_zero (w : BitVec 64) : bytesOfWith w 0 = [] := rfl
theorem bytesOfWith_succ (w : BitVec 64) (n : Nat) :
    bytesOfWith w (n + 1) = bytesOfWith w n ++
      [BitVec.ofNat 8 ((w >>> (8 * n)).toNat % 256)] := by
  simp [bytesOfWith, List.range_succ]

/-- Reading the low byte back from the little-endian byte view. -/
theorem bytesOf_head (w : BitVec 64) :
    (bytesOf w).head? = some (BitVec.ofNat 8 ((w >>> 0).toNat % 256)) := by
  simp [bytesOf, List.range_succ]

end Klean.Isa
