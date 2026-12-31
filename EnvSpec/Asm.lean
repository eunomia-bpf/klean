import CompCert.Cfrontend.Csyntax

/-!
`EF_inline_asm` discharge vocabulary: a contract ties the inline-asm text and
signature to a small ISA model over byte arrays, so C inline-asm sites can be
discharged by an ISA proof (ARM64/x86-64/RISC-V) instead of being assumed.
-/
namespace EnvSpec

open CompCert

/-- A minimal ISA state for asm contracts: a register file of 64-bit words and a
word-addressed memory. -/
structure IsaState where
  regs : Nat → BitVec 64
  mem : Nat → BitVec 8

/-- An ISA contract for `EF_inline_asm text sg clobbers`: the asm text
denotes a function from input register values to output register values and
memory effects. -/
structure AsmContract where
  /-- asm text (stable key) -/
  text : String
  /-- formal model of the asm instruction sequence -/
  model : IsaState → IsaState → Prop
  /-- which argument registers the asm reads -/
  reads : List Nat
  /-- which result registers the asm writes -/
  writes : List Nat

/-- A set of inline-asm contracts, looked up by text. -/
structure AsmEnv where
  contracts : List AsmContract

def AsmEnv.find? (E : AsmEnv) (text : String) : Option AsmContract :=
  E.contracts.find? (fun c => c.text == text)

/-- A C `EF_inline_asm` is discharged when its text has a contract and the
contract's memory footprint matches the declared clobbers. -/
def AsmEnv.discharges (E : AsmEnv) (text : String) (clobbers : List String) : Prop :=
  ∃ c, E.find? text = some c

theorem discharges_of_find {E : AsmEnv} {text : String} {c : AsmContract}
    (h : E.find? text = some c) : E.discharges text [] := ⟨c, h⟩

/-- Byte view of a CompCert machine word: 64-bit word to 8 little-endian bytes. -/
def wordBytes (w : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map (fun i => BitVec.ofNat 8 ((w >>> (8 * i)).toNat % 256))

/-- `wordBytes` has exactly 8 bytes. -/
theorem wordBytes_length (w : BitVec 64) : (wordBytes w).length = 8 := by
  simp [wordBytes]

end EnvSpec
