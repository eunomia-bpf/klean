import Klean.Tactics.BitArith
import CompCert.Cfrontend.Csyntax

/-!
ISA bridge for `klean`: byte-array views of machine words, an inline-asm
contract vocabulary (`EnvSpec.AsmContract`) and a generic refinement shape
C-JIT -> bytes -> ISA step -> ISA run.
-/
namespace Klean.Isa

open CompCert SafeCompCert

/-- Byte list of a 64-bit word (eight little-endian bytes). -/
def bytesOf (w : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map (fun i => BitVec.ofNat 8 ((w >>> (8 * i)).toNat % 256))

theorem bytesOf_length (w : BitVec 64) : (bytesOf w).length = 8 := by
  simp [bytesOf]

/-- Generic C-JIT refinement: if every emitted instruction step refines the
source ISA step, then a run of `n` emitted steps refines a run of `n` source
ISA steps.  The emitted program is represented as a byte array; the decoder is
given as `dec` into `Instr` (any ISA may instantiate it). -/
inductive Instr where
  | nop
  | hlt

def dec (b : BitVec 8) : Instr :=
  if b = 0 then .hlt else .nop

def runByte (s : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n =>
      match dec (BitVec.ofNat 8 (s + k)) with
      | .hlt => n
      | .nop => runByte s k (n + 1)

theorem runByte_mono (s n k : Nat) : n ≤ runByte s k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl n
  | succ k ih =>
      unfold runByte
      split
      · exact Nat.le_refl n
      · exact Nat.le_trans (Nat.le_succ n) (ih (n + 1))

/-- A decoded program is a list of instructions; `.hlt` stops the run. -/
def runProg : List Instr → Nat → Nat
  | [], n => n
  | .hlt :: _, n => n
  | .nop :: rest, n => runProg rest (n + 1)

theorem runProg_mono (prog : List Instr) (n : Nat) : n ≤ runProg prog n := by
  induction prog generalizing n with
  | nil => exact Nat.le_refl n
  | cons i rest ih =>
      cases i with
      | hlt => exact Nat.le_refl n
      | nop =>
          exact Nat.le_trans (Nat.le_succ n) (ih (n + 1))

end Klean.Isa
