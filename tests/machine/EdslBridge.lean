import Solver.Machine.EdslBridge
import Solver.Machine.Image

/-! Genuine positive and negative tests for `Solver.Machine.EdslBridge`.

Positive tests evaluate concrete bridges by kernel `decide +kernel`.
Negative tests assert that the *wrong* statement is `false`; they are
checked in the Python driver, which expects the kernel to reject the
statement `... = true` (i.e. `decide +kernel` fails). Every example is
kernel-checked, never by `native_decide` or `bv_decide`. -/

open Solver.Machine.EdslBridge
open Solver.Machine.Memory

namespace Solver.Machine.EdslBridgeTests

/-- The machine segment carries the file byte at an in-segment offset. -/
example :
    (segmentOf ⟨0, 4096, 4, 4, 5, 4096⟩ [10#8, 20#8, 30#8, 40#8]).byte 4097 = 20 := by
  decide +kernel

/-- The segment reports executable / writable from the upstream flags. -/
example :
    (segmentOf ⟨0, 4096, 4, 4, 5, 4096⟩ [10#8, 20#8, 30#8, 40#8]).exec = true := by
  decide +kernel

example :
    (segmentOf ⟨0, 4096, 4, 4, 4, 4096⟩ [10#8, 20#8, 30#8, 40#8]).exec = false := by
  decide +kernel

/-- The projected physical byte of a mapped cell. -/
example :
    physical ⟨fun a => if a = 3#64 then some ⟨42#8, EDSL.OS.AddressSpace.readWrite⟩
      else none⟩ (UInt64.ofNat 3) = 42 := by decide +kernel

/-- An unmapped address projects to zero. -/
example :
    physical EDSL.OS.AddressSpace.empty (UInt64.ofNat 7) = 0 := by decide +kernel

/-- A fresh mapping installs zero at an inside address and leaves an
outside address at the prior value. -/
example :
    physical (EDSL.OS.AddressSpace.mapUnchecked EDSL.OS.AddressSpace.empty
      ⟨3#64, 4⟩ EDSL.OS.AddressSpace.readWrite) (UInt64.ofNat 5) = 0 := by
  decide +kernel

example :
    physical (EDSL.OS.AddressSpace.mapUnchecked
      ⟨fun a => if a = 9#64 then some ⟨17#8, EDSL.OS.AddressSpace.readWrite⟩ else none⟩
      ⟨3#64, 4⟩ EDSL.OS.AddressSpace.readWrite) (UInt64.ofNat 9) = 17 := by
  decide +kernel

/-- Unmapping an inside address removes the byte from the projection. -/
example :
    physical (EDSL.OS.AddressSpace.unmapUnchecked
      ⟨fun _ => some ⟨17#8, EDSL.OS.AddressSpace.readWrite⟩⟩ ⟨3#64, 4⟩)
      (UInt64.ofNat 5) = 0 := by decide +kernel

/-- The TSO and atomic machine wrappers use the `x86Tso` model kind. -/
example :
    ({ state := ⟨fun _ => none, fun _ => [], none⟩ } : TsoMachine Nat).model =
      Solver.Machine.Memory.MemoryModel.x86Tso := rfl

example :
    ({ candidate := ⟨[], fun _ => none, fun _ => 0⟩ } : AtomicMachine Nat Nat).model =
      Solver.Machine.Memory.MemoryModel.x86Tso := rfl

/-- Popcount of a concrete word, and the clearing step that removes one bit. -/
example : EDSL.WordMath.cardinality (0b1011#64 : BitVec 64) = 3 := by decide +kernel

example : EDSL.WordMath.CountInvariant (0b1011#64 : BitVec 64) (0b1011#64 : BitVec 64) 0 :=
  EDSL.WordMath.countInvariant_start _

example :
    EDSL.WordMath.CountInvariant (0b1011#64 : BitVec 64)
      ((0b1011#64 : BitVec 64) &&& ((0b1011#64 : BitVec 64) - 1#64)) 1 :=
  EDSL.WordMath.countInvariant_step (EDSL.WordMath.countInvariant_start _) (by decide +kernel)

/-- Signed 32-bit bounds and modular negation on concrete words. -/
example : (-(1#32 : BitVec 32)).toNat = 4294967295 := by decide +kernel

example : (-(0#32 : BitVec 32)).toNat = 0 := by decide +kernel

end Solver.Machine.EdslBridgeTests
