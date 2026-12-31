/-
  Solver.Core.Platform — Target-agnostic parameterized platform interface (ADR-006/007).
  Zero kernel-specific structs, symbols, or driver names.
-/

namespace Solver.Core

abbrev CpuId := Nat
abbrev DeviceId := Nat
abbrev PhysAddr := UInt64
abbrev VirtAddr := UInt64
abbrev Iova := UInt64

/-- Target ISA architecture identifier. -/
inductive ArchId where
  | x86_64
  | aarch64
  | riscv64
  | custom (name : String)
  deriving Repr, DecidableEq

/-- Parameterized memory ordering profile (ADR-007). -/
inductive MemoryModelKind where
  | sequential
  | sc
  | x86Tso
  | relaxedArch
  | deviceOrdered
  deriving Repr, DecidableEq

/-- Parameterized hardware-software platform signature.
    Concrete architectures, interrupt controllers, memory models, MMU/IOMMU,
    and declarative device specs instantiate this record without coupling
    `Solver.Core` to any specific OS or hardware vendor. -/
structure Platform : Type 1 where
  archId       : ArchId
  memoryModel  : MemoryModelKind
  ArchState    : Type
  ControlState : Type
  TlbState     : Type
  PendingState : Type
  MemoryState  : Type
  DeviceState  : Type
  IrqState     : Type
  IommuState   : Type
  BusState     : Type

end Solver.Core
