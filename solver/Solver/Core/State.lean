/-
  Solver.Core.State — Single authoritative `MachineState` plus strictly separated,
  erasable proof-level `GhostState` (ADR-006/007).
-/
import Solver.Core.Platform
import Solver.Core.Event

namespace Solver.Core

/-- Total byte-addressed physical memory shared by CPUs, page walks, and DMA devices. -/
abbrev PhysicalMemory := PhysAddr → UInt8

/-- Per-CPU concrete state separating architectural registers, language/ISA control
    continuation, local TLB cache, and pending interrupt/exception delivery state. -/
structure CpuState (P : Platform) where
  arch    : P.ArchState
  control : P.ControlState
  tlb     : P.TlbState
  pending : P.PendingState

/-- Unified concrete machine state shared by all verification views. -/
structure MachineState (P : Platform) where
  cpus      : CpuId → CpuState P
  memory    : PhysicalMemory
  memorySys : P.MemoryState
  devices   : DeviceId → P.DeviceState
  irq       : P.IrqState
  iommu     : P.IommuState
  bus       : P.BusState

/-- Proof-side ownership mode for physical regions across CPU, IRQ, and autonomous DMA. -/
inductive OwnershipMode where
  | exclusiveCpu (cpu : CpuId)
  | sharedRead
  | deviceRead   (dev : DeviceId)
  | deviceWrite  (dev : DeviceId)
  | inFlightDma  (dev : DeviceId) (txId : Nat)
  | reclaimable
  | freed
  deriving Repr, DecidableEq

/-- Proof-level ghost state kept strictly separate from concrete physical CPU state. -/
structure GhostState (ResId ProtoState : Type) where
  ownership : PhysAddr → OwnershipMode
  resources : ResId → Nat
  protocols : ProtoState
  history   : List Event

/-- Ghost erasure obligation: instrumenting concrete execution with `GhostState`
    neither invents impossible concrete transitions (`sound`) nor silently blocks
    transitions allowed by the concrete hardware (`complete`). -/
structure GhostErasure {P : Platform} {Ghost : Type}
    (concStep : MachineState P → Label → MachineState P → Prop)
    (instStep : MachineState P × Ghost → Label → MachineState P × Ghost → Prop) : Prop where
  sound    : ∀ s g l s' g', instStep (s, g) l (s', g') → concStep s l s'
  complete : ∀ s g l s', concStep s l s' → ∃ g', instStep (s, g) l (s', g')

end Solver.Core
