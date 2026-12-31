/-
  Solver.Core.Event — Unified observable & internal event alphabet covering CPU memory,
  privileged architecture state, MMU/TLB, MMIO/PIO, DMA/IOMMU, interrupts, traps, and calls.
-/
import Solver.Core.Platform

namespace Solver.Core

/-- Memory access domain distinguishing normal RAM, atomics, MMIO, DMA, and page tables. -/
inductive AccessDomain where
  | normal
  | atomic
  | mmio
  | dma
  | pageTable
  deriving Repr, DecidableEq

/-- Explicit ordering / barrier discipline; never conflates compiler barriers,
    LLVM atomics, CPU fences, DMA barriers, and MMIO readbacks (ADR-007). -/
inductive MemOrder where
  | none
  | compilerBarrier
  | relaxed
  | acquire
  | release
  | acqRel
  | seqCst
  | hwFence
  | smpMb
  | mfence
  | locked
  | dmaWmb
  | dmaRmb
  | dmaMb
  | mmioReadback
  deriving Repr, DecidableEq

/-- Broad event classification used by generic frame/non-interference theorems. -/
inductive EventCategory where
  | cpuMem
  | privilege
  | mmu
  | deviceIo
  | dma
  | interrupt
  | trap
  | call
  | fault
  deriving Repr, DecidableEq

/-- Unified kernel-hardware semantic event alphabet (ADR-006/007). -/
inductive Event where
  | memRead         (cpu : CpuId) (dom : AccessDomain) (addr : PhysAddr) (width : Nat) (val : UInt64) (ord : MemOrder)
  | memWrite        (cpu : CpuId) (dom : AccessDomain) (addr : PhysAddr) (width : Nat) (val : UInt64) (ord : MemOrder)
  | atomicRMW       (cpu : CpuId) (addr : PhysAddr) (width : Nat) (oldVal newVal : UInt64) (ord : MemOrder)
  | fence           (cpu : CpuId) (ord : MemOrder)
  | readSysReg      (cpu : CpuId) (regId : Nat) (val : UInt64)
  | writeSysReg     (cpu : CpuId) (regId : Nat) (val : UInt64)
  | pageWalk        (cpu : CpuId) (va : VirtAddr) (pa : Option PhysAddr)
  | tlbInvalidate   (cpu : CpuId) (va : Option VirtAddr)
  | mmioRead        (cpu : CpuId) (dev : DeviceId) (addr : PhysAddr) (width : Nat) (val : UInt64)
  | mmioWrite       (cpu : CpuId) (dev : DeviceId) (addr : PhysAddr) (width : Nat) (val : UInt64)
  | portIn          (cpu : CpuId) (port : UInt16) (width : Nat) (val : UInt64)
  | portOut         (cpu : CpuId) (port : UInt16) (width : Nat) (val : UInt64)
  | dmaRead         (dev : DeviceId) (iova : Iova) (pa : PhysAddr) (width : Nat)
  | dmaWrite        (dev : DeviceId) (iova : Iova) (pa : PhysAddr) (width : Nat)
  | dmaCompletion   (dev : DeviceId) (txId : Nat)
  | iommuInvalidate (dev : DeviceId) (iova : Option Iova)
  | irqRaise        (dev : DeviceId) (vector : Nat)
  | irqDeliver      (cpu : CpuId) (vector : Nat)
  | irqReturn       (cpu : CpuId) (vector : Nat)
  | syscallEnter    (cpu : CpuId) (num : Nat)
  | syscallReturn   (cpu : CpuId)
  | exceptionEnter  (cpu : CpuId) (vector : Nat) (code : UInt64)
  | exceptionReturn (cpu : CpuId)
  | externalCall    (cpu : CpuId) (sym : String)
  | externalReturn  (cpu : CpuId) (sym : String)
  | fault           (cpu : CpuId) (kind : String)
  deriving Repr, DecidableEq

/-- Transition label: silent internal step (`tau`) or visible machine event (`vis`). -/
inductive Label where
  | tau
  | vis (ev : Event)
  deriving Repr, DecidableEq

/-- Classify any event into its subsystem category. -/
def Event.category : Event → EventCategory
  | .memRead .. | .memWrite .. | .atomicRMW .. | .fence .. => .cpuMem
  | .readSysReg .. | .writeSysReg .. => .privilege
  | .pageWalk .. | .tlbInvalidate .. => .mmu
  | .mmioRead .. | .mmioWrite .. | .portIn .. | .portOut .. => .deviceIo
  | .dmaRead .. | .dmaWrite .. | .dmaCompletion .. | .iommuInvalidate .. => .dma
  | .irqRaise .. | .irqDeliver .. | .irqReturn .. => .interrupt
  | .syscallEnter .. | .syscallReturn .. | .exceptionEnter .. | .exceptionReturn .. => .trap
  | .externalCall .. | .externalReturn .. => .call
  | .fault .. => .fault

end Solver.Core
