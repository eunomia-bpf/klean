import Solver.EndToEnd.TranslatedBlock

namespace TranslatedPortCheck
open Solver.Core Solver.Machine Solver.Certificate Solver.EndToEnd.TranslatedPort

def data : List UInt8 := "hello world\n".toUTF8.data.toList

-- A virtual buffer spans two nonadjacent physical pages.
def pages : PageTable := fun v =>
  if v.addr = 0x7000 then some 0x3000
  else if v.addr < 0x1000 then some (v.addr + 0x8000)
  else if v.addr < 0x2000 then some (v.addr + 0x4000)
  else none

def memory : PhysicalMemory := fun a =>
  if a = 0x3000 then 0xee
  else if a ≥ 0x8ffa then data[a.toNat - 0x8ffa]?.getD 0
  else if a ≥ 0x5000 then data[a.toNat - 0x5000 + 6]?.getD 0
  else 0

def readable (_ : VirtAddr) (pa : PhysAddr) : Bool := pa ≥ 0x5000

def init : LinkedPort.System LinkedLeaf.platform :=
  { cpus := fun _ => ⟨⟨{}, .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩,
      false, fun _ => none, ()⟩
    memory, memorySys := (), devices := fun _ => ⟨fun _ _ => 0, 0, 0, true⟩
    irq := (), iommu := (), bus := [] }

theorem live : Live pages init 0 0x7000 0x3000 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  rfl

-- The register address comes from the caller's device pack.
example (cfg : DeviceConfig) (port : UInt16) (sink : Sink cfg port) :
    Calls pages readable cfg 0 0 0x7000 port 0xffa init (data.map (output 0 port)) := by
  apply (stream live (by decide) (by rfl) sink _).mpr
  rw [List.length_map, show buffer pages readable init.memory (cache init 0) 0xffa data.length =
    some data by decide +kernel]
  rfl

#guard (buffer pages readable memory (fun _ => none) 0xffa 12) == some data
#guard (buffer pages (fun v _ => v < 0x1000) memory (fun _ => none) 0xffa 12).isNone
#guard (buffer pages readable memory (fun _ => none) 0x1fff 2).isNone
#guard (buffer (fun _ => some 0x5000) readable memory (fun _ => none) (2^64-1) 2).isNone

-- A stale entry overrides the walk. Invalidating it restores the byte.
def stale : Tlb := fun v => if v.addr = 0x1000 then some 0x8ffa else none
#guard buffer pages readable memory stale 0xffa 12 != some data
#guard buffer pages readable memory (MMU.invlpg stale ⟨0x1000⟩) 0xffa 12 == some data

end TranslatedPortCheck
