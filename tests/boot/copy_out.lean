import Solver.EndToEnd.CopyOut

namespace CopyOutCheck
open Solver.Core Solver.Machine Solver.Certificate Solver.EndToEnd Solver.EndToEnd.CopyOut
open Solver.EndToEnd.TranslatedPort (Live Sink Calls cache output)

def data : List UInt8 := [104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 10]

-- The user buffer crosses a page boundary between two nonadjacent frames.
def source_window : UserCopy.Window :=
  ⟨0xffa, fun v => if v.addr < 0x1000 then some (v.addr - 0x700) else some (v.addr - 0xb00),
    fun _ => none, fun _ _ => true⟩

def kernel_window : UserCopy.Window :=
  ⟨0x2000, fun v => some (v.addr - 0x1900), fun _ => none, fun _ _ => true⟩

def q : UserCopy.Request := ⟨source_window, kernel_window⟩

-- `rep movsb`, one exception record, `out dx, al` and the buffer data.
def memory : PhysicalMemory := fun a =>
  if a = 0x100 then 0xf3
  else if a = 0x101 then 0xa4
  else if a = 0x200 then 0xee
  else if 32 ≤ a ∧ a < 44 then
    [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0][a.toNat - 32]?.getD 0
  else if 0x8fa ≤ a ∧ a < 0x900 then data[a.toNat - 0x8fa]?.getD 0
  else if 0x500 ≤ a ∧ a < 0x506 then data[a.toNat - 0x500 + 6]?.getD 0
  else 0

def site : UserCopy.Site := ⟨16, 0x100, 32, 32, 5, 44, 1, 0, 0⟩

theorem checked : Certified site 0x7000 0x200 memory :=
  certified (UserCopy.verified (by rfl) (by decide +kernel) (by decide)) (by decide)
    (by decide +kernel)

theorem apart : UserCopy.Safe q 12 := by
  have distinct : ∀ j < 12, ∀ i < j,
      q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by
    decide +kernel
  refine ⟨by decide, by decide, fun i j d lt hj h => ?_⟩
  rw [← h]
  exact distinct j hj i lt

-- The sender uses its own tables, not those of the copy.
def pages : PageTable := fun v =>
  if v.addr = 0x7000 then some 0x200 else some (v.addr - 0x1900)

def init (m : PhysicalMemory) : LinkedPort.System LinkedLeaf.platform :=
  { cpus := fun _ => ⟨⟨{}, .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩,
      false, fun _ => none, ()⟩
    memory := m, memorySys := (), devices := fun _ => ⟨fun _ _ => 0, 0, 0, true⟩
    irq := (), iommu := (), bus := [] }

theorem live (m : PhysicalMemory) : Live pages (init m) 0 0x7000 0x200 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  rfl

theorem alias (m : PhysicalMemory) :
    Alias pages (fun _ _ => true) (cache (init m) 0) 0x2000 q.dst 12 := by
  refine ⟨by decide, fun j hj b h => ⟨?_, rfl⟩⟩
  have same : ∀ k < 12,
      (MMU.translate pages (fun _ => none) ⟨(0x2000+k).toUInt64⟩).1 = q.dst.resolve k := by
    decide +kernel
  exact (same j hj).trans h

-- The port sees the user bytes, and no trace with another first byte.
example (s : Memory.State LinkedLeaf.platform .sc) (start : s.memory = memory)
    (cfg : DeviceConfig) (port : UInt16) (sink : Sink cfg port) :
    let z := init (UserCopy.run q memory 12).ram
    Calls pages (fun _ _ => true) cfg 0 0 0x7000 port 0x2000 z (data.map (output 0 port)) ∧
    ¬ Calls pages (fun _ _ => true) cfg 0 0 0x7000 port 0x2000 z
      ((0 :: data.tail).map (output 0 port)) := by
  intro z
  obtain ⟨bs, read, _, _, sent⟩ := checked LinkedLeaf.platform s 0 q 12 start (by decide) apart
    (by decide +kernel) (by unfold UserCopy.Protected; decide +kernel)
    (by unfold UserCopy.Protected; decide +kernel) (by unfold UserCopy.Protected; decide +kernel)
  obtain rfl : bs = data := Option.some.inj
    (read.symm.trans (show source q memory 12 = some data by decide +kernel))
  have iff := sent _ z pages (fun _ _ => true) cfg 0 port 0x2000 rfl (live _) sink (alias _)
  refine ⟨(iff _ (by simp [data])).mpr rfl, fun h => ?_⟩
  have head := congrArg List.head? ((iff _ (by simp [data])).mp h)
  simp [data, output] at head

#guard source q memory 12 == some data
#guard (source q memory 12) != TranslatedPort.buffer pages (fun _ _ => true) memory
  (fun _ => none) 0x2000 12

end CopyOutCheck
