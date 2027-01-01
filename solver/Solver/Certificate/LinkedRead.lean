import Solver.Certificate.LinkedFlow
import Solver.EndToEnd.ReadOnly

/-! Compare the memory effect of a selected SSA step with a linked
instruction. No matching of registers, outputs or elapsed steps is needed
for this property. Other CPUs and devices are outside the comparison. -/
namespace Solver.Certificate.LinkedRead
open Solver.Core Solver.Machine Solver.EndToEnd
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Effect.Hardware

def Paired (f : Fn) (symbol : String) (addr bias : Nat) (bs : List UInt8) (rank : Nat) : Prop :=
  f.name = symbol ∧ ReadOnly.Verified f ∧ LinkedImage.Verified addr bias bs rank ∧
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (rt : Rt),
    ∃ x, enter f args rt = some x ∧
    let init := setControl (p := DMA.platform p d) s c x
    ∀ (a z : System p d) l, Reachable (Hardware.machine p d b) init a →
      Step (DMA.platform p d) (Hardware.resolve b a c) (Handle p d b) c a l z →
    ∀ (u v : LinkedLeaf.State), LinkedLeaf.done u = false →
      (LinkedLeaf.cpu u).stopped = false → (LinkedLeaf.cpu u).rip.toNat = addr + bias →
      Image.fetch u.memory (addr + bias) bs.length = bs →
      Reachable LinkedLeaf.machine u v →
      ∀ R : PhysicalMemory → X86.Mem → Prop,
        R a.memory (LinkedLeaf.cpu u).mem → R z.memory (LinkedLeaf.cpu v).mem

/-- Reuse a checked binary receipt with exactly the same address, bias,
instruction bytes, lookahead and budget as the proposed SSA pair. -/
theorem compose {f : Fn} {symbol : String} {addr bias rank : Nat} {bs : List UInt8}
    (elf : LinkedImage.Verified addr bias bs rank)
    (ok : (f.name == symbol && ReadOnly.check f) = true) :
    Paired f symbol addr bias bs rank := by
  obtain ⟨name, source⟩ := Bool.and_eq_true_iff.mp ok
  have ro := ReadOnly.verified source
  refine ⟨eq_of_beq name, ro, elf, ?_⟩
  intro p d b c s args rt
  obtain ⟨x, entry, sat⟩ := ro p d b c s args rt
  refine ⟨x, entry, ?_⟩
  intro init a z l reached step u v start live rip code path R before
  have unchanged := (sat.reachPost a reached l z step).1
  have run := elf.1.1 u start live rip code
  rw [unchanged, (run.reachPost v path).1.1]
  exact before

theorem paired {f : Fn} {symbol : String} {addr bias rank : Nat} {bs : List UInt8}
    (ok : (f.name == symbol && ReadOnly.check f && LinkedLeaf.replay (addr + bias) bs rank) = true) :
    Paired f symbol addr bias bs rank := by
  obtain ⟨source, bytes⟩ := Bool.and_eq_true_iff.mp ok
  exact compose (LinkedImage.verified bytes) source

/-- Joint memory-effect certificate for arbitrary finite linked prefixes.
A CALL writes its return slot, so only the strict graph mode qualifies. -/
def FlowPaired (f : Fn) (symbol : String) (addr bias : Nat) (g : LinkedFlow.Code) : Prop :=
  f.name = symbol ∧ ReadOnly.Verified f ∧ LinkedFlow.Verified addr bias g false ∧
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (rt : Rt),
    ∃ x, enter f args rt = some x ∧
    let init := setControl (p := DMA.platform p d) s c x
    ∀ (a z : System p d) l, Reachable (Hardware.machine p d b) init a →
      Step (DMA.platform p d) (Hardware.resolve b a c) (Handle p d b) c a l z →
    ∀ (u v : LinkedFlow.State), LinkedFlow.context u = some false →
      (LinkedFlow.cpu u).stopped = false → (LinkedFlow.cpu u).rip.toNat = addr + bias →
      LinkedFlow.Bound g u.memory → Reachable (LinkedFlow.machine g) u v →
      ∀ R : PhysicalMemory → X86.Mem → Prop,
        R a.memory (LinkedFlow.cpu u).mem → R z.memory (LinkedFlow.cpu v).mem

theorem flowPaired {f : Fn} {symbol : String} {addr bias : Nat} {g : LinkedFlow.Code}
    (ok : (f.name == symbol && ReadOnly.check f && LinkedFlow.check g false (addr + bias)) = true) :
    FlowPaired f symbol addr bias g := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨name, source⟩, bytes⟩ := ok
  have ro := ReadOnly.verified source
  have elf := LinkedFlow.verified (addr := addr) (bias := bias) bytes
  refine ⟨name, ro, elf, ?_⟩
  intro p d b c s args rt
  obtain ⟨x, entry, sat⟩ := ro p d b c s args rt
  refine ⟨x, entry, ?_⟩
  intro init a z l reached step u v start live rip code path R before
  have run := elf.1 u start live rip code
  rw [(sat.reachPost a reached l z step).1, (run.reachPost v path).2.2.1 rfl]
  exact before

end Solver.Certificate.LinkedRead
