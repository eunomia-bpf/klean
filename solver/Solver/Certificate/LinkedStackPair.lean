import Solver.Certificate.LinkedStack
import Solver.CallGraph.ReadOnly

/-! Compare a selected SSA step, including a transfer to or from a
checked symbolic import, with any finite linked prefix. The observation
is a byte outside the reported stack window. -/
namespace Solver.Certificate.LinkedStack
open Solver.Core Solver.Machine Solver.CallGraph Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

/-- Both byte-frame and value certificates start from the emitted entry
block with actual arguments. A missing entry never satisfies the claim. -/
def AtEntry (f : Fn) (args : List Word) (rt : Rt) (claim : Control → Prop) : Prop :=
  ∃ x, enter f args rt = some x ∧ claim x

def Paired (img : ReadOnly.Image) (index : Nat) (symbol : String)
    (addr bias : Nat) (g : Graph) (peak : Nat) : Prop :=
  Verified addr bias g peak false ∧
  ∃ body, img.lookup index = some body ∧ body.fn.name = symbol ∧
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : ReadOnly.State p d) (args : List Word) (rt : Rt),
    AtEntry body.fn args rt fun x =>
    ∀ (a z : ReadOnly.State p d) l,
      Reachable (ReadOnly.machine img p d b c) (ReadOnly.switch s c ⟨index, []⟩ x) a →
      (Solver.EndToEnd.SSA.selected (p := ReadOnly.stacked p) (d := d) b c a l z ∨
        ReadOnly.Transfer img c a l z) →
    ∀ u v : State, context u = some initial → (cpu u).stopped = false →
      (cpu u).rip.toNat = addr + bias → LinkedFlow.Bound (code g) u.memory →
      Reachable (machine g) u v →
    ∀ off, below peak off = false →
      let q := (cpu u).regs.get .rsp + off
      ∀ R : PhysicalMemory → BitVec 8 → Prop,
        R a.memory ((cpu u).mem.read q) → R z.memory ((cpu v).mem.read q)

theorem paired {img : ReadOnly.Image} {index addr bias peak : Nat} {symbol : String} {g : Graph}
    (ssa : ReadOnly.Verified img)
    (ok : ((img.lookup index).any (fun b => b.fn.name == symbol) &&
      check g peak false (addr + bias)) = true) : Paired img index symbol addr bias g peak := by
  obtain ⟨name, proof⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨body, lookup, same⟩ := (Option.any_eq_true _ _).mp name
  have elf := verified (addr := addr) (bias := bias) proof
  refine ⟨elf, body, lookup, beq_iff_eq.mp same, ?_⟩
  intro p d b c s args rt
  obtain ⟨x, start, sat⟩ := ssa index body lookup p d b c s args rt
  refine ⟨x, start, ?_⟩
  intro a z l path step u v ctx live rip bytes run off outside q R before
  have linked := elf.1 u ctx live rip bytes
  dsimp only [q]
  rw [(sat.reachPost a path l z step).1, (linked.reachPost v run).2.2.1 off outside]
  exact before

end Solver.Certificate.LinkedStack
