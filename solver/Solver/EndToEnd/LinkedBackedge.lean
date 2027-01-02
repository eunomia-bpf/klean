import Solver.Certificate.LinkedGraph

/-! Taken backward branches into a loop header. A checked step that
lands strictly behind its own RIP, followed by a non-branching
scalar header instruction, retires two steps on the same CPU and
loaded store: memory and the RAM view are preserved, and the header
lands at its fall-through RIP, still live. The header's own effect
is left to its frame theorem; no fresh initial state is assumed. -/
namespace Solver.EndToEnd.LinkedBackedge
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock
open Solver.EndToEnd.LinkedGraph
open Solver.Isa.Jit.Expansion.X64 (fetch)

variable {p : Platform} {i : CpuId} {g : Table} {cut : Cut}

theorem backedge_header {s t u : State p} {l : Label}
    (ok : Good g s i)
    (step : (machine p i g true).step s l t)
    (back : (cpu t i).rip.toNat < (cpu s i).rip.toNat)
    (headerScalar : ∀ b a, ((cpu t i).rip, b) ∈ g → decodeNode b = some a →
      ∃ a', a = .scalar a' ∧ a'.terminal = false)
    (headerStep : (machine p i g true).step t .tau u) :
    (cpu u i).mem = (cpu s i).mem ∧ u.memory = s.memory ∧
    (cpu t i).rip.toNat < (cpu s i).rip.toNat ∧
    ∃ b a', ((cpu t i).rip, b) ∈ g ∧ decodeNode b = some (.scalar a') ∧
      a'.terminal = false ∧
      (cpu u i).rip = (cpu t i).rip + BitVec.ofNat 64 b.length ∧
      (cpu u i).stopped = false := by
  obtain ⟨goodT, memT, ramT, _⟩ := advance ok step
  obtain ⟨_, more, b, a, mem, dec, check, hu⟩ := checked_step goodT headerStep
  obtain ⟨a', rfl, hterm⟩ := headerScalar b a mem dec
  obtain ⟨_, memU, ramU, _⟩ := advance goodT headerStep
  have live : (cpu t i).stopped = false := (goodT.2.2.2 more).1
  have legal : a'.op.lockIllegal = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp check).2
  obtain ⟨same, next⟩ := Action.frame a' b.length (cpu t i) live legal
  obtain ⟨ripEq, stopped⟩ := next hterm
  refine ⟨?_, ?_, back, b, a', mem, dec, hterm, ?_, ?_⟩
  · rw [hu]; simp only [cpu_install, Node.run]; rw [same, memT]
  · rw [ramU, ramT]
  · rw [hu]; simp only [cpu_install, Node.run]; exact ripEq
  · rw [hu]; simp only [cpu_install, Node.run]; exact stopped

/-- The header step exists whenever the invocation has not ended. -/
theorem backedge_header_step {s t : State p}
    (ok : Good g s i)
    (step : (machine p i g true).step s l t)
    (back : (cpu t i).rip.toNat < (cpu s i).rip.toNat)
    (more : code t i ≠ [])
    (headerScalar : ∀ b a, ((cpu t i).rip, b) ∈ g → decodeNode b = some a →
      ∃ a', a = .scalar a' ∧ a'.terminal = false) :
    ∃ u, (machine p i g true).step t .tau u ∧
      (cpu u i).mem = (cpu s i).mem ∧ u.memory = s.memory ∧
      (cpu t i).rip.toNat < (cpu s i).rip.toNat ∧
      ∃ b a', ((cpu t i).rip, b) ∈ g ∧ decodeNode b = some (.scalar a') ∧
        a'.terminal = false ∧
        (cpu u i).rip = (cpu t i).rip + BitVec.ofNat 64 b.length ∧
        (cpu u i).stopped = false := by
  obtain ⟨goodT, _, _, _⟩ := advance ok step
  obtain ⟨u, headerStep⟩ := progress goodT more
  exact ⟨u, headerStep, backedge_header ok step back headerScalar headerStep⟩

end Solver.EndToEnd.LinkedBackedge
