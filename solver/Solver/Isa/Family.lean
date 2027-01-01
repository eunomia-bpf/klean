import Solver.Isa.Retirement

/-! A CPU may retire different instructions with data-dependent labels.
A pending compiler marker is shared across choices. Selecting a different
instruction cannot skip it. Instruction selection itself remains external. -/
namespace Solver.Isa.Retirement
open Solver.Core EnvSpec

variable {p : Platform} {ι : Type}

def family (sites : ι → Asm.Site) (i : CpuId) (ops : ι → Action p) :
    MachineSemantics (platform p) where
  step s l t := ∃ k, (machine (sites k) i (ops k)).step s l t

theorem member_steps (sites : ι → Asm.Site) (i : CpuId) (ops : ι → Action p)
    (k : ι) {s t : State p} {tr : Trace}
    (path : Steps (machine (sites k) i (ops k)) s tr t) :
    Steps (family sites i ops) s tr t := by
  induction path with
  | refl => exact .refl _
  | step h _ ih => exact .step ⟨k, h⟩ ih

/-- Each completed trace splits into issue events and exactly the requested
compiler markers, even when the next instruction uses a different site. -/
theorem family_trace (sites : ι → Asm.Site) (i : CpuId) (ops : ι → Action p)
    {s t : State p} {tr : Trace} (path : Steps (family sites i ops) s tr t)
    (done : pending t i = false) :
    ∃ keys : List ι, tr = (if pending s i then [.vis (.fence i .compilerBarrier)] else []) ++
      keys.flatMap (fun k => siteTrace (sites k) i (ops k).label) := by
  induction path with
  | refl => exact ⟨[], by simp [done]⟩
  | step h _ ih =>
    obtain ⟨keys, eq⟩ := ih done
    obtain ⟨k, step⟩ := h
    simp only [machine] at step
    split at step
    · next due =>
      obtain ⟨mem, rfl, rfl⟩ := step
      exact ⟨keys, by rw [eq, ite_eq_left due]; simp [marker, mem, pending, put, replaceCpu]⟩
    · next free =>
      obtain ⟨_, rfl, b, _, rfl⟩ := step
      refine ⟨k :: keys, ?_⟩
      rw [eq, ite_eq_right free, List.flatMap_cons]
      cases mem : (sites k).clobbers.contains "memory" <;>
        simp only [siteTrace, marker, pending, put, replaceCpu, mem, ite_true] <;> rfl

def familySim (sites : ι → Asm.Site) (i : CpuId) {actual spec : ι → Action p}
    (label : ∀ k, (actual k).label = (spec k).label)
    (ready : ∀ k q, (actual k).ready q → (spec k).ready q)
    (effect : ∀ k a b, (actual k).effect a b → (spec k).effect a b) :
    ForwardSim (family sites i actual) (family sites i spec) some where
  rel := Eq
  sim := by
    rintro s l t _ rfl ⟨k, h⟩
    obtain ⟨_, path, rfl⟩ :=
      (Retirement.refine (sites k) i (a := actual k) (b := spec k)
        (label k) (ready k) (effect k)).sim s l t s rfl h
    exact ⟨_, member_steps sites i spec k path, rfl⟩

/-- Fetch chooses the matching word in the instruction family. -/
def armFamilySim (p : Platform) (sites : ι → Asm.Site) (i : CpuId)
    (word : ι → BitVec 32) (f : ι → ArmState → ArmState)
    (checked : ∀ k, Klean.Isa.IsaDischarge.arm64 (word k) (f k)) :
    ForwardSim (family sites i (fun k => armAction p (word k) stepi))
      (family sites i (fun k => armAction p (word k) (f k))) some :=
  familySim sites i (fun _ => rfl) (fun _ _ => id) (by
    rintro k a _ ⟨live, fetch, rfl⟩
    refine ⟨live, fetch, ?_⟩
    rw [(Klean.Isa.IsaDischarge.arm64_step (checked k) a.isa live fetch).1])

end Solver.Isa.Retirement
