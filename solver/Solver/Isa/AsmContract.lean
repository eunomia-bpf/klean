import EnvSpec.Asm
import Solver.Isa.AsmDischarge

namespace EnvSpec
open Klean.Isa

/-- Nonempty code and a checked whole-state effect. -/
inductive AsmContract where
  | x86 (first : X86.Instr) (rest : List X86.Instr) (effect : X86.Cpu → X86.Cpu)
      (checked : IsaDischarge.x86 (first :: rest) effect)
  | arm64 (word : BitVec 32) (effect : ArmState → ArmState)
      (checked : IsaDischarge.arm64 word effect)

def AsmContract.target : AsmContract → Asm.Boundary
  | .x86 .. => .x86
  | .arm64 .. => .arm64

/-- The compiler's allocation for each exact key remains a trust input. -/
structure AsmEnv where bindings : List (Asm.Key × AsmContract)

inductive Asm.Classification where
  | CompilerBarrier | IsaDischarged (contract : AsmContract) | PrivAsmTCB (reason : PrivAsm)
inductive Asm.Scope where | sequential | x86TSO

variable {E : AsmEnv} {key : Asm.Key} {c : AsmContract} {why : PrivAsm}
namespace AsmEnv
def find? (E : AsmEnv) (key : Asm.Key) : Option AsmContract := do
  let (_, c) ← E.bindings.find? fun b => decide (b.1 = key)
  guard (c.target = key.site.boundary)
  return c

/-- A sequential certificate cannot discharge TSO. -/
def classify (E : AsmEnv) (key : Asm.Key) (scope : Asm.Scope) : Asm.Classification :=
  match key.site.boundary, scope with
  | .barrier, _ => .CompilerBarrier
  | .trusted why, _ => .PrivAsmTCB why
  | _, .x86TSO => .PrivAsmTCB .x86TSO
  | _, .sequential => ((E.find? key).map .IsaDischarged).getD (.PrivAsmTCB .unresolved)

def obligations (E : AsmEnv) (keys : List Asm.Key) (scope : Asm.Scope) :=
  keys.filterMap fun key => match E.classify key scope with
    | .PrivAsmTCB why => some (key, why)
    | _ => none

theorem mem_obligations {keys : List Asm.Key} {scope : Asm.Scope} :
    (key, why) ∈ E.obligations keys scope ↔ key ∈ keys ∧ E.classify key scope = .PrivAsmTCB why := by
  simp only [obligations, List.mem_filterMap]
  grind

def discharges (E : AsmEnv) (key : Asm.Key) (c : AsmContract) : Prop :=
  E.classify key .sequential = .IsaDischarged c

theorem exact_binding (h : E.find? key = some c) :
    (key, c) ∈ E.bindings ∧ key.site.boundary = c.target := by
  simp [find?, Option.bind_eq_some_iff, guard] at h
  obtain ⟨⟨loc, hf⟩, ht⟩ := h
  have he := List.find?_some hf
  exact ⟨(of_decide_eq_true he : loc = key) ▸ List.mem_of_find?_eq_some hf, ht.symm⟩

theorem binding_of_discharge (h : E.discharges key c) :
    (key, c) ∈ E.bindings ∧ key.site.boundary = c.target := by
  apply exact_binding
  cases ht : key.site.boundary <;> cases hf : E.find? key <;> simp_all [discharges, classify]

theorem compiler_barrier (h : key.site.boundary = .barrier) (E : AsmEnv) :
    E.classify key .sequential = .CompilerBarrier ∧
    IsaDischarge.x86 [] id ∧ ∀ s : ArmState, run 0 s = s :=
  ⟨by simp [classify, h], IsaDischarge.emptyMemoryClobber, Arm.run_zero⟩

theorem trusted_not_discharged (h : key.site.boundary = .trusted why) (E : AsmEnv)
    (c : AsmContract) : ¬ E.discharges key c := by simp [discharges, classify, h]

theorem tso (h : key.site.boundary = .x86) (E : AsmEnv) :
    E.classify key .x86TSO = .PrivAsmTCB .x86TSO := by simp [classify, h]
end AsmEnv

theorem discharges_of_find (h : E.find? key = some c) : E.discharges key c := by
  have ht := (AsmEnv.exact_binding h).2
  cases c <;> simp [AsmEnv.discharges, AsmEnv.classify, ht, AsmContract.target, h]
end EnvSpec

namespace Klean.Isa
open EnvSpec
abbrev asmDischarges := EnvSpec.AsmEnv.discharges
variable {E : AsmEnv} {key : Asm.Key} {c : AsmContract}
theorem asmDischarges_of_find (h : E.find? key = some c) : asmDischarges E key c := discharges_of_find h
theorem env_discharges_of_find (h : E.find? key = some c) : E.discharges key c := discharges_of_find h
end Klean.Isa
