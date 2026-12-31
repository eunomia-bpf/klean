import EnvSpec.Asm
import Solver.Isa.AsmDischarge

/-! A binding records the reviewed lowering of a particular site. Its
instruction effect must be justified independently by a proof. -/
namespace EnvSpec

open Klean.Isa

/-- The nonempty decoded sequence or exact instruction word and its
whole-state effect. An empty sequence cannot justify a nonempty template. -/
inductive AsmContract where
  | x86 (first : X86.Instr) (rest : List X86.Instr) (effect : X86.Cpu → X86.Cpu)
      (checked : IsaDischarge.x86 (first :: rest) effect)
  | arm64 (word : BitVec 32) (effect : ArmState → ArmState)
      (checked : IsaDischarge.arm64 word effect)

def AsmContract.target : AsmContract → Asm.Boundary
  | .x86 .. => .x86
  | .arm64 .. => .arm64

/-- A declarative binding table. The compiler's choice of encodings and
registers for this exact key is a trust input. -/
structure AsmEnv where
  bindings : List (Asm.Key × AsmContract)

inductive Asm.Classification where
  | CompilerBarrier
  | IsaDischarged (contract : AsmContract)
  | PrivAsmTCB (reason : PrivAsm)

/-- Equality includes the source, function, location, target, operand types,
constraints, clobbers, flags, successors and text. -/
def AsmEnv.find? (E : AsmEnv) (key : Asm.Key) : Option AsmContract := do
  let (_, c) ← E.bindings.find? fun b => decide (b.1 = key)
  guard (c.target = key.site.boundary)
  return c

/-- Only sequential instruction effects are discharged. The TSO case
deliberately takes precedence over an available sequential certificate. -/
inductive Asm.Scope where
  | sequential | x86TSO

def AsmEnv.classify (E : AsmEnv) (key : Asm.Key) (scope : Asm.Scope) :
    Asm.Classification :=
  match key.site.boundary with
  | .barrier => .CompilerBarrier
  | .trusted why => .PrivAsmTCB why
  | .x86 | .arm64 =>
    match scope with
    | .x86TSO => .PrivAsmTCB .x86TSO
    | .sequential =>
      match E.find? key with
      | some c => .IsaDischarged c
      | none => .PrivAsmTCB .unresolved

/-- Preserve the complete key and reason for each open or trusted site,
including repeated occurrences, in extraction order. -/
def AsmEnv.obligations (E : AsmEnv) (keys : List Asm.Key) (scope : Asm.Scope) :
    List (Asm.Key × PrivAsm) :=
  keys.filterMap fun key =>
    match E.classify key scope with
    | .PrivAsmTCB why => some (key, why)
    | _ => none

theorem AsmEnv.mem_obligations {E : AsmEnv} {keys : List Asm.Key} {scope : Asm.Scope}
    {key : Asm.Key} {why : PrivAsm} :
    (key, why) ∈ E.obligations keys scope ↔
      key ∈ keys ∧ E.classify key scope = .PrivAsmTCB why := by
  rw [obligations, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, eq⟩
    cases h : E.classify k scope <;> simp [h] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨hk, h⟩
  · rintro ⟨hk, h⟩
    exact ⟨key, hk, by rw [h]⟩

def AsmEnv.discharges (E : AsmEnv) (key : Asm.Key) (c : AsmContract) : Prop :=
  E.classify key .sequential = .IsaDischarged c

theorem AsmEnv.exact_binding {E : AsmEnv} {key : Asm.Key} {c : AsmContract}
    (h : E.find? key = some c) :
    (key, c) ∈ E.bindings ∧ key.site.boundary = c.target := by
  simp [AsmEnv.find?, Option.bind_eq_some_iff, guard] at h
  obtain ⟨⟨loc, hf⟩, ht⟩ := h
  have he := List.find?_some hf
  simp only [decide_eq_true_eq] at he
  subst loc
  exact ⟨List.mem_of_find?_eq_some hf, ht.symm⟩

theorem discharges_of_find {E : AsmEnv} {key : Asm.Key} {c : AsmContract}
    (h : E.find? key = some c) : E.discharges key c := by
  unfold AsmEnv.discharges AsmEnv.classify
  rw [h, (AsmEnv.exact_binding h).2]
  cases c <;> rfl

/-- Recover the precise reviewed binding from a successful classification. -/
theorem AsmEnv.binding_of_discharge {E : AsmEnv} {key : Asm.Key} {c : AsmContract}
    (h : E.discharges key c) : (key, c) ∈ E.bindings ∧ key.site.boundary = c.target := by
  apply AsmEnv.exact_binding
  unfold AsmEnv.discharges AsmEnv.classify at h
  cases ht : key.site.boundary <;> cases hf : E.find? key <;> simp_all

theorem AsmEnv.compiler_barrier {key : Asm.Key} (h : key.site.boundary = .barrier)
    (E : AsmEnv) :
    E.classify key .sequential = .CompilerBarrier ∧
    IsaDischarge.x86 [] id ∧ ∀ s : ArmState, run 0 s = s := by
  exact ⟨by simp [AsmEnv.classify, h], IsaDischarge.emptyMemoryClobber, Arm.run_zero⟩

theorem AsmEnv.trusted_not_discharged {key : Asm.Key} {why : PrivAsm}
    (h : key.site.boundary = .trusted why) (E : AsmEnv) (c : AsmContract) :
    ¬ E.discharges key c := by
  simp [AsmEnv.discharges, AsmEnv.classify, h]

theorem AsmEnv.tso {key : Asm.Key} (h : key.site.boundary = .x86) (E : AsmEnv) :
    E.classify key .x86TSO = .PrivAsmTCB .x86TSO := by
  simp [AsmEnv.classify, h]

end EnvSpec

namespace Klean.Isa

open EnvSpec

abbrev asmDischarges := AsmEnv.discharges

theorem asmDischarges_of_find {E : AsmEnv} {key : Asm.Key} {c : AsmContract}
    (h : E.find? key = some c) : asmDischarges E key c := discharges_of_find h

theorem env_discharges_of_find {E : AsmEnv} {key : Asm.Key} {c : AsmContract}
    (h : E.find? key = some c) : E.discharges key c := discharges_of_find h

end Klean.Isa
