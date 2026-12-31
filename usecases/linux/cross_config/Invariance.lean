import Klean.Flow
import Klean.AxiomGate

namespace LinuxLocks
open Klean.Flow

/- The probes use one straight-line block and at most one resource of each
kind. Project each atomic kind separately onto Flow's exclusion token so
releasing the inner lock never clears an outer lock of a different kind. -/
abbrev Trace := List String

def project (kind : String) (trace : Trace) : Cfg :=
  let rename := fun (a : String) =>
    if a == "acq:" ++ kind then "acq:spinlock"
    else if a == "rel:" ++ kind then "rel:spinlock"
    else a
  ⟨1, 0, [], (trace.map fun a => (0, rename a)) ++ [(0, "ret")]⟩

def atomicKinds (rt : Bool) : List String :=
  if rt then ["raw", "irq"] else ["raw", "irq", "plain"]

def Certified (rt : Bool) (t : Trace) : Prop :=
  ∀ k ∈ atomicKinds rt, ∃ inv, checkInv (project k t) inv = true

theorem sound {rt : Bool} {t : Trace} (h : Certified rt t)
    (k : String) (hk : k ∈ atomicKinds rt) :
    foldExcludes (project k t) [0] [] = true ∧
    foldEffects (project k t) [0] [] = some [] := by
  obtain ⟨inv, hv⟩ := h k hk
  have hs := checkInv_sound _ inv hv 0 [0] [] (.here 0) Nat.zero_lt_one
    (checkInv_entry _ _ hv)
  have hex : isExit (project k t) 0 = true := by
    simp [isExit, actionsAt, project]
  obtain ⟨_, hf, rfl⟩ := hs.2.2 hex
  exact ⟨hs.2.1, hf⟩

def passes (rt : Bool) (t : Trace) : Bool :=
  (atomicKinds rt).all fun k => checkInv (project k t) #[some []]

theorem certify {rt : Bool} {t : Trace} (h : passes rt t = true) : Certified rt t :=
  fun k hk => ⟨_, List.all_eq_true.mp h k hk⟩

theorem reject {rt : Bool} {t : Trace} (k : String) (hk : k ∈ atomicKinds rt)
    (bad : foldExcludes (project k t) [0] [] = false) : ¬ Certified rt t := by
  intro h
  exact Bool.false_ne_true (bad.symm.trans (sound h k hk).1)

def raw (body : Trace) : Trace := ["acq:raw"] ++ body ++ ["rel:raw"]
def irq (body : Trace) : Trace := ["acq:irq"] ++ body ++ ["rel:irq"]
def spin (rt : Bool) (body : Trace) : Trace :=
  (if rt then ["sleep"] else []) ++ ["acq:plain"] ++ body ++ ["rel:plain"]

theorem spin_then_raw (rt : Bool) : Certified rt (spin rt (raw [])) := by
  apply certify
  cases rt <;> decide

theorem raw_then_spin (rt : Bool) : Certified rt (raw (spin rt [])) ↔ rt = false := by
  cases rt
  · exact iff_of_true (certify (by decide)) rfl
  · exact iff_of_false (reject "raw" (by decide) (by decide)) (by decide)

theorem irq_then_spin (rt : Bool) : Certified rt (irq (spin rt [])) ↔ rt = false := by
  cases rt
  · exact iff_of_true (certify (by decide)) rfl
  · exact iff_of_false (reject "irq" (by decide) (by decide)) (by decide)

theorem raw_sleep (rt : Bool) : ¬ Certified rt (raw ["sleep"]) := by
  cases rt <;> exact reject "raw" (by decide) (by decide)

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in [``sound, ``certify, ``reject, ``spin_then_raw, ``raw_then_spin,
            ``irq_then_spin, ``raw_sleep] do
    unless Klean.constantOk env c do throwError "AxiomGate failed on {c}"

end LinuxLocks
