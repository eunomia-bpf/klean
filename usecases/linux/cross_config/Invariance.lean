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
  -- A guard borrows the IRQ token without changing the interrupt state.
  let acts := trace.flatMap fun a =>
    if a == "requires:irq" then ["rel:irq", "acq:irq"] else [a]
  ⟨1, 0, [], (acts.map fun a => (0, rename a)) ++ [(0, "ret")]⟩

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

def rawIrqsave (body : Trace) := irq (raw body)

def spinIrqsave (rt : Bool) (body : Trace) :=
  if rt then spin rt body else irq (spin rt body)

theorem raw_irqsave_guard (rt : Bool) : Certified rt (rawIrqsave ["requires:irq"]) := by
  apply certify
  cases rt <;> decide

theorem spin_irqsave_balanced (rt : Bool) : Certified rt (spinIrqsave rt []) := by
  apply certify
  cases rt <;> decide

theorem spin_irqsave_guard (rt : Bool) :
    Certified rt (spinIrqsave rt ["requires:irq"]) ↔ rt = false := by
  cases rt
  · exact iff_of_true (certify (by decide)) rfl
  · refine iff_of_false (fun h => ?_) (by decide)
    have bad : foldEffects (project "irq" (spinIrqsave true ["requires:irq"])) [0] [] =
        none := by decide
    cases bad.symm.trans (sound h "irq" (by decide)).2

theorem spin_then_raw_irqsave (rt : Bool) :
    Certified rt (spin rt (rawIrqsave ["requires:irq"])) := by
  apply certify
  cases rt <;> decide

theorem raw_irqsave_then_spin (rt : Bool) :
    Certified rt (rawIrqsave (spin rt [])) ↔ rt = false := by
  cases rt
  · exact iff_of_true (certify (by decide)) rfl
  · exact iff_of_false (reject "raw" (by decide) (by decide)) (by decide)

def probes (rt : Bool) : List (String × Trace) :=
  [("spin_then_raw", spin rt (raw [])), ("raw_then_spin", raw (spin rt [])),
   ("irq_then_spin", irq (spin rt [])), ("raw_sleep", raw ["sleep"]),
   ("raw_irqsave_guard", rawIrqsave ["requires:irq"]),
   ("spin_irqsave_guard", spinIrqsave rt ["requires:irq"]),
   ("spin_then_raw_irqsave", spin rt (rawIrqsave ["requires:irq"])),
   ("raw_irqsave_then_spin", rawIrqsave (spin rt []))]

def findings (rt : Bool) : List (String × List String × List String) :=
  (probes rt).map fun (name, t) =>
    let conflicts := (atomicKinds rt).filter fun k => !foldExcludes (project k t) [0] []
    let before := t.takeWhile (· != "requires:irq")
    let held := (foldEffects (project "irq" before) [0] []).getD []
    let missing := t.contains "requires:irq" && !held.contains "spinlock"
    (name, conflicts, if missing then ["irq"] else [])

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in [``sound, ``certify, ``reject, ``spin_then_raw, ``raw_then_spin,
            ``irq_then_spin, ``raw_sleep, ``raw_irqsave_guard, ``spin_irqsave_balanced,
            ``spin_irqsave_guard, ``spin_then_raw_irqsave, ``raw_irqsave_then_spin] do
    unless Klean.constantOk env c do throwError "AxiomGate failed on {c}"

end LinuxLocks
