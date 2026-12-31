import Klean.Flow
import Klean.AxiomGate

namespace LinuxLocks
open Klean.Flow

/- The probes use one straight-line block and at most one lock of each
kind. Project each atomic kind separately onto Flow's exclusion token so
releasing the inner lock never clears an outer lock of a different kind. -/
abbrev Trace := List String

/-- Flow tracks a single IRQ token. Only the outermost pair changes the
mask. Keep unmatched releases visible so the balance check rejects them. -/
def irqTransitions (depth : Nat) : Trace → Trace
  | [] => []
  | a :: rest =>
    if a == "acq:irq" then
      (if depth == 0 then [a] else []) ++ irqTransitions (depth + 1) rest
    else if a == "rel:irq" then
      (if depth ≤ 1 then [a] else []) ++ irqTransitions (depth - 1) rest
    else a :: irqTransitions depth rest

def project (kind : String) (trace : Trace) : Cfg :=
  let rename := fun (a : String) =>
    if a == "acq:" ++ kind then "acq:spinlock"
    else if a == "rel:" ++ kind then "rel:spinlock"
    else a
  -- A guard borrows the IRQ token without changing the interrupt state.
  let acts := (irqTransitions 0 trace).flatMap fun a =>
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

theorem rejectGuard {rt : Bool} {t : Trace}
    (bad : foldEffects (project "irq" t) [0] [] = none) : ¬ Certified rt t := by
  intro h
  have hk : "irq" ∈ atomicKinds rt := by cases rt <;> decide
  cases bad.symm.trans (sound h "irq" hk).2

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
  · exact iff_of_false (rejectGuard (by decide)) (by decide)

theorem spin_then_raw_irqsave (rt : Bool) :
    Certified rt (spin rt (rawIrqsave ["requires:irq"])) := by
  apply certify
  cases rt <;> decide

theorem raw_irqsave_then_spin (rt : Bool) :
    Certified rt (rawIrqsave (spin rt [])) ↔ rt = false := by
  cases rt
  · exact iff_of_true (certify (by decide)) rfl
  · exact iff_of_false (reject "raw" (by decide) (by decide)) (by decide)

def nestedGuards (rt : Bool) : Trace :=
  spinIrqsave rt (rawIrqsave ["requires:irq"] ++ ["requires:irq"])

-- The first guard succeeds on both layouts. The second depends on the
-- outer lock, since the inner restore reinstates the incoming mask.
theorem inner_guard (rt : Bool) :
    Certified rt (spinIrqsave rt (rawIrqsave ["requires:irq"])) := by
  apply certify
  cases rt <;> decide

theorem spin_irqsave_then_raw_irqsave (rt : Bool) :
    Certified rt (nestedGuards rt) ↔ rt = false := by
  cases rt
  · exact iff_of_true (certify (by decide)) rfl
  · exact iff_of_false (rejectGuard (by decide)) (by decide)

def restoreThenEnable : Trace := irq (rawIrqsave [] ++ ["requires:irq"]) ++ ["sleep"]

theorem irq_then_raw_irqsave (rt : Bool) : Certified rt restoreThenEnable := by
  apply certify
  cases rt <;> decide

theorem spin_after_raw_irqrestore (rt : Bool) :
    Certified rt (irq (rawIrqsave [] ++ spin rt [])) ↔ rt = false := by
  cases rt
  · exact iff_of_true (certify (by decide)) rfl
  · exact iff_of_false (reject "irq" (by decide) (by decide)) (by decide)

def probes (rt : Bool) : List (String × Trace) :=
  [("spin_then_raw", spin rt (raw [])), ("raw_then_spin", raw (spin rt [])),
   ("irq_then_spin", irq (spin rt [])), ("raw_sleep", raw ["sleep"]),
   ("raw_irqsave_guard", rawIrqsave ["requires:irq"]),
   ("spin_irqsave_guard", spinIrqsave rt ["requires:irq"]),
   ("spin_then_raw_irqsave", spin rt (rawIrqsave ["requires:irq"])),
   ("raw_irqsave_then_spin", rawIrqsave (spin rt [])),
   ("spin_irqsave_then_raw_irqsave", nestedGuards rt),
   ("irq_then_raw_irqsave", restoreThenEnable),
   ("spin_after_raw_irqrestore", irq (rawIrqsave [] ++ spin rt []))]

def missingGuard (t : Trace) : Bool :=
  t.zipIdx.any fun (a, i) =>
    a == "requires:irq" &&
      !((foldEffects (project "irq" (t.take i)) [0] []).getD []).contains "spinlock"

def findings (rt : Bool) : List (String × List String × List String) :=
  (probes rt).map fun (name, t) =>
    let conflicts := (atomicKinds rt).filter fun k => !foldExcludes (project k t) [0] []
    (name, conflicts, if missingGuard t then ["irq"] else [])

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in [``sound, ``certify, ``reject, ``spin_then_raw, ``raw_then_spin,
            ``irq_then_spin, ``raw_sleep, ``raw_irqsave_guard, ``spin_irqsave_balanced,
            ``spin_irqsave_guard, ``spin_then_raw_irqsave, ``raw_irqsave_then_spin,
            ``rejectGuard, ``inner_guard, ``spin_irqsave_then_raw_irqsave,
            ``irq_then_raw_irqsave, ``spin_after_raw_irqrestore] do
    unless Klean.constantOk env c do throwError "AxiomGate failed on {c}"

end LinuxLocks
