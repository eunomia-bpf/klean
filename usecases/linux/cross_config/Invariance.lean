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
    if a == "mask:irq" then
      (if depth == 0 then ["acq:irq"] else []) ++ irqTransitions 1 rest
    else if a == "enable:irq" then
      (if depth == 0 then [] else ["rel:irq"]) ++ irqTransitions 0 rest
    else if a == "acq:irq" then
      (if depth == 0 then [a] else []) ++ irqTransitions (depth + 1) rest
    else if a == "rel:irq" then
      (if depth ≤ 1 then [a] else []) ++ irqTransitions (depth - 1) rest
    else a :: irqTransitions depth rest

def project (kind : String) (trace : Trace) (masked : Bool := false) : Cfg :=
  let rename := fun (a : String) =>
    if a == "acq:" ++ kind then "acq:spinlock"
    else if a == "rel:" ++ kind then "rel:spinlock"
    else a
  -- A guard borrows the IRQ token without changing the interrupt state.
  let acts := (irqTransitions (if masked then 1 else 0) trace).flatMap fun a =>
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

def irqGuard (rt plain save : Bool) : Trace :=
  let guard := ["requires:irq"]
  if save then
    if plain then spinIrqsave rt guard else rawIrqsave guard
  else if plain && rt then spin rt guard
  else ["mask:irq"] ++ (if plain then spin rt guard else raw guard) ++ ["enable:irq"]

theorem raw_irq_guard (rt : Bool) : Certified rt (irqGuard rt false false) := by
  apply certify
  cases rt <;> decide

theorem spin_irq_guard (rt : Bool) : Certified rt (irqGuard rt true false) ↔ rt = false := by
  cases rt
  · exact iff_of_true (certify (by decide)) rfl
  · exact iff_of_false (rejectGuard (by decide)) (by decide)

/- Replay the same four guarded calls with IRQs masked by the caller.
The IRQ projection uses Flow's exclusion token for that incoming mask.
An unconditional enable loses it. An RT ordinary lock preserves it but
can block before the guard. Neither case admits a preserving certificate. -/
def maskedCfg (rt plain save : Bool) := project "irq" (irqGuard rt plain save) true

theorem masked_effects (rt plain save : Bool) :
    let g := maskedCfg rt plain save
    foldEffects g [0] ["spinlock"] = some (if save || (rt && plain) then ["spinlock"] else []) ∧
    foldExcludes g [0] ["spinlock"] = !(rt && plain) := by
  cases rt <;> cases plain <;> cases save <;> decide

theorem masked_preservation (rt plain save : Bool) :
    (∃ inv, checkInvH (maskedCfg rt plain save) inv ["spinlock"] = true) ↔
    save = true ∧ (rt && plain) = false := by
  constructor
  · rintro ⟨inv, h⟩
    have hs := checkInvH_sound _ inv _ h 0 [0] _ (.here 0) Nat.zero_lt_one
      (checkInvH_entry _ _ _ h)
    have exit : isExit (maskedCfg rt plain save) 0 = true := by
      simp [isExit, actionsAt, maskedCfg, project]
    obtain ⟨_, hf, rfl⟩ := hs.2.2 exit
    obtain ⟨effect, excl⟩ := masked_effects rt plain save
    have safe : (rt && plain) = false := by
      cases flag : rt && plain
      · rfl
      · rw [flag, hs.2.1] at excl
        contradiction
    exact ⟨by simpa [hf, safe] using effect, safe⟩
  · rintro ⟨rfl, safe⟩
    refine ⟨#[some ["spinlock"]], ?_⟩
    cases rt <;> cases plain <;> first | decide | contradiction

def maskedFindings (rt : Bool) : List (String × Trace × Bool × List String) :=
  [("raw_irqsave_guard", false, true), ("spin_irqsave_guard", true, true),
   ("raw_irq_guard", false, false), ("spin_irq_guard", true, false)].map fun (name, plain, save) =>
    let g := maskedCfg rt plain save
    (name, irqGuard rt plain save, foldEffects g [0] ["spinlock"] == some ["spinlock"],
     if foldExcludes g [0] ["spinlock"] then [] else ["irq"])

/- The try operation itself is nonblocking. Only the success arm gains
the lock token. On a failed raw attempt, the saved IF bit selects whether
to enable interrupts again. A masked caller skips that instruction. -/
def tryPath (save masked success : Bool) : List Nat :=
  if save then
    if success then [0, 3, 4] else if masked then [0, 1, 4] else [0, 1, 2, 4]
  else if success then [0, 1, 2] else [0, 2]

def tryTrace (rt plain masked success : Bool) : Trace :=
  let save := !(rt && plain)
  if success then
    let kind := if plain then "plain" else "raw"
    let held := ["acq:" ++ kind, "requires:irq", "rel:" ++ kind]
    if save then irq held else held
  else if save then ["mask:irq"] ++ (if masked then [] else ["enable:irq"])
  else []

def entryMask (masked : Bool) : List String := if masked then ["spinlock"] else []

-- Ignore the test call's precondition to check the physical return mask
-- even on the path where that precondition fails.
def tryExit (t : Trace) (masked : Bool) : Option (List String) :=
  foldEffects (project "irq" (t.filter (· != "requires:irq")) masked) [0] (entryMask masked)

theorem try_restores (rt plain masked success : Bool) :
    tryExit (tryTrace rt plain masked success) masked = some (entryMask masked) := by
  cases rt <;> cases plain <;> cases masked <;> cases success <;> decide

theorem try_guard (rt plain masked success : Bool) :
    let g := project "irq" (tryTrace rt plain masked success) masked
    (∃ inv, checkInvH g inv (entryMask masked) = true) ↔
      (rt && plain && !masked && success) = false := by
  intro g
  constructor
  · rintro ⟨inv, h⟩
    obtain ⟨⟨_, hf⟩, _⟩ := checkInvH_sound _ inv _ h 0 [0] _ (.here 0) Nat.zero_lt_one
      (checkInvH_entry _ _ _ h)
    cases rt <;> cases plain <;> cases masked <;> cases success <;> try rfl
    have bad : foldEffects g [0] (entryMask false) = none := by decide
    cases bad.symm.trans hf
  · intro h
    refine ⟨#[some (entryMask masked)], ?_⟩
    cases rt <;> cases plain <;> cases masked <;> cases success <;> first | decide | contradiction

def tryFindings (rt : Bool) :
    List (String × Bool × Bool × List Nat × Trace × Bool × List String) :=
  [("raw_try_guard", false), ("spin_try_guard", true)].flatMap fun (name, plain) =>
    [(false, true), (false, false), (true, true), (true, false)].map fun (masked, success) =>
      let t := tryTrace rt plain masked success
      let g := project "irq" t masked
      let ok := checkInvH g #[some (entryMask masked)] (entryMask masked)
      (name, masked, success, tryPath (!(rt && plain)) masked success, t,
       tryExit t masked == some ["spinlock"], if ok then [] else ["irq"])

/- Both lock kinds pin the task to its CPU, including ordinary RT locks
after acquisition. Locks and explicit migration control share one pin.
On SMP, a pointer capture borrows that pin until use. Dropping the last pin during
the borrow attempts to release a token no longer available. On UP the
consumer receives the global directly. -/
inductive SlotProbe where
  | rawLock | ordinary | nested | relock | refresh | rawRefresh
  deriving DecidableEq

def slotTrace (rt smp : Bool) (p : SlotProbe) : Trace :=
  let capture := if smp then ["capture"] else []
  match p with
  | .rawLock => raw (capture ++ ["use"])
  | .ordinary => spin rt (capture ++ ["use"])
  | .nested => spin rt (raw capture ++ ["use"])
  | .relock => spin rt capture ++ spin rt ["use"]
  | .refresh => spin rt [] ++ spin rt (capture ++ ["use"])
  | .rawRefresh => raw [] ++ spin rt (capture ++ ["use"])

def slotActions (smp : Bool) (depth : Nat) : Trace → Trace
  | [] => []
  | a :: rest =>
    if a == "acq:raw" || a == "acq:plain" || a == "acq:migration" then
      [a] ++ (if depth == 0 then ["acq:pin"] else []) ++ slotActions smp (depth + 1) rest
    else if a == "rel:raw" || a == "rel:plain" || a == "rel:migration" then
      (if depth == 1 then ["rel:pin"] else []) ++ [a] ++ slotActions smp (depth - 1) rest
    else if a == "capture" then
      ["rel:pin", "acq:slot"] ++ slotActions smp depth rest
    else if a == "use" && smp then
      ["rel:slot", "acq:pin"] ++ slotActions smp depth rest
    else a :: slotActions smp depth rest

def slotEffects (rt smp : Bool) (p : SlotProbe) : Trace :=
  slotActions smp 0 (slotTrace rt smp p)

theorem relock_loses_pin (rt : Bool) :
    ¬ Certified rt (slotEffects rt true .relock) := by
  intro h
  have hk : "raw" ∈ atomicKinds rt := by cases rt <;> decide
  have bad : foldEffects (project "raw" (slotEffects rt true .relock)) [0] [] = none := by
    cases rt <;> decide
  cases bad.symm.trans (sound h "raw" hk).2

theorem slot_certified (rt smp : Bool) (p : SlotProbe) :
    Certified rt (slotEffects rt smp p) ↔ smp = false ∨ p ≠ .relock := by
  constructor
  · intro h
    cases smp
    · exact .inl rfl
    · exact .inr fun he => relock_loses_pin rt (he ▸ h)
  · intro h
    apply certify
    cases rt <;> cases smp <;> cases p <;> first | decide | simp at h

/- Between lookup and use the task drops one lock and takes another.
One matched migrate_disable/enable pair can surround either call, both
calls or neither. The pair pins the task without excluding sleep. -/
inductive MigrationWindow where
  | absent | beforeBoth | firstOnly | both | between | secondOnly | afterBoth
  deriving DecidableEq, BEq

def pinned (t : Trace) := ["acq:migration"] ++ t ++ ["rel:migration"]

def MigrationWindow.place (window : MigrationWindow) (a b : Trace) : Trace :=
  match window with
  | .absent => a ++ b
  | .beforeBoth => pinned [] ++ a ++ b
  | .firstOnly => pinned a ++ b
  | .both => pinned (a ++ b)
  | .between => a ++ pinned [] ++ b
  | .secondOnly => a ++ pinned b
  | .afterBoth => a ++ b ++ pinned []

def handoff (rt smp rawFirst overlap : Bool) (window : MigrationWindow) : Trace :=
  let takeSpin := (if rt then ["sleep"] else []) ++ ["acq:plain"]
  let first := if rawFirst then ["acq:raw"] else takeSpin
  let second := if rawFirst then takeSpin else ["acq:raw"]
  let dropFirst := if rawFirst then ["rel:raw"] else ["rel:plain"]
  let dropSecond := if rawFirst then ["rel:plain"] else ["rel:raw"]
  first ++ (if smp then ["capture"] else []) ++
    (if overlap then window.place second dropFirst else window.place dropFirst second) ++
    ["use"] ++ dropSecond

def losesPin (smp overlap : Bool) (window : MigrationWindow) : Bool :=
  smp && !overlap && window != .both

theorem handoff_effects (rt smp rawFirst overlap : Bool) (window : MigrationWindow) :
    let g := project "raw" (slotActions smp 0 (handoff rt smp rawFirst overlap window))
    foldEffects g [0] [] = (if losesPin smp overlap window then none else some []) ∧
    foldExcludes g [0] [] = !(rt && rawFirst && overlap) := by
  cases rt <;> cases smp <;> cases rawFirst <;> cases overlap <;> cases window <;> decide

theorem handoff_certified (rt smp rawFirst overlap : Bool) (window : MigrationWindow) :
    Certified rt (slotActions smp 0 (handoff rt smp rawFirst overlap window)) ↔
      losesPin smp overlap window = false ∧ (rt && rawFirst && overlap) = false := by
  constructor
  · intro h
    obtain ⟨safe, balanced⟩ := sound h "raw" (by cases rt <;> decide)
    obtain ⟨effect, excl⟩ := handoff_effects rt smp rawFirst overlap window
    rw [balanced] at effect
    rw [safe] at excl
    constructor
    · cases mask : losesPin smp overlap window
      · rfl
      · rw [mask] at effect
        contradiction
    · cases conflict : rt && rawFirst && overlap
      · rfl
      · rw [conflict] at excl
        contradiction
  · rintro ⟨pin, sleep⟩
    apply certify
    cases rt <;> cases smp <;> cases rawFirst <;> cases overlap <;> cases window <;>
      first | decide | contradiction

theorem raw_to_spin_rt (overlap : Bool) :
    ¬ Certified true (slotActions true 0 (handoff true true true overlap .absent)) := by
  rw [handoff_certified]
  cases overlap <;> decide

theorem raw_to_spin_portable (overlap : Bool) (window : MigrationWindow) :
    (∀ rt smp, Certified rt (slotActions smp 0 (handoff rt smp true overlap window))) ↔
      overlap = false ∧ window = .both := by
  constructor
  · intro h
    have necessary := (handoff_certified _ _ _ _ _).mp (h true true)
    cases overlap <;> cases window <;> first | decide | contradiction
  · rintro ⟨rfl, rfl⟩ rt smp
    rw [handoff_certified]
    cases rt <;> cases smp <;> decide

def slotFindings (rt smp : Bool) : List (String × Trace × Bool × List String) :=
  let slot := slotTrace rt smp
  let change := fun first overlap => handoff rt smp first overlap .absent
  let forward := handoff rt smp true
  let probes := [("raw_cpu_slot", slot .rawLock), ("spin_cpu_slot", slot .ordinary),
    ("nested_cpu_slot", slot .nested), ("relock_cpu_slot", slot .relock),
    ("refresh_cpu_slot", slot .refresh), ("raw_to_spin_overlap", change true true),
    ("raw_to_spin_gap", change true false), ("spin_to_raw_overlap", change false true),
    ("spin_to_raw_gap", change false false), ("raw_to_spin_refresh", slot .rawRefresh),
    ("raw_to_spin_pinned", forward false .both),
    ("raw_to_spin_late_disable", forward false .secondOnly),
    ("raw_to_spin_early_enable", forward false .firstOnly),
    ("raw_to_spin_pinned_overlap", forward true .both)]
  probes.map fun (name, t) =>
    let acts := slotActions smp 0 t
    let lost := (foldEffects (project "raw" acts) [0] []).isNone
    let conflicts := (atomicKinds rt).filter fun k => !foldExcludes (project k acts) [0] []
    (name, t, lost, conflicts)

def probes (rt : Bool) : List (String × Trace) :=
  [("spin_then_raw", spin rt (raw [])), ("raw_then_spin", raw (spin rt [])),
   ("irq_then_spin", irq (spin rt [])), ("raw_sleep", raw ["sleep"]),
   ("raw_irqsave_guard", rawIrqsave ["requires:irq"]),
   ("spin_irqsave_guard", spinIrqsave rt ["requires:irq"]),
   ("spin_then_raw_irqsave", spin rt (rawIrqsave ["requires:irq"])),
   ("raw_irqsave_then_spin", rawIrqsave (spin rt [])),
   ("spin_irqsave_then_raw_irqsave", nestedGuards rt),
   ("irq_then_raw_irqsave", restoreThenEnable),
   ("spin_after_raw_irqrestore", irq (rawIrqsave [] ++ spin rt [])),
   ("raw_irq_guard", irqGuard rt false false), ("spin_irq_guard", irqGuard rt true false)]

def missingGuard (t : Trace) : Bool :=
  t.zipIdx.any fun (a, i) =>
    a == "requires:irq" &&
      !((foldEffects (project "irq" (t.take i)) [0] []).getD []).contains "spinlock"

def findings (rt : Bool) : List (String × List String × List String) :=
  (probes rt).map fun (name, t) =>
    let conflicts := (atomicKinds rt).filter fun k => !foldExcludes (project k t) [0] []
    (name, conflicts, if missingGuard t then ["irq"] else [])

structure LockEvidence where
  atomic : List String
  traces : List (String × Trace)
  violations : List (String × List String × List String)
  masked : List (String × Trace × Bool × List String)
  attempts : List (String × Bool × Bool × List Nat × Trace × Bool × List String)
  slots : List (String × Trace × Bool × List String)

def expected (rt smp : Bool) : LockEvidence :=
  ⟨atomicKinds rt, probes rt, findings rt, maskedFindings rt, tryFindings rt, slotFindings rt smp⟩

abbrev Sample := Bool × Bool × Bool × LockEvidence

/-- Both directions matter. Every mode occurs, and every observation for
that mode agrees with the Flow results, including duplicate modes. -/
def Matrix (rows : List Sample) : Prop :=
  ∀ rt smp bpf e, (rt, smp, bpf, e) ∈ rows ↔ e = expected rt smp

theorem bpf_invariant {rows : List Sample} (h : Matrix rows) (rt smp : Bool) :
    ∃ e, (rt, smp, true, e) ∈ rows ∧ (rt, smp, false, e) ∈ rows :=
  ⟨expected rt smp, (h ..).mpr rfl, (h ..).mpr rfl⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in [``sound, ``certify, ``reject, ``spin_then_raw, ``raw_then_spin,
            ``irq_then_spin, ``raw_sleep, ``raw_irqsave_guard, ``spin_irqsave_balanced,
            ``spin_irqsave_guard, ``spin_then_raw_irqsave, ``raw_irqsave_then_spin,
            ``rejectGuard, ``inner_guard, ``spin_irqsave_then_raw_irqsave,
            ``irq_then_raw_irqsave, ``spin_after_raw_irqrestore, ``raw_irq_guard, ``spin_irq_guard,
            ``masked_effects, ``masked_preservation, ``try_restores, ``try_guard,
            ``relock_loses_pin, ``slot_certified, ``handoff_effects, ``handoff_certified,
            ``raw_to_spin_rt, ``raw_to_spin_portable, ``bpf_invariant] do
    unless Klean.constantOk env c do throwError "AxiomGate failed on {c}"

end LinuxLocks
