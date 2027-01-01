import Solver.Lifecycle.Region

namespace Klean.Lifecycle.Readback
open Solver.Core Solver.Machine Memory.Posted

abbrev Targets := List (DeviceId × PhysAddr)

/-- Retain port outputs even though they do not name a device. -/
def observed (l : Label) : Bool :=
  Memory.Region.observed l || match l with
  | .vis (.mmioRead ..) | .vis (.mmioWrite ..) | .vis (.portOut ..) => true
  | _ => false

def boundary (vs : List Nat) : Label → Bool
  | .vis (.irqDeliver _ v) => vs.contains v
  | _ => false

def advance (d : DeviceId) (reg : PhysAddr) (clean : Bool) (l : Label) : Bool :=
  match project d reg l with
  | some .write => false
  | some .readback => true
  | none => clean

/-- A readback must follow the last possible post at each selected
delivery and at the final cut. No initial queue contents are assumed. -/
def scan (d : DeviceId) (reg : PhysAddr) (vs : List Nat) (clean : Bool) : Trace → Bool
  | [] => clean
  | l :: rest => (!boundary vs l || clean) && scan d reg vs (advance d reg clean l) rest

def check (targets : Targets) (vs : List Nat) (script : Trace) : Bool :=
  !targets.isEmpty && targets.all fun (d, reg) => scan d reg vs false script

variable {P : Platform} {M : MachineSemantics P} {emptyQ : MachineState P → Prop}
  {s t : MachineState P} {tr : Trace} {vs : List Nat} {d : DeviceId} {reg : PhysAddr}

theorem scan_prefix {rest : Trace} {clean : Bool}
    (frame : Memory.Posted.Frame M emptyQ d reg) (run : Steps M s tr t)
    (initial : clean = true → emptyQ s)
    (ok : scan d reg vs clean (tr.filter observed ++ rest) = true) :
    ∃ b, (b = true → emptyQ t) ∧ scan d reg vs b rest = true := by
  induction run generalizing clean with
  | refl => exact ⟨clean, initial, ok⟩
  | @step x y z l tail step _ ih =>
    have next : advance d reg clean l = true → emptyQ y := by
      have h := frame x l y step
      unfold advance
      cases tag : project d reg l with
      | none => rw [tag] at h; exact fun yes => h (initial yes)
      | some e =>
        rw [tag] at h
        cases e
        · simp
        · exact fun _ => h
    apply ih next
    cases keep : observed l with
    | true =>
      simp [keep, scan] at ok
      exact ok.2
    | false =>
      have skip : project d reg l = none := by
        cases l with
        | tau => rfl
        | vis e => cases e <;> first | rfl | contradiction
      simpa [keep, advance, skip] using ok

/-- Check the queue in every state reached by the dispatch prefix.
The final readback alone cannot justify an earlier interrupt. -/
theorem scan_sound (frame : Memory.Posted.Frame M emptyQ d reg)
    (run : Steps M s tr t) (ok : scan d reg vs false (tr.filter observed) = true) :
    emptyQ t ∧ ∀ {pre post u c v}, tr = pre ++ .vis (.irqDeliver c v) :: post →
      Steps M s pre u → v ∈ vs → emptyQ u := by
  constructor
  · obtain ⟨b, h, last⟩ := scan_prefix (rest := []) frame run (by simp : false = true → emptyQ s)
      (by simpa using ok) (vs := vs)
    exact h last
  · intro pre post u c v splitAt prior selected
    rw [splitAt, List.filter_append] at ok
    obtain ⟨b, h, gate⟩ := scan_prefix frame prior (by simp : false = true → emptyQ s) ok
    apply h
    simp [observed, Memory.Region.observed, Memory.Region.relevant, scan, boundary, selected] at gate
    exact gate.1

open Reception

/-- A table applies to every CPU and every selected vector. Hardware
binds each queue to its own device and addressed flush register. -/
def Frames {Q : Platform} (sys : MachineSemantics Q)
    (empty : DeviceId → MachineState Q → Prop) (targets : Targets) : Prop :=
  ∀ d reg, (d, reg) ∈ targets → Memory.Posted.Frame sys (empty d) d reg

variable {Q : Platform} {m : Memory.MemoryModel} {N : Nat}
  {sys : MachineSemantics (System Q m)} {a : Accounting (System Q m) N}
  {pending : MachineState (System Q m) → List Transfer}
  {empty : DeviceId → MachineState (System Q m) → Prop}
  {targets : Targets} {r : Memory.Region} {script : Trace}

/-- One execution through release, including intervening device actions
and nested handlers. Only the lifetime guarantee extends beyond the cut. -/
def Safe (sys : MachineSemantics (System Q m)) (a : Accounting (System Q m) N)
    (pending : MachineState (System Q m) → List Transfer)
    (empty : DeviceId → MachineState (System Q m) → Prop)
    (r : Memory.Region) (vs : List Nat) (targets : Targets)
    (start stop : MachineState (System Q m)) (trace : Trace) (i : Fin N) : Prop :=
    Reclamation.Safe sys a pending r vs stop i ∧
    ∀ d reg, (d, reg) ∈ targets → empty d stop ∧
      ∀ {pre post u c v}, trace = pre ++ .vis (.irqDeliver c v) :: post →
        Steps sys start pre u → v ∈ vs → empty d u

def Verified (sys : MachineSemantics (System Q m)) (a : Accounting (System Q m) N)
    (pending : MachineState (System Q m) → List Transfer)
    (empty : DeviceId → MachineState (System Q m) → Prop)
    (r : Memory.Region) (vs : List Nat) (targets : Targets) (script : Trace) : Prop :=
  ∀ {start stop trace}, a.project start = init N → (∀ c, start.irq.inService c = []) →
    (∀ v ∈ vs, ∀ d, start.irq.pending d v = false) → pending start = [] →
    Steps sys start trace stop → trace.filter observed = script →
    ∀ (i : Fin N), a.slot stop i = .freed → (∀ x, r.contains x = true → a.overlaps i x 1) →
    (∀ x, r.contains x = true → Memory.DrainedAt start.memorySys x) →
    Safe sys a pending empty r vs targets start stop trace i

theorem sound (ok : check targets vs script = true) (frames : Frames sys empty targets)
    (retire : Reclamation.Verified sys a pending r vs (script.filter Memory.Region.observed)) :
    Verified sys a pending empty r vs targets script := by
  intro start stop trace initial idle quiet unused run binding i dead inside clean
  subst script
  have same : (trace.filter observed).filter Memory.Region.observed =
      trace.filter Memory.Region.observed := by
    rw [List.filter_filter]
    congr 1
    funext l
    cases h : Memory.Region.observed l <;> simp [observed, h]
  rw [same] at retire
  refine ⟨retire initial idle quiet unused run rfl i dead inside clean, ?_⟩
  intro dev addr mem
  exact scan_sound (frames dev addr mem) run
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (dev, addr) mem)

/-- One entry per allocation generation. The binding can describe any
family of projected executions, including arbitrarily many loop iterations. -/
structure Scope where
  region : Memory.Region
  vectors : List Nat
  targets : Targets
  accepts : Trace → Prop

def contract (sys : MachineSemantics (System Q m)) (start : MachineState (System Q m))
    (a : Accounting (System Q m) N) (pending : MachineState (System Q m) → List Transfer)
    (empty : DeviceId → MachineState (System Q m) → Prop) (scope : Fin N → Scope) :
    Contract (System Q m) where
  pre s := a.project s = init N
  rely _ _ := True
  guarantee s t := ∀ i, a.slot s i = .freed → a.slot t i = .freed
  post s := ∀ i, a.slot s i = .freed →
    a.cpu s i = 0 ∧ a.irq s i = 0 ∧ a.dma s i = 0 ∧
    ∀ l t, sys.step s l t → ¬ a.access i l
  traceSafe tr := ∀ s l t i, Steps sys start tr s → sys.step s l t →
    a.slot s i ≠ .freed → a.slot t i = .freed →
    Safe sys a pending empty (scope i).region (scope i).vectors (scope i).targets
      start t (tr ++ [l]) i

/-- Lift a family of certificates to every release in a build. Coverage
is a separate obligation on real steps, including autonomous transitions.
A sample projection alone cannot discharge it. -/
theorem contract_satisfied (scope : Fin N → Scope) (start : MachineState (System Q m))
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (link : AllAssumptionsHold residual → Link sys a)
    (certified : AllAssumptionsHold residual → ∀ i tr, (scope i).accepts tr →
      Verified sys a pending empty (scope i).region (scope i).vectors (scope i).targets tr)
    (coverage : ∀ {s l t tr i}, Steps sys start tr s → sys.step s l t →
      a.slot s i ≠ .freed → a.slot t i = .freed →
      (scope i).accepts ((tr ++ [l]).filter observed))
    (initial : a.project start = init N) (idle : ∀ c, start.irq.inService c = [])
    (quiet : ∀ i, ∀ v ∈ (scope i).vectors, ∀ d, start.irq.pending d v = false)
    (unused : pending start = [])
    (inside : ∀ i x, (scope i).region.contains x = true → a.overlaps i x 1)
    (clean : ∀ i x, (scope i).region.contains x = true → Memory.DrainedAt start.memorySys x) :
    ContractSatisfied sys start (contract sys start a pending empty scope) where
  initPre := initial
  stepGuar _ _ _ _ step i dead := retired_suffix a (link holds) (.single step) i dead
  reachPost _ reach i dead := driver_no_access_after_free a residual link holds initial reach i dead
  traceOk _ _ _ _ _ _ i prior step live dead :=
    certified holds i _ (coverage prior step live dead) initial idle (quiet i) unused
      (prior.trans (.single step)) rfl i dead (inside i) (clean i)

end Klean.Lifecycle.Readback
