import Solver.Core.CallerContracts
import Solver.CallGraph.FieldContract
import Solver.Resource.DerivedContext
import Solver.Binary.NativeCells
import Solver.Resource.ConcurrentPublication
import Solver.Core.Progress
import Solver.Core.Submachine

/-!
P5 replay over unmodified images. The finite projection may overapproximate
the concrete successors. Only the opposite, witness-to-machine direction
can establish a violation. Both directions refer to the same machine.
-/
namespace Solver.Certificate
open Solver.Core Solver.Resource.DerivedResources Solver.Resource.ConcurrentPublication
open Solver.Binary Solver.Machine.Image

variable {P : Platform} {M : MachineSemantics P}

/-- The image binding is independent of the proposed invariant. Coverage,
absence of hidden dead ends, loader fidelity and concrete replay are proof
obligations for the supplied execution semantics. The control projection `pc`
is part of that semantics binding: the platform state is abstract, so its
fidelity is supplied rather than derived. `atEntry` starts every execution
considered here at the image's own entry address. -/
structure ModuleImage (M : MachineSemantics P) where
  name : String
  binary : Image
  init : MachineState P
  loaded : Loaded binary init.memory
  pc : MachineState P → Nat
  atEntry : pc init = binary.entry
  effects : ∀ s l t, Reachable M init s → M.step s l t → Footprint s l t
  size : Nat
  point : MachineState P → Fin size
  edges : Fin size → List (Label × Fin size)
  covers : ∀ s l t, Reachable M init s → M.step s l t → (l, point t) ∈ edges (point s)
  live : ∀ s, Reachable M init s → edges (point s) ≠ [] → ∃ l t, M.step s l t
  choose : MachineState P → Nat → Option (Label × MachineState P)
  faithful : ∀ s k l t, choose s k = some (l, t) → M.step s l t
  regions : Fin size → List Segment
  required : Fin size → Bool
  maySleep : String → Bool
  context : Fin size → Solver.Resource.ContextTyping.Context
  preemption : Fin size → Solver.Resource.State
  resource : Action
  owner : Fin size → PhysAddr → OwnershipMode

namespace ModuleImage

variable (image : ModuleImage M)

def MaySleep : Label → Bool
  | .vis (.externalCall _ sym) => image.maySleep sym
  | _ => false

def SleepAllowed (p : Fin image.size) : Prop :=
  Solver.Resource.ContextTyping.sleepAllowed (image.context p) (image.preemption p)

def executable (a : Nat) : Bool := ((find image.binary a).map (·.exec)).getD false

/-- Bounds for all explicit physical reads and writes. Atomic RMW needs
write permission. A reported fault never discharges a memory obligation. -/
def memoryOK (p : Fin image.size) (l : Label) : Bool :=
  let fits := fun (a : PhysAddr) (n : Nat) (store : Bool) =>
    (image.regions p).any fun g =>
      (!store || g.write) && NativeCells.check g.base g.size a n
  match written l with
  | some (_, a, n) => fits a n true &&
      (List.range n).all fun i => !image.executable (a.toNat + i)
  | none =>
    match l with
    | .vis (.memRead _ _ a n ..) | .vis (.mmioRead _ _ a n _)
    | .vis (.dmaRead _ _ a n) => fits a n false
    | .vis (.fault ..) => false
    | _ => true

theorem write_cell {p : Fin image.size} {l who a n}
    (ok : image.memoryOK p l = true) (store : written l = some (who, a, n))
    {b} (hit : ByteEffects.span a n b) :
    ∃ i : Fin n, NativeCells.pointer a i = b ∧ image.executable b.toNat = false := by
  simp only [memoryOK, store, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨g, _, _, fits⟩, clear⟩ := ok
  obtain ⟨i, rfl⟩ := (NativeCells.span_iff fits b).mp hit
  refine ⟨i, rfl, ?_⟩
  rw [(NativeCells.address_bounded fits i).1]
  exact clear i (List.mem_range.mpr i.isLt)

def AccessSafe (p : Fin image.size) (l : Label) : Prop :=
  image.memoryOK p l = true ∧
  (image.MaySleep l = true → image.SleepAllowed p) ∧
  authorized (image.owner p) l = true

instance (p : Fin image.size) (l : Label) : Decidable (image.AccessSafe p l) := by
  unfold AccessSafe SleepAllowed
  infer_instance

def Pending (s : MachineState P) : Prop := image.required (image.point s) = true

end ModuleImage

/-- A proof table, never a replacement for the image's instruction stream,
policy, action identities or successor relation. -/
structure ModuleCert (image : ModuleImage M) where
  included : Fin image.size → Bool
  before : Fin image.size → Held
  rank : Fin image.size → Nat

variable {image : ModuleImage M}

/-- The same initial state and the same executions witness all properties.
Run permits arbitrary silent stuttering, so progress needs weak fairness
only for taking some real step when one remains continuously enabled. -/
structure ModuleSafe (image : ModuleImage M) : Prop where
  unmodified : ∀ s, Reachable M image.init s →
    Sealed image.binary image.executable s.memory
  memory : ∀ s l t, Reachable M image.init s → M.step s l t →
    image.memoryOK (image.point s) l = true
  termination : ∀ r : Run M, r.state 0 = image.init → r.WeaklyFair M.step →
    r.LeadsTo image.Pending (fun s => ¬ image.Pending s)
  sleep : ∀ s l t, Reachable M image.init s → M.step s l t →
    image.MaySleep l = true → image.SleepAllowed (image.point s)
  balance : ∀ trace s, Steps M image.init trace s →
    ∃ held, trace.foldlM (transfer image.resource) [] = some held ∧
      ((¬ ∃ l t, M.step s l t) → held = [])
  fields : ∀ s l t, Reachable M image.init s → M.step s l t →
    authorized (image.owner (image.point s)) l = true

theorem ModuleSafe.changed_owned (safe : ModuleSafe image) {s l t}
    (path : Reachable M image.init s) (step : M.step s l t) {b}
    (changed : t.memory b ≠ s.memory b) :
    ∃ who a n, written l = some (who, a, n) ∧
      image.owner (image.point s) b = who ∧ image.executable b.toNat = false := by
  obtain ⟨who, a, n, store, hit⟩ := image.effects _ _ _ path step b changed
  obtain ⟨i, rfl, clear⟩ := image.write_cell (safe.memory _ _ _ path step) store hit
  exact ⟨who, a, n, store, field_owned (safe.fields _ _ _ path step) store i.isLt, clear⟩

theorem ModuleSafe.release_held (safe : ModuleSafe image) {s l t trace key}
    (path : Steps M image.init trace s) (step : M.step s l t)
    (release : image.resource l = some (key, false)) :
    ∃ held, trace.foldlM (transfer image.resource) [] = some held ∧ key ∈ held := by
  obtain ⟨held, replay, _⟩ := safe.balance _ _ path
  obtain ⟨next, advance, _⟩ := safe.balance _ _ (path.trans (.single step))
  simp [List.foldlM_append, replay] at advance
  exact ⟨held, replay, (release_owned release advance).1⟩

namespace ModuleCert

variable (c : ModuleCert image)

def entryOK : Bool :=
  Solver.Machine.Image.check image.binary && c.included (image.point image.init) &&
    (c.before (image.point image.init)).isEmpty

def EdgeOK (p : Fin image.size) (l : Label) (q : Fin image.size) : Prop :=
  c.included q = true ∧ image.AccessSafe p l ∧
  transfer image.resource (c.before p) l = some (c.before q) ∧
  (image.required p = true → image.required q = true → c.rank q < c.rank p)

instance (p : Fin image.size) (l : Label) (q : Fin image.size) :
    Decidable (c.EdgeOK p l q) := by unfold EdgeOK; infer_instance

def Closed : Prop :=
  ∀ p, c.included p = true →
    (image.edges p = [] → c.before p = [] ∧ image.required p = false) ∧
    ∀ e ∈ image.edges p, c.EdgeOK p e.1 e.2

instance : Decidable c.Closed := by unfold Closed; infer_instance

def check : Bool := c.entryOK && decide c.Closed

variable {c : ModuleCert image}

private theorem root (h : c.check = true) :
    c.included (image.point image.init) = true ∧ c.before (image.point image.init) = [] := by
  simp only [check, entryOK, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.2, h.1.2⟩

private theorem closedAt (h : c.check = true) : c.Closed :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

private theorem reached (h : c.check = true) {s} (path : Reachable M image.init s) :
    c.included (image.point s) = true :=
  Solver.Resource.DerivedContext.derived_contexts_cover_calls
    (M := M.reachableRestrict image.init)
    (fun a => c.included (image.point a)) (root h).1
    (fun a l b step inc =>
      ((closedAt h _ inc).2 _ (image.covers a l b step.1 step.2)).1)
    path.reachableRestrict

private theorem edge (h : c.check = true) {s l t}
    (path : Reachable M image.init s) (step : M.step s l t) :
    c.EdgeOK (image.point s) l (image.point t) :=
  (closedAt h _ (reached h path)).2 _ (image.covers s l t path step)

private theorem terminates (h : c.check = true) (r : Run M)
    (start : r.state 0 = image.init) (fair : r.WeaklyFair M.step) :
    r.LeadsTo image.Pending (fun s => ¬ image.Pending s) := by
  have progress := r.leadsTo_ranked Nat.lt_wfRel.wf (fun _ : Unit => M.step)
    (fun _ => ()) (fun _ => fair)
    (fun k s => image.Pending s ∧ c.rank (image.point s) = k)
    (fun s => ¬ image.Pending s)
    (by
      rintro k s path ⟨pending, _⟩
      rw [start] at path
      obtain ⟨l, t, step⟩ := image.live s path (fun done =>
        Bool.false_ne_true (((closedAt h _ (reached h path)).1 done).2.symm.trans pending))
      exact ⟨l, t, step, step⟩)
    (by
      rintro k s l t path ⟨pending, rfl⟩ step
      rw [start] at path
      by_cases next : image.Pending t
      · exact .inr (.inl ⟨_, (edge h path step).2.2.2 pending next, next, rfl⟩)
      · exact .inl next)
  exact fun n pending => progress n ⟨_, pending, rfl⟩

private theorem protects (h : c.check = true) :
    Protects M image.init image.binary image.executable := by
  intro s l t path step a b sealed
  apply protected_cell_step (image.effects _ _ _ path step)
  intro who p n store hit
  obtain ⟨_, _, clear⟩ := image.write_cell (edge h path step).2.1.1 store hit
  unfold sealedByte at sealed
  split at sealed
  next exec =>
    unfold ModuleImage.executable at exec
    cases found : find image.binary a with
    | none => simp [found] at exec
    | some g =>
      have valid : Solver.Machine.Image.check image.binary = true := by
        simp only [check, entryOK, Bool.and_eq_true] at h
        exact h.1.1.1
      obtain ⟨all, _⟩ := Bool.and_eq_true_iff.mp valid
      have bound := List.all_eq_true.mp all g (List.mem_of_find?_eq_some found)
      have cov := List.find?_some found
      simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov bound
      have small : a < 2^64 := by omega
      simp [ModuleImage.executable, Nat.mod_eq_of_lt small, exec] at clear
  next => contradiction

theorem check_sound (h : c.check = true) : ModuleSafe image := by
  refine ⟨(protects h).reachable (image.loaded.sealed _),
    fun _ _ _ path step => (edge h path step).2.1.1, terminates h,
    fun _ _ _ path step => (edge h path step).2.1.2.1, ?_,
    fun _ _ _ path step => (edge h path step).2.1.2.2⟩
  intro trace s path
  have replay := reached_state (M := M.reachableRestrict image.init)
    image.resource (fun a => c.before (image.point a))
    (fun _ _ _ st => (edge h st.1 st.2).2.2.1)
    (path.reachableRestrict (.refl _))
  rw [(root h).2] at replay
  refine ⟨_, replay, fun stopped => ?_⟩
  have reach : Reachable M image.init s := ⟨trace, path⟩
  have done : image.edges (image.point s) = [] :=
    Classical.byContradiction fun ne => stopped (image.live s reach ne)
  exact ((closedAt h _ (reached h reach)).1 done).1

/-- A typed dispatch retains the trace so that a caller can observe release
balance at return, and records even stores which leave a byte unchanged. -/
def touched (tr : Trace) : ByteEffects.Region := fun b =>
  ∃ l ∈ tr, ∃ who a n, written l = some (who, a, n) ∧ ByteEffects.span a n b

def authority (image : ModuleImage M) : ByteEffects.Region := fun b =>
  ∃ p, image.owner p b ≠ .sharedRead

open Solver.CallGraph in
def callback (c : ModuleCert image) (f : FieldId) (entry : String → Option (Fin image.size)) :
    FieldContract f String (MachineState P × Trace) where
  width := 8
  ready name := ∃ p, entry name = some p ∧ (.tau, p) ∈ image.edges (image.point image.init)
  invoke _ name x y n writes :=
    ∃ mid rest, M.step x.1 .tau mid ∧ entry name = some (image.point mid) ∧
      Steps M mid rest y.1 ∧ y.2 = .tau :: rest ∧ n = y.2.length ∧
      writes = fun i => touched y.2 (UInt64.ofNat i)
  pre x := x.1 = image.init
  post x y := ∀ r, Separation.Disjoint (authority image) r →
    Separation.Agree r y.1.memory x.1.memory
  stepBound := c.rank (image.point image.init)
  footprint i := authority image (UInt64.ofNat i)
  balance _ y := (¬ ∃ l t, M.step y.1 l t) →
    y.2.foldlM (transfer image.resource) [] = some []

private theorem trace_frame (h : c.check = true)
    (decrease : ∀ p, ∀ e ∈ image.edges p, c.rank e.2 < c.rank p)
    {s t tr} (path : Reachable M image.init s) (run : Steps M s tr t) :
    tr.length ≤ c.rank (image.point s) ∧ ByteEffects.Within (touched tr) (authority image) := by
  induction run with
  | refl => exact ⟨Nat.zero_le _, by simp [ByteEffects.Within, touched]⟩
  | @step u v z l tr step _ ih =>
    obtain ⟨bound, sub⟩ := ih (path.step step)
    have lt := decrease _ _ (image.covers _ _ _ path step)
    refine ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt bound lt), ?_⟩
    rintro b ⟨e, mem, who, a, n, store, hit⟩
    rcases List.mem_cons.mp mem with same | tail
    · subst e
      have ok := edge h path step
      obtain ⟨i, rfl, _⟩ := image.write_cell ok.2.1.1 store hit
      refine ⟨image.point u, ?_⟩
      unfold NativeCells.pointer
      rw [field_owned ok.2.1.2.2 store i.isLt]
      cases l with
      | tau => contradiction
      | vis event =>
        cases event <;> simp [written] at store <;> simp [← store.1]
    · exact sub _ ⟨e, tail, who, a, n, store, hit⟩

open Solver.CallGraph in
theorem callback_safe (h : c.check = true)
    (decrease : ∀ p, ∀ e ∈ image.edges p, c.rank e.2 < c.rank p)
    {f entry w name} (ready : (c.callback f entry).ready name) :
    Field.Satisfies (c.callback f entry) w name := by
  refine ⟨ready, ?_⟩
  rintro _ _ ⟨x, _⟩ ⟨y, tr⟩ n writes hx ⟨mid, rest, first, _, tail, eq, size, wr⟩
  change x = image.init at hx
  change tr = .tau :: rest at eq
  subst x tr n writes
  have run := Steps.step first tail
  obtain ⟨bound, sub⟩ := trace_frame h decrease (.refl _) run
  obtain ⟨held, replay, done⟩ := (check_sound h).balance _ _ run
  refine ⟨?_, bound, fun _ => sub _, fun stopped => (done stopped) ▸ replay⟩
  let spec : CallerContracts.Spec P Unit Trace :=
    ⟨fun _ s => s = image.init, fun _ _ t u => Steps M image.init t u,
      fun _ u => Sealed image.binary image.executable u.memory, authority image⟩
  have checked : CallerContracts.Ensures spec () image.init (.tau :: rest) y
      (touched (.tau :: rest)) := by
    refine ⟨run, (check_sound h).unmodified _ ⟨_, run⟩, sub, ByteEffects.protected_history run ?_⟩
    intro a l b mem path step addr outside
    exact protected_cell_step (image.effects a l b path step)
      (fun who p n store hit => outside ⟨l, mem, who, p, n, store, hit⟩)
  exact fun _ separate => checked.preserve separate

end ModuleCert

/-- An import resolves at the actual post-call state. Caller and provider
agree on the control projection, action identities and sleep effects, so the
call lands on the provider's image entry. Dispatch cannot grant sleep permission. -/
def Resolved (world : List (ModuleImage M)) (caller : ModuleImage M) : Prop :=
  ∀ s cpu sym t, Reachable M caller.init s → M.step s (.vis (.externalCall cpu sym)) t →
    ∃ provider ∈ world, provider.name = sym ∧ provider.init = t ∧
      provider.pc = caller.pc ∧
      provider.resource = caller.resource ∧ provider.maySleep = caller.maySleep ∧
      (provider.SleepAllowed (provider.point t) → caller.SleepAllowed (caller.point s))

structure SafeWorld (world : List (ModuleImage M)) : Prop where
  unique : (world.map ModuleImage.name).Nodup
  safe : ∀ i ∈ world, ModuleSafe i
  imports : ∀ i ∈ world, Resolved world i

/-- Each extension adds a checked image without rebinding an old export.
The new image may link to itself or to previous exports. -/
structure WorldExtension (world next : List (ModuleImage M)) where
  added : ModuleImage M
  shape : next = added :: world
  fresh : added.name ∉ world.map ModuleImage.name
  cert : ModuleCert added
  checked : cert.check = true
  imports : Resolved next added

theorem module_link_safe {world next : List (ModuleImage M)} (old : SafeWorld world)
    (link : WorldExtension world next) : SafeWorld next := by
  obtain ⟨added, rfl, fresh, cert, checked, imports⟩ := link
  refine ⟨List.nodup_cons.mpr ⟨fresh, old.unique⟩, ?_, ?_⟩
  · intro i mem
    rcases List.mem_cons.mp mem with rfl | prev
    · exact cert.check_sound checked
    · exact old.safe _ prev
  · intro i mem
    rcases List.mem_cons.mp mem with rfl | prev
    · exact imports
    · intro s cpu sym t path call
      obtain ⟨provider, member, bound⟩ := old.imports i prev s cpu sym t path call
      exact ⟨provider, List.mem_cons_of_mem _ member, bound⟩

theorem SafeWorld.call_safe {world : List (ModuleImage M)} (safe : SafeWorld world)
    (mem : image ∈ world) {s cpu sym t} (path : Reachable M image.init s)
    (call : M.step s (.vis (.externalCall cpu sym)) t) :
    ∃ i ∈ world, i.name = sym ∧ i.init = t ∧ image.pc t = i.binary.entry ∧ ModuleSafe i ∧
      i.resource = image.resource ∧ i.maySleep = image.maySleep ∧
      (i.SleepAllowed (i.point t) → image.SleepAllowed (image.point s)) := by
  obtain ⟨i, hi, name, start, control, ctx⟩ := safe.imports _ mem _ _ _ _ path call
  exact ⟨i, hi, name, start, control ▸ start ▸ i.atEntry, safe.safe _ hi, ctx⟩

theorem WorldExtension.induction (W : Nat → List (ModuleImage M))
    (base : SafeWorld (W 0)) (extend : ∀ n, WorldExtension (W n) (W (n + 1))) :
    ∀ n : Nat, SafeWorld (W n)
  | 0 => base
  | n + 1 => module_link_safe (WorldExtension.induction W base extend n) (extend n)

/-- Branch choices from the image entry. A missing final choice claims a
resource leak at exit. No state, event or permission is supplied by the witness. -/
structure Counterexample where
  route : List Nat
  finalChoice : Option Nat

def replay (image : ModuleImage M) (s : MachineState P) :
    List Nat → Option (Trace × MachineState P)
  | [] => some ([], s)
  | k :: ks => do
    let (l, t) ← image.choose s k
    let (trace, u) ← replay image t ks
    return (l :: trace, u)

theorem replay_sound {s t trace route} (run : replay image s route = some (trace, t)) :
    Steps M s trace t := by
  induction route generalizing s trace with
  | nil => simp [replay] at run; obtain ⟨rfl, rfl⟩ := run; exact .refl _
  | cons k ks ih =>
    simp only [replay, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run
    obtain ⟨⟨l, mid⟩, step, ⟨tail, u⟩, rest, eq⟩ := run
    cases eq
    exact .step (image.faithful _ _ _ _ step) (ih rest)

/-- Only concrete safety failures have finite witnesses here. A rejected
ranking argument is never evidence of divergence. -/
def checkCounterexample (image : ModuleImage M) (w : Counterexample) : Bool :=
  match replay image image.init w.route with
  | none => false
  | some (trace, s) =>
    match trace.foldlM (transfer image.resource) [] with
    | none => false
    | some held =>
      match w.finalChoice with
      | none => (image.edges (image.point s)).isEmpty && !held.isEmpty
      | some k =>
        match image.choose s k with
        | none => false
        | some (l, _) =>
          decide (¬ image.AccessSafe (image.point s) l ∨
            transfer image.resource held l = none)

def GenuineViolation (image : ModuleImage M) (w : Counterexample) : Prop :=
  image.pc image.init = image.binary.entry ∧ ∃ trace s held, replay image image.init w.route = some (trace, s) ∧
    Steps M image.init trace s ∧ trace.foldlM (transfer image.resource) [] = some held ∧
    match w.finalChoice with
    | none => (¬ ∃ l t, M.step s l t) ∧ held ≠ []
    | some k => ∃ l t, image.choose s k = some (l, t) ∧ M.step s l t ∧
        (¬ image.AccessSafe (image.point s) l ∨ transfer image.resource held l = none)

theorem counterexample_sound {w : Counterexample}
    (ok : checkCounterexample image w = true) : GenuineViolation image w := by
  unfold checkCounterexample at ok
  split at ok
  · contradiction
  next trace s run =>
    split at ok
    · contradiction
    next held owns =>
      refine ⟨image.atEntry, trace, s, held, run, replay_sound run, owns, ?_⟩
      split at ok
      next last =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at ok
        refine ⟨?_, fun empty => by simp [empty] at ok⟩
        rintro ⟨l, t, step⟩
        have mem := image.covers _ _ _ ⟨trace, replay_sound run⟩ step
        simp [ok.1] at mem
      next k last =>
        split at ok
        · contradiction
        next l t step =>
          exact ⟨l, t, step, image.faithful _ _ _ _ step, of_decide_eq_true ok⟩

theorem ModuleSafe.excludes (safe : ModuleSafe image) {w : Counterexample} :
    ¬ GenuineViolation image w := by
  rintro ⟨_, trace, s, held, _, path, owns, bad⟩
  have reach : Reachable M image.init s := ⟨trace, path⟩
  split at bad
  · obtain ⟨actual, eq, balanced⟩ := safe.balance _ _ path
    rw [owns] at eq
    exact bad.2 ((Option.some.inj eq).trans (balanced bad.1))
  · obtain ⟨l, t, _, step, denied | wrong⟩ := bad
    · exact denied ⟨safe.memory _ _ _ reach step, safe.sleep _ _ _ reach step,
        safe.fields _ _ _ reach step⟩
    · obtain ⟨_, eq, _⟩ := safe.balance _ _ (path.trans (.single step))
      simp [List.foldlM_append, owns, wrong] at eq

inductive Verdict where
  | PROOF_INVALID
  | INVARIANT_INSUFFICIENT
  | VIOLATION
  | UNKNOWN
  deriving DecidableEq, Repr

/-- Diagnostic for a challenged proof. A valid certificate already has
check_sound. Missing evidence and a failed witness alone remain unknown. -/
def diagnose (image : ModuleImage M) (proof : Option (ModuleCert image))
    (candidate : Option Counterexample) : Verdict :=
  if candidate.any (checkCounterexample image) then .VIOLATION
  else match proof with
    | none => .UNKNOWN
    | some c =>
      if !c.entryOK then .PROOF_INVALID
      else if !c.check then .INVARIANT_INSUFFICIENT
      else .UNKNOWN

theorem diagnose_violation_iff {proof candidate} :
    diagnose image proof candidate = .VIOLATION ↔
      ∃ w, candidate = some w ∧ checkCounterexample image w = true := by
  cases proof with
  | none => cases candidate <;> simp [diagnose]
  | some c =>
    cases candidate with
    | none => cases he : c.entryOK <;> cases hc : c.check <;> simp [diagnose, he, hc]
    | some w =>
      cases hw : checkCounterexample image w <;> cases he : c.entryOK <;>
        cases hc : c.check <;> simp [diagnose, hw, he, hc]

end Solver.Certificate
