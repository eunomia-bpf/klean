import Klean.Flow
import Klean.AxiomGate

namespace LinuxIdr
open Klean.Flow

/- Map and program iterators share a graph. The link iterator also checks
whether the link has settled. Both retry while holding the same lock. -/
inductive Shape where
  | removeId
  | iterate
  | iterateLink

def graph : Shape → Cfg
  | .removeId =>
    ⟨3, 0, [(0, 1), (0, 2), (1, 2)],
     [(1, "lock"), (1, "access"), (1, "unlock"), (2, "ret")]⟩
  | .iterate =>
    ⟨7, 0, [(0, 1), (0, 6), (1, 2), (1, 5), (2, 3), (2, 4),
            (3, 2), (3, 5), (4, 5), (4, 6), (5, 1), (5, 6)],
     [(0, "lock"), (0, "access"), (5, "access"), (6, "unlock"), (6, "ret")]⟩
  | .iterateLink =>
    ⟨8, 0, [(0, 1), (0, 7), (1, 2), (1, 6), (2, 3), (2, 6), (3, 4),
            (3, 5), (4, 3), (4, 6), (5, 6), (5, 7), (6, 1), (6, 7)],
     [(0, "lock"), (0, "access"), (6, "access"), (7, "unlock"), (7, "ret")]⟩

/- A raw lock or masked IRQs at entry exclude sleep for the entire call.
In that case reserve Flow's spinlock token for the caller and use a
distinct ID lock token, even on non-RT. Releasing the ID lock must never
discharge the caller's obligation or use it to justify an ID access. -/
def initial (outer : Bool) : List String := if outer then ["spinlock"] else []

def token (rt outer : Bool) := if rt || outer then "plain" else "spinlock"

/- A guarded access consumes and immediately restores the one lock token.
This is a precondition check, with no physical unlock or new sleep site. -/
def effects (rt outer : Bool) (event : String) : List String :=
  let take := "acq:" ++ token rt outer
  let drop := "rel:" ++ token rt outer
  match event with
  | "lock" => (if rt then ["sleep"] else []) ++ [take]
  | "access" => [drop, take]
  | "unlock" => [drop]
  | _ => [event]

theorem access_requires_lock (rt outer : Bool) :
    let held := token rt outer :: initial outer
    balanceListK (initial outer) (effects rt outer "access") = none ∧
    balanceListK held (effects rt outer "access") = some held := by
  cases rt <;> cases outer <;> decide

def lower (rt outer : Bool) (g : Cfg) : Cfg :=
  { g with actions := g.actions.flatMap fun (b, a) =>
      (effects rt outer a).map fun e => (b, e) }

def invariant (rt outer : Bool) (s : Shape) : Inv :=
  Array.ofFn fun i : Fin (graph s).n =>
    some (match s with
      | .removeId => initial outer
      | _ => if i.val == 0 then initial outer else token rt outer :: initial outer)

def Safe (g : Cfg) (entry : List String) : Prop :=
  ∀ bs, WalkFrom g g.entry bs →
    (∃ h, foldEffects g bs entry = some h) ∧ foldExcludes g bs entry = true ∧
    (isExit g bs.getLast! = true → foldEffects g bs entry = some entry)

theorem sound (g : Cfg) (entry : List String) (inv : Inv)
    (bound : g.entry < g.n) (h : checkInvH g inv entry = true) :
    Safe g entry := by
  intro bs walk
  obtain ⟨ok, excl, exit⟩ :=
    checkInvH_sound _ _ _ h _ bs _ walk bound (checkInvH_entry _ _ _ h)
  refine ⟨ok, excl, fun hx => ?_⟩
  obtain ⟨_, hf, rfl⟩ := exit hx
  exact hf

theorem safe (s : Shape) (rt : Bool) : Safe (lower rt false (graph s)) [] := by
  apply sound _ _ (invariant rt false s) (by cases s <;> cases rt <;> decide)
  cases s <;> cases rt <;> decide

/- The early return in free_id bypasses the lock even on RT. The other
branch suffices to refute a universal guarantee for an atomic caller. -/
theorem bypass :
    let g := lower true true (graph .removeId)
    WalkFrom g g.entry [0, 2] ∧ isExit g 2 = true ∧
    foldExcludes g [0, 2] (initial true) = true ∧
    foldEffects g [0, 2] (initial true) = some (initial true) := by
  exact ⟨.step (by decide) (.here 2), by decide⟩

def lockPath : Shape → List Nat
  | .removeId => [0, 1]
  | .iterate | .iterateLink => [0]

def AtomicResult (g : Cfg) (conflict : Option (List Nat)) : Prop :=
  match conflict with
  | none => Safe g (initial true)
  | some bs =>
    WalkFrom g g.entry bs ∧ foldExcludes g bs (initial true) = false ∧
    ¬ ∃ inv, checkInvH g inv (initial true) = true

theorem atomicResult (s : Shape) (rt : Bool) :
    AtomicResult (lower rt true (graph s)) (if rt then some (lockPath s) else none) := by
  cases rt
  · apply sound _ _ (invariant false true s) (by cases s <;> decide)
    cases s <;> decide
  · let g := lower true true (graph s)
    have walk : WalkFrom g g.entry (lockPath s) := by
      cases s
      · exact .step (by decide) (.here 1)
      · exact .here 0
      · exact .here 0
    have bad : foldExcludes g (lockPath s) (initial true) = false := by
      cases s <;> decide
    refine ⟨walk, bad, ?_⟩
    rintro ⟨inv, h⟩
    exact Bool.false_ne_true (bad.symm.trans (sound g _ inv (by cases s <;> decide) h _ walk).2.1)

/- bpf_map_get_fd_by_id splits the unlock across two blocks on non-RT
and joins before a single unlock on RT. Keep the actual branches. -/
def mapFdGraph (rt : Bool) : Cfg :=
  ⟨10, 0, [(0, 1), (0, 9), (1, 2), (1, 9), (2, 3), (2, 9), (3, 4), (3, 5),
           (4, if rt then 5 else 6), (5, 6), (5, 7), (6, 9), (7, 8), (7, 9), (8, 9)],
   [(3, "lock"), (3, "access")] ++
   (if rt then [(4, "inc")] else [(4, "unlock"), (5, "inc")]) ++
   [(5, "unlock"), (7, "fd"), (8, "put"), (9, "ret")]⟩

/- For an empty entry, give the ID lock the exclusion token on both
profiles to require fd and put outside the critical section. For an atomic
caller the exclusion token belongs to the caller throughout. -/
def fdEffects (rt outer : Bool) (event : String) : List String :=
  match event with
  | "lock" => (if rt then ["sleep"] else []) ++ effects false outer "lock"
  | "inc" => effects false outer "access"
  | "fd" | "put" => ["sleep"]
  | _ => effects false outer event

theorem fdGuards (rt : Bool) :
    let held := ["spinlock"]
    balanceListK [] (fdEffects rt false "inc") = none ∧
    balanceListK held (fdEffects rt false "inc") = some held ∧
    excludesList held (fdEffects rt false "fd") = false ∧
    excludesList held (fdEffects rt false "put") = false := by
  cases rt <;> decide

def lowerFd (rt outer : Bool) (g : Cfg) : Cfg :=
  { g with actions := g.actions.flatMap fun (b, a) =>
      (fdEffects rt outer a).map fun e => (b, e) }

def fdPrefix (rt : Bool) : List Nat :=
  if rt then [0, 1, 2] else [0, 1, 2, 3, 5]

def FdResult (rt : Bool) (g : Cfg) : Prop :=
  Safe (lowerFd rt false g) [] ∧
  foldExcludes (lowerFd rt true g) (fdPrefix rt) (initial true) = true ∧
  AtomicResult (lowerFd rt true g) (some (fdPrefix rt ++ [if rt then 3 else 7]))

theorem mapFd (rt : Bool) : FdResult rt (mapFdGraph rt) := by
  constructor
  · let inv : Inv := Array.ofFn fun i : Fin 10 =>
      some (if i.val == 4 || i.val == 5 then ["spinlock"] else [])
    apply sound _ _ inv (by cases rt <;> decide)
    cases rt <;> decide
  · let g := lowerFd rt true (mapFdGraph rt)
    let path := fdPrefix rt ++ [if rt then 3 else 7]
    have walk : WalkFrom g g.entry path := by
      cases rt <;> repeat' first | exact .here _ | refine .step (by decide) ?_
    have bad : foldExcludes g path (initial true) = false := by cases rt <;> decide
    refine ⟨by cases rt <;> decide, walk, bad, ?_⟩
    rintro ⟨inv, h⟩
    exact Bool.false_ne_true (bad.symm.trans (sound g _ inv (by cases rt <;> decide) h _ walk).2.1)

/- The sorted edge set loses branch polarity. Check the triples
(source, true target, false target) for null, IS_ERR and fd < 0. -/
def fdBranches (rt : Bool) : List (Nat × Nat × Nat) :=
  [if rt then (3, 5, 4) else (3, 4, 5), (5, 6, 7), (7, 8, 9)]

/- An attempt is unresolved until the error-pointer test. Only the
non-error edge into descriptor creation confers a reference. -/
def refEffects (rt : Bool) (event : String) : List String :=
  match event with
  | "inc" => fdEffects rt false "inc" ++ ["acq:attempt"]
  | "fd" => ["rel:attempt", "acq:mapref", "sleep"]
  | "put" => ["sleep", "rel:mapref"]
  | _ => fdEffects rt false event

/- Split two edges to discharge the attempt on error (10), or transfer
the reference to the new descriptor on success (11). On RT specialize
the shared unlock (5) for its miss predecessor (12). The checked phi
forwards ERR_PTR(-ENOENT) there, so only the error successor is possible. -/
def ownership (rt : Bool) (g : Cfg) (miss threshold : Nat) : Cfg :=
  let missIsError := 2^64 - miss > 2^64 - threshold
  let edges := g.edges.flatMap fun e =>
    match e with
    | (5, 6) => [(5, 10), (10, 6)]
    | (7, 9) => [(7, 11), (11, 9)]
    | (3, 5) => if rt ∧ missIsError then [(3, 12), (12, 6)] else [e]
    | _ => [e]
  let acts := g.actions.flatMap fun (b, a) =>
    (refEffects rt a).map fun e => (b, e)
  let onMiss := if rt then (actionsAt g 5).flatMap (refEffects rt) else []
  ⟨13, g.entry, edges, acts ++ [(10, "rel:attempt"), (11, "rel:mapref")] ++
    onMiss.map (fun e => (12, e))⟩

def ReferenceResult (rt : Bool) (g : Cfg) (branches : List (Nat × Nat × Nat))
    (miss threshold : Nat) : Prop :=
  branches = fdBranches rt ∧ miss = 2 ∧ threshold = 4096 ∧
  Safe (ownership rt g miss threshold) []

theorem references (rt : Bool) :
    ReferenceResult rt (mapFdGraph rt) (fdBranches rt) 2 4096 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  let inv : Inv := #[some [], some [], some [], some [], some ["spinlock"],
    some (if rt then ["attempt", "spinlock"] else ["spinlock"]),
    some [], some ["attempt"], some ["mapref"], some [], some ["attempt"],
    some ["mapref"], some ["spinlock"]]
  apply sound _ _ inv (by cases rt <;> decide)
  cases rt <;> decide

/- Both outcomes matter in each layout. Erasing just the failure cleanup
or just the successful handoff leaves the reference live at return. -/
theorem missingRelease (rt success : Bool) :
    let g := ownership rt (mapFdGraph rt) 2 4096
    let site := if success then 11 else 8
    let broken := { g with actions := g.actions.erase (site, "rel:mapref") }
    let path := [0, 1, 2, 3] ++ (if rt then [4] else []) ++ [5, 7, site, 9]
    WalkFrom broken broken.entry path ∧ isExit broken 9 = true ∧
      foldEffects broken path [] = some ["mapref"] := by
  constructor
  · cases rt <;> cases success <;> repeat' first | exact .here _ | refine .step (by decide) ?_
  · cases rt <;> cases success <;> decide

/- Separate the two interrupt contracts from lock ownership. In particular
the RT irqsave expansion has no hard IRQ transitions. A BH pair has its
own token, even when it surrounds a potentially blocking RT acquisition. -/
inductive Guard where
  | irq | bh
  deriving DecidableEq

def Guard.token : Guard → String
  | .irq => "irq"
  | .bh => "bh"

inductive Variant where
  | irqsave | bh

def provided (rt : Bool) : Variant → Option Guard
  | .irqsave => if rt then none else some .irq
  | .bh => some .bh

abbrev Sites := List (Nat × String)

def intervals (g : Cfg) (held : Option Guard) : Sites :=
  g.actions.flatMap fun (b, a) =>
    match a with
    | "lock" => held.toList.map fun k => (b, "acq:" ++ k.token)
    | "unlock" => held.toList.map fun k => (b, "rel:" ++ k.token)
    | _ => [(b, a)]

/- Borrow the requested token at each registry operation and reference
attempt. With no request, only balance and restoration are checked. -/
def requireAtAccess (g : Cfg) (sites : Sites) (request : Option Guard) : Cfg :=
  { g with actions := sites.flatMap fun (b, a) =>
      match a, request with
      | "access", some k | "inc", some k =>
        [(b, "rel:" ++ k.token), (b, "acq:" ++ k.token)]
      | _, _ => [(b, a)] }

def GuardResult (g : Cfg) (sites : Sites) (held : Option Guard) : Prop :=
  sites = intervals g held ∧
    ∀ request, Safe (requireAtAccess g sites request) [] ↔ request = none ∨ request = held

theorem interrupts (s : Shape) (held : Option Guard) :
    GuardResult (graph s) (intervals (graph s) held) held := by
  refine ⟨rfl, fun request => ?_⟩
  let g := requireAtAccess (graph s) (intervals (graph s) held) request
  constructor
  · intro safe
    have walk : WalkFrom g g.entry (lockPath s) := by
      cases s
      · exact .step (by change (0, 1) ∈ (graph .removeId).edges; decide) (.here 1)
      · exact .here 0
      · exact .here 0
    obtain ⟨_, ok⟩ := (safe _ walk).1
    have necessary : (foldEffects g (lockPath s) []).isSome = true →
        request = none ∨ request = held := by
      rcases held with _ | (_ | _) <;> rcases request with _ | (_ | _) <;> cases s <;> decide
    exact necessary (congrArg Option.isSome ok)
  · intro valid
    let inv : Inv := Array.ofFn fun i : Fin (graph s).n =>
      some (match s with
        | .removeId => []
        | _ => if i.val == 0 then [] else held.toList.map Guard.token)
    apply sound _ _ inv (by change (graph s).entry < (graph s).n; cases s <;> decide)
    rcases valid with h | h <;> rw [h] <;> rcases held with _ | (_ | _) <;> cases s <;> decide

theorem fdInterrupts (rt : Bool) :
    GuardResult (mapFdGraph rt) (intervals (mapFdGraph rt) (some .bh)) (some .bh) := by
  refine ⟨rfl, fun request => ?_⟩
  let g := requireAtAccess (mapFdGraph rt) (intervals (mapFdGraph rt) (some .bh)) request
  constructor
  · intro safe
    have walk : WalkFrom g g.entry [0, 1, 2, 3] := by
      repeat' first | exact .here _ | refine .step (by simp [g, requireAtAccess, mapFdGraph]) ?_
    obtain ⟨_, ok⟩ := (safe _ walk).1
    have necessary : (foldEffects g [0, 1, 2, 3] []).isSome = true →
        request = none ∨ request = some .bh := by
      rcases request with _ | (_ | _) <;> cases rt <;> decide
    exact necessary (congrArg Option.isSome ok)
  · intro valid
    let inv : Inv := Array.ofFn fun i : Fin 10 =>
      some (if i.val == 4 || i.val == 5 then ["bh"] else [])
    apply sound _ _ inv (by change 0 < 10; decide)
    rcases valid with rfl | rfl <;> cases rt <;> decide

/- Keep the helper identity and contract alongside its observations. Several
helpers have equal graphs, so counting graphs cannot establish coverage. -/
structure Contract where
  name : String
  shape : Shape
  variant : Variant

def registry : List Contract :=
  [⟨"bpf_map_free_id", .removeId, .irqsave⟩,
   ⟨"bpf_prog_free_id", .removeId, .irqsave⟩,
   ⟨"bpf_link_free_id", .removeId, .bh⟩,
   ⟨"bpf_map_get_curr_or_next", .iterate, .bh⟩,
   ⟨"bpf_prog_get_curr_or_next", .iterate, .bh⟩,
   ⟨"bpf_link_get_curr_or_next", .iterateLink, .bh⟩]

structure Helper where
  spec : Contract
  cfg : Cfg
  conflict : Option (List Nat)
  guards : Sites

structure Descriptor where
  name : String
  cfg : Cfg
  branches : List (Nat × Nat × Nat)
  miss : Nat
  threshold : Nat
  guards : Sites

structure Evidence where
  helpers : List Helper
  fd : Option Descriptor

def expectedHelper (rt : Bool) (spec : Contract) : Helper :=
  let g := graph spec.shape
  ⟨spec, g, if rt then some (lockPath spec.shape) else none,
   intervals g (provided rt spec.variant)⟩

def expected (rt bpf : Bool) : Evidence :=
  if bpf then
    ⟨registry.map (expectedHelper rt),
     some ⟨"bpf_map_get_fd_by_id", mapFdGraph rt, fdBranches rt, 2, 4096,
           intervals (mapFdGraph rt) (some .bh)⟩⟩
  else ⟨[], none⟩

def Checked (rt : Bool) (e : Evidence) : Prop :=
  (∀ h ∈ e.helpers, Safe (lower rt false h.cfg) [] ∧
    AtomicResult (lower rt true h.cfg) h.conflict ∧
    GuardResult h.cfg h.guards (provided rt h.spec.variant)) ∧
  (∀ d, e.fd = some d → FdResult rt d.cfg ∧
    ReferenceResult rt d.cfg d.branches d.miss d.threshold ∧
    GuardResult d.cfg d.guards (some .bh))

abbrev Sample := Bool × Bool × Bool × Evidence

/-- Every mode occurs and every sample for that mode has exactly its
expected evidence, including the empty observations with BPF disabled. -/
def Matrix (rows : List Sample) : Prop :=
  ∀ rt smp bpf e, (rt, smp, bpf, e) ∈ rows ↔ e = expected rt bpf

theorem checked {rows : List Sample} (matrix : Matrix rows) {rt smp bpf e}
    (row : (rt, smp, bpf, e) ∈ rows) : Checked rt e := by
  rw [(matrix ..).mp row]
  cases bpf
  · simp [Checked, expected]
  constructor
  · intro h member
    obtain ⟨⟨_, shape, variant⟩, _, rfl⟩ := List.mem_map.mp member
    exact ⟨safe shape rt, atomicResult shape rt, interrupts shape (provided rt variant)⟩
  · intro d hd
    cases Option.some.inj hd
    exact ⟨mapFd rt, references rt, fdInterrupts rt⟩

theorem smp_invariant {rows : List Sample} (matrix : Matrix rows) (rt bpf : Bool) :
    ∃ e, (rt, true, bpf, e) ∈ rows ∧ (rt, false, bpf, e) ∈ rows ∧ Checked rt e := by
  have up := (matrix rt false bpf _).mpr rfl
  exact ⟨expected rt bpf, (matrix ..).mpr rfl, up, checked matrix up⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in [``access_requires_lock, ``sound, ``safe, ``bypass, ``atomicResult,
            ``fdGuards, ``mapFd, ``references, ``missingRelease, ``interrupts, ``fdInterrupts,
            ``checked, ``smp_invariant] do
    unless Klean.constantOk env c do throwError "AxiomGate failed on {c}"

end LinuxIdr
