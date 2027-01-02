import Solver.Core.Contract
import Solver.Resource.Compose
import Solver.Resource.Returns

/-!
# Checked summaries under nested handlers

`sound` describes a function that is never interrupted. Here a handler may start
between any two steps, on the same counter, and may be interrupted in turn. A
handler is a function of the checked table whose summary requires nothing and has
no nonzero net change. Each interrupted function then behaves as it does alone,
and the counter grows by at most the peaks of the active handlers.

The argument is stated once for any counter machine and used for both the plain
summaries (`Resource`) and the summaries paired with the returned class
(`Resource.Returns`).

Which functions a machine can start as handlers, the atomicity of one counter
action and a handler returning to the activation it interrupted are premises of
any use on a machine. Handlers that never return are covered as far as they run.
-/

namespace Solver.Resource.Nested
open Solver.Core

/-- A counter machine with the facts about handlers which nesting needs.
`entry p c h` says that `h` starts a handler of peak `p` with the counter at `c`. -/
structure Machine (S : Type) where
  step : S → S → Prop
  runs : S → S → Prop
  refl : ∀ s, runs s s
  tail : ∀ {s u v}, runs s u → step u v → runs s v
  count : S → Nat
  failed : S → Bool
  done : S → Prop
  /-- The interrupted state, with the counter of the finished handler. -/
  resume : S → S → S
  resume_eq : ∀ s u, count u = count s → failed u = false → resume s u = s
  entry : Nat → Nat → S → Prop
  safe : ∀ {p c h u}, entry p c h → runs h u →
    failed u = false ∧ count u ≤ c + p ∧ (done u → count u = c)

variable {S : Type} {M : Machine S}

/-- Activations, the running one first. The counter is that of the head. The
others keep the value at which they were interrupted. -/
inductive Step (M : Machine S) : List S → List S → Prop where
  | run {s u k} : M.step s u → Step M (s :: k) (u :: k)
  | interrupt {s k p h} : M.entry p (M.count s) h → Step M (s :: k) (h :: s :: k)
  | resume {u s k} : M.done u → Step M (u :: s :: k) (M.resume s u :: k)

inductive Steps (M : Machine S) : List S → List S → Prop where
  | refl (k) : Steps M k k
  | tail {k u v} : Steps M k u → Step M u v → Steps M k v

theorem Steps.trans {k u v : List S} (a : Steps M k u) (b : Steps M u v) : Steps M k v := by
  induction b with
  | refl => exact a
  | tail _ step ih => exact .tail ih step

/-- Every activation is an ordinary execution from its own entry. A handler is
entered at the value of the activation below it. The first list records the
peaks of the active handlers. -/
inductive Activations (M : Machine S) (start : S) : List Nat → List S → Prop where
  | outer {s} : M.runs start s → Activations M start [] [s]
  | handler {ps s k u p h} : M.entry p (M.count s) h → M.runs h u →
      Activations M start ps (s :: k) → Activations M start (p :: ps) (u :: s :: k)

/-- The outermost activation is reached without any interrupt. -/
theorem Activations.outermost {start : S} {ps : List Nat} {k : List S}
    (a : Activations M start ps k) : ∃ s, k.getLast? = some s ∧ M.runs start s := by
  induction a with
  | outer run => exact ⟨_, rfl, run⟩
  | handler _ _ _ ih =>
    obtain ⟨s, last, run⟩ := ih
    exact ⟨s, by rw [List.getLast?_cons_cons]; exact last, run⟩

theorem Activations.length {start : S} {ps : List Nat} {k : List S}
    (a : Activations M start ps k) : ps.length + 1 = k.length := by
  induction a with
  | outer _ => rfl
  | handler _ _ _ ih => simp only [List.length_cons] at ih ⊢; omega

/-- The running activation does not fail and stays below the active peaks. -/
theorem Activations.safe {start : S} {bound : Nat}
    (top : ∀ u, M.runs start u → M.failed u = false ∧ M.count u ≤ bound)
    {ps : List Nat} {s : S} {k : List S} (a : Activations M start ps (s :: k)) :
    M.failed s = false ∧ M.count s ≤ bound + ps.sum := by
  generalize e : s :: k = l at a
  induction a generalizing s k with
  | outer run =>
    cases e
    exact ⟨(top _ run).1, by simpa using (top _ run).2⟩
  | handler h run _ ih =>
    cases e
    have safe := M.safe h run
    have below := (ih rfl).2
    have := safe.2.1
    exact ⟨safe.1, by simp only [List.sum_cons]; omega⟩

private theorem preserve {start : S}
    {ps : List Nat} {k k' : List S} (a : Activations M start ps k) (step : Step M k k') :
    ∃ ps', Activations M start ps' k' := by
  cases step with
  | run one =>
    cases a with
    | outer run => exact ⟨_, .outer (M.tail run one)⟩
    | handler h run below => exact ⟨_, .handler h (M.tail run one) below⟩
  | interrupt h => exact ⟨_, .handler h (M.refl _) a⟩
  | @resume u s k done =>
    cases a with
    | @handler ps _ _ _ p h entered run below =>
      have safe := M.safe entered run
      rw [M.resume_eq s u (safe.2.2 done) safe.1]
      exact ⟨ps, below⟩

/-- Every nested execution decomposes into ordinary executions. -/
theorem reachable {start : S}
    {k : List S} (run : Steps M [start] k) : ∃ ps, Activations M start ps k := by
  induction run with
  | refl => exact ⟨[], .outer (M.refl _)⟩
  | tail _ step ih =>
    obtain ⟨_, a⟩ := ih
    exact preserve a step

/-- `outer` states that the interrupted function is in a state it reaches alone,
so `alone` holds of it, including its net change on return. -/
structure Safe (M : Machine S) (start : S) (bound : Nat) (alone : S → Prop) (k : List S) :
    Prop where
  running : ∃ ps : List Nat, ps.length + 1 = k.length ∧ ∀ s ∈ k.head?,
    M.failed s = false ∧ M.count s ≤ bound + ps.sum
  outer : ∃ s, k.getLast? = some s ∧ M.runs start s ∧ alone s

variable {start : S} {bound : Nat} {alone : S → Prop}

theorem Machine.sound (each : ∀ u, M.runs start u → alone u)
    (within : ∀ u, alone u → M.failed u = false ∧ M.count u ≤ bound)
    {k : List S} (run : Steps M [start] k) : Safe M start bound alone k := by
  have top := fun u r => within u (each u r)
  obtain ⟨ps, a⟩ := reachable run
  obtain ⟨s, last, reached⟩ := a.outermost
  refine ⟨⟨ps, a.length, fun u head => ?_⟩, s, last, reached, each s reached⟩
  cases k with
  | nil => simp at head
  | cons v k =>
    obtain rfl : v = u := by simpa using head
    exact a.safe top

section Concrete
variable {P : Platform}

def contract (read : MachineState P → List S) (M : Machine S) (start : S) (bound : Nat)
    (alone : S → Prop) : Contract P where
  pre m := read m = [start]
  post m := Safe M start bound alone (read m)
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

/-- The observation of the activations is a premise. One machine step may
correspond to no nested step or to several. -/
def residual (M : Machine S) (MS : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → List S) (start : S) : List Assumption :=
  [⟨"entry, activations and counter binding", .binaryBinding, read init = [start]⟩,
   ⟨"handler entry and return, atomic counter actions and excluded writers", .binaryBinding,
    ∀ m l m', Reachable MS init m → MS.step m l m' → Steps M (read m) (read m')⟩]

theorem Machine.verified (each : ∀ u, M.runs start u → alone u)
    (within : ∀ u, alone u → M.failed u = false ∧ M.count u ≤ bound)
    (MS : MachineSemantics P) (init : MachineState P) (read : MachineState P → List S)
    (ledger : AllAssumptionsHold (residual M MS init read start)) :
    ContractSatisfied MS init (contract read M start bound alone) := by
  have first := ledger.1
  refine ⟨first, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro m reach
  have both : Reachable MS init m ∧ Steps M [start] (read m) := by
    refine Reachable.invariant_induction (M := MS) (init := init)
      (Inv := fun m => Reachable MS init m ∧ Steps M [start] (read m))
      ⟨.refl _, by rw [first]; exact .refl _⟩ ?_ m reach
    intro a l b h step
    exact ⟨h.1.step step, h.2.trans (ledger.2.1 a l b h.1 step)⟩
  exact Machine.sound each within both.2

end Concrete

/-! ## Plain summaries -/

/-- The summary condition on a handler. -/
def balanced (s : Summary) : Bool := s.req == 0 && s.deltas.all (· == 0)

structure Handler (t : Tree) (g : Nat) (G : Fn) (B : Block) : Prop where
  found : t.lookup g = some G
  first : G.blocks[0]? = some B
  balanced : balanced G.sum = true

/-- Executable test that `g` may be started as a handler of the table. -/
def admits (t : Tree) (g : Nat) : Bool :=
  match t.lookup g with
  | some G => G.blocks[0]?.isSome && balanced G.sum
  | none => false

theorem admits_handler {t : Tree} {g : Nat} (h : admits t g = true) :
    ∃ G B, Handler t g G B := by
  unfold admits at h
  split at h
  next G found =>
    obtain ⟨entry, free⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨B, first⟩ := Option.isSome_iff_exists.mp entry
    exact ⟨G, B, found, first, free⟩
  next => cases h

/-- Lets a large table check its handlers in parts. -/
theorem admitsAppend {t : Tree} {a b : List Nat} (ha : a.all (admits t) = true)
    (hb : b.all (admits t) = true) : (a ++ b).all (admits t) = true := by
  rw [List.all_append, ha, hb]; rfl

private theorem handlerSafe {t : Tree} (ok : check t = true) {g : Nat} {G : Fn} {E : Block}
    {c : Nat} {u : State} (h : Handler t g G E) (run : Resource.Steps t (initial g E c) u) :
    u.failed = false ∧ u.count ≤ c + G.sum.peak ∧ (u.stack = [] → u.count = c) := by
  have free := Bool.and_eq_true_iff.mp h.balanced
  have safe := Resource.sound ok h.found h.first (c₀ := c) (by simp_all) run
  refine ⟨safe.noUnderflow, safe.bounded, fun done => ?_⟩
  obtain ⟨d, mem, value⟩ := safe.returned done
  have zero : d = 0 := by simpa using List.all_eq_true.mp free.2 d mem
  omega

/-- `allowed` selects the functions that may be started as handlers. -/
def machine (t : Tree) (ok : check t = true) (allowed : Nat → Prop) : Machine State where
  step := Resource.Step t
  runs := Resource.Steps t
  refl := .refl
  tail := .tail
  count := State.count
  failed := State.failed
  done u := u.stack = []
  resume s u := ⟨u.count, u.failed || s.failed, s.stack⟩
  resume_eq s u count live := by cases s; simp_all
  entry p c h := ∃ g G B, allowed g ∧ Handler t g G B ∧ p = G.sum.peak ∧ h = initial g B c
  safe := by
    rintro p c h u ⟨g, G, B, _, handler, rfl, rfl⟩ run
    exact handlerSafe ok handler run

/-- Nested executions of a checked plain table keep the interrupted function safe. -/
theorem sound {t : Tree} (ok : check t = true) {allowed : Nat → Prop} {f c₀ : Nat} {F : Fn}
    {B : Block} (hf : t.lookup f = some F) (hb : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀)
    {k : List State} (run : Steps (machine t ok allowed) [initial f B c₀] k) :
    Safe (machine t ok allowed) (initial f B c₀) (c₀ + F.sum.peak) (Resource.Safe F.sum c₀) k :=
  Machine.sound (fun _ r => Resource.sound ok hf hb req r)
    (fun _ safe => ⟨safe.noUnderflow, safe.bounded⟩) run

theorem verified {t : Tree} (ok : check t = true) {allowed : Nat → Prop} {f c₀ : Nat} {F : Fn}
    {B : Block} (hf : t.lookup f = some F) (hb : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀)
    {P : Platform} (MS : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → List State)
    (ledger : AllAssumptionsHold
      (residual (machine t ok allowed) MS init read (initial f B c₀))) :
    ContractSatisfied MS init (contract read (machine t ok allowed) (initial f B c₀)
      (c₀ + F.sum.peak) (Resource.Safe F.sum c₀)) :=
  Machine.verified (fun _ r => Resource.sound ok hf hb req r)
    (fun _ safe => ⟨safe.noUnderflow, safe.bounded⟩) MS init read ledger

/-! ## Summaries paired with the returned class -/

namespace Paired
open Solver.Resource.Returns (Graph Val)

def balanced (s : Returns.Summary) : Bool := s.req == 0 && s.outs.all (·.delta == 0)

structure Handler (g : Graph) (i : Nat) (G : Returns.Fn) (B : Returns.Block) : Prop where
  found : g[i]? = some G
  first : G.blocks[0]? = some B
  balanced : balanced G.sum = true

def admits (g : Graph) (i : Nat) : Bool :=
  match g[i]? with
  | some G => G.blocks[0]?.isSome && balanced G.sum
  | none => false

theorem admits_handler {g : Graph} {i : Nat} (h : admits g i = true) :
    ∃ G B, Handler g i G B := by
  unfold admits at h
  split at h
  next G found =>
    obtain ⟨entry, free⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨B, first⟩ := Option.isSome_iff_exists.mp entry
    exact ⟨G, B, found, first, free⟩
  next => cases h

theorem admitsAppend {g : Graph} {a b : List Nat} (ha : a.all (admits g) = true)
    (hb : b.all (admits g) = true) : (a ++ b).all (admits g) = true := by
  rw [List.all_append, ha, hb]; rfl

private theorem handlerSafe {g : Graph} (ok : Returns.check g = true) {i : Nat} {G : Returns.Fn}
    {E : Returns.Block} {c : Nat} {ρ : Val} {u : Returns.State} (h : Handler g i G E)
    (run : Returns.Steps g (Returns.initial i E c ρ) u) :
    u.failed = false ∧ u.count ≤ c + G.sum.peak ∧ (u.stack = [] → u.count = c) := by
  have free := Bool.and_eq_true_iff.mp h.balanced
  have safe := Returns.sound ok h.found h.first (c₀ := c) (by simp_all) run
  refine ⟨safe.noUnderflow, safe.bounded, fun done => ?_⟩
  obtain ⟨o, mem, value, _⟩ := safe.returned done
  have zero : o.delta = 0 := by simpa using List.all_eq_true.mp free.2 o mem
  omega

/-- A handler starts with any value classes and leaves those of the interrupted
activation, including its last returned class. -/
def machine (g : Graph) (ok : Returns.check g = true) (allowed : Nat → Prop) :
    Machine Returns.State where
  step := Returns.Step g
  runs := Returns.Steps g
  refl := .refl
  tail := .tail
  count := Returns.State.count
  failed := Returns.State.failed
  done u := u.stack = []
  resume s u := ⟨u.count, u.failed || s.failed, s.result, s.stack⟩
  resume_eq s u count live := by cases s; simp_all
  entry p c h := ∃ i G B ρ, allowed i ∧ Handler g i G B ∧ p = G.sum.peak ∧ h = Returns.initial i B c ρ
  safe := by
    rintro p c h u ⟨i, G, B, ρ, _, handler, rfl, rfl⟩ run
    exact handlerSafe ok handler run

theorem sound {g : Graph} (ok : Returns.check g = true) {allowed : Nat → Prop} {f c₀ : Nat}
    {F : Returns.Fn} {B : Returns.Block} (hf : g[f]? = some F) (hb : F.blocks[0]? = some B)
    (req : F.sum.req ≤ c₀) {ρ : Val} {k : List Returns.State}
    (run : Steps (machine g ok allowed) [Returns.initial f B c₀ ρ] k) :
    Safe (machine g ok allowed) (Returns.initial f B c₀ ρ) (c₀ + F.sum.peak)
      (Returns.Safe F.sum c₀) k :=
  Machine.sound (fun _ r => Returns.sound ok hf hb req r)
    (fun _ safe => ⟨safe.noUnderflow, safe.bounded⟩) run

theorem verified {g : Graph} (ok : Returns.check g = true) {allowed : Nat → Prop} {f c₀ : Nat}
    {F : Returns.Fn} {B : Returns.Block} (hf : g[f]? = some F) (hb : F.blocks[0]? = some B)
    (req : F.sum.req ≤ c₀) {ρ : Val} {P : Platform} (MS : MachineSemantics P)
    (init : MachineState P) (read : MachineState P → List Returns.State)
    (ledger : AllAssumptionsHold
      (residual (machine g ok allowed) MS init read (Returns.initial f B c₀ ρ))) :
    ContractSatisfied MS init (contract read (machine g ok allowed) (Returns.initial f B c₀ ρ)
      (c₀ + F.sum.peak) (Returns.Safe F.sum c₀)) :=
  Machine.verified (fun _ r => Returns.sound ok hf hb req r)
    (fun _ safe => ⟨safe.noUnderflow, safe.bounded⟩) MS init read ledger

end Paired
end Solver.Resource.Nested
