import Solver.Core.Contract
import Solver.Resource.Compose

/-!
# Checked summaries under nested handlers

`Resource.sound` describes a function that is never interrupted. Here a handler
may start between any two steps, on the same counter, and may be interrupted in
turn. A handler is a function of the checked table whose summary requires
nothing and has no nonzero net change. Each interrupted function then behaves as
it does alone, and the counter grows by at most the peaks of the active handlers.

Which functions a machine can start as handlers, the atomicity of one counter
action and a handler returning to the activation it interrupted are premises of
any use on a machine. Handlers that never return are covered as far as they run.
-/

namespace Solver.Resource.Nested
open Solver.Core

/-- The summary condition on a handler. -/
def balanced (s : Summary) : Bool :=
  s.req == 0 && s.deltas.all (· == 0) && s.consts.isEmpty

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

/-- Activations, the running one first. The counter is the `count` of the head.
The others keep the value at which they were interrupted. `allowed` selects the
functions that may be started as handlers. -/
inductive Step (t : Tree) (allowed : Nat → Prop) : List State → List State → Prop where
  | run {s u k} : Resource.Step t s u → Step t allowed (s :: k) (u :: k)
  | interrupt {s k g G B} : allowed g → Handler t g G B →
      Step t allowed (s :: k) (initial g B s.count :: s :: k)
  | resume {u s k} : u.stack = [] →
      Step t allowed (u :: s :: k) (⟨u.count, u.failed || s.failed, s.stack⟩ :: k)

inductive Steps (t : Tree) (allowed : Nat → Prop) : List State → List State → Prop where
  | refl (k) : Steps t allowed k k
  | tail {k u v} : Steps t allowed k u → Step t allowed u v → Steps t allowed k v

theorem Steps.trans {t : Tree} {allowed : Nat → Prop} {k u v : List State}
    (a : Steps t allowed k u) (b : Steps t allowed u v) : Steps t allowed k v := by
  induction b with
  | refl => exact a
  | tail _ step ih => exact .tail ih step

/-- Every activation is an ordinary execution from its own entry. A handler is
entered at the value of the activation below it. The first list records the
summaries of the active handlers. -/
inductive Activations (t : Tree) (start : State) : List Summary → List State → Prop where
  | outer {s} : Resource.Steps t start s → Activations t start [] [s]
  | handler {hs s k u g G B} : Handler t g G B →
      Resource.Steps t (initial g B s.count) u →
      Activations t start hs (s :: k) →
      Activations t start (G.sum :: hs) (u :: s :: k)

/-- The outermost activation is reached without any interrupt. -/
theorem Activations.outermost {t : Tree} {start : State} {hs : List Summary} {k : List State}
    (a : Activations t start hs k) :
    ∃ s, k.getLast? = some s ∧ Resource.Steps t start s := by
  induction a with
  | outer run => exact ⟨_, rfl, run⟩
  | handler _ _ _ ih =>
    obtain ⟨s, last, run⟩ := ih
    exact ⟨s, by rw [List.getLast?_cons_cons]; exact last, run⟩

variable {t : Tree} {allowed : Nat → Prop} {f c₀ : Nat} {F : Fn} {B : Block}

private theorem handlerSafe (ok : check t = true) {g : Nat} {G : Fn} {E : Block} {c : Nat}
    {u : State} (h : Handler t g G E) (run : Resource.Steps t (initial g E c) u) :
    Safe G.sum c u := by
  have free := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.balanced).1).1
  exact Resource.sound ok h.found h.first (by simp_all) run

/-- The running activation does not fail and stays below the active peaks. -/
theorem Activations.safe (ok : check t = true) (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀) {hs : List Summary} {s : State}
    {k : List State} (a : Activations t (initial f B c₀) hs (s :: k)) :
    s.failed = false ∧ s.count ≤ c₀ + F.sum.peak + (hs.map Summary.peak).sum := by
  generalize e : s :: k = l at a
  induction a generalizing s k with
  | outer run =>
    cases e
    have safe := Resource.sound ok hf hb req run
    exact ⟨safe.noUnderflow, by simpa using safe.bounded⟩
  | handler h run _ ih =>
    cases e
    have safe := handlerSafe ok h run
    have below := (ih rfl).2
    have := safe.bounded
    exact ⟨safe.noUnderflow, by simp only [List.map_cons, List.sum_cons]; omega⟩

private theorem preserve (ok : check t = true) (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀) {hs : List Summary}
    {k k' : List State} (a : Activations t (initial f B c₀) hs k)
    (step : Step t allowed k k') : ∃ hs', Activations t (initial f B c₀) hs' k' := by
  cases step with
  | run one =>
    cases a with
    | outer run => exact ⟨_, .outer (run.tail one)⟩
    | handler h run below => exact ⟨_, .handler h (run.tail one) below⟩
  | interrupt _ h => exact ⟨_, .handler h (.refl _) a⟩
  | @resume u s k done =>
    cases a with
    | @handler hs _ _ _ g G E h run below =>
      have safe := handlerSafe ok h run
      have live := (below.safe ok hf hb req).1
      obtain ⟨net, free⟩ := Bool.and_eq_true_iff.mp h.balanced
      obtain ⟨d, mem, value⟩ : ∃ d ∈ G.sum.deltas, (u.count : Int) = s.count + d := by
        rcases safe.returned done with relative | constant
        · exact relative
        · rw [List.isEmpty_iff.mp free] at constant
          cases constant
      have zero : d = 0 := by
        simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp net).2 d mem
      have same : (⟨u.count, u.failed || s.failed, s.stack⟩ : State) = s := by
        have count : u.count = s.count := by omega
        rw [count, safe.noUnderflow, Bool.false_or]
      rw [same]
      exact ⟨hs, below⟩

/-- Every nested execution decomposes into ordinary executions. -/
theorem reachable (ok : check t = true) (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀) {k : List State}
    (run : Steps t allowed [initial f B c₀] k) :
    ∃ hs, Activations t (initial f B c₀) hs k := by
  induction run with
  | refl => exact ⟨[], .outer (.refl _)⟩
  | tail _ step ih =>
    obtain ⟨_, a⟩ := ih
    exact preserve ok hf hb req a step

/-- `outer` states that the interrupted function is in a state it reaches alone,
so `Resource.Safe` holds of it, including its net change on return. -/
structure Safe (t : Tree) (f : Nat) (F : Fn) (B : Block) (c₀ : Nat) (k : List State) : Prop where
  running : ∃ hs : List Summary, hs.length + 1 = k.length ∧ ∀ s ∈ k.head?,
    s.failed = false ∧ s.count ≤ c₀ + F.sum.peak + (hs.map Summary.peak).sum
  outer : ∃ s, k.getLast? = some s ∧ Resource.Steps t (initial f B c₀) s ∧
    Resource.Safe F.sum c₀ s

theorem Activations.length {start : State} {hs : List Summary} {k : List State}
    (a : Activations t start hs k) : hs.length + 1 = k.length := by
  induction a with
  | outer _ => rfl
  | handler _ _ _ ih => simp only [List.length_cons] at ih ⊢; omega

theorem sound (ok : check t = true) (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀) {k : List State}
    (run : Steps t allowed [initial f B c₀] k) : Safe t f F B c₀ k := by
  obtain ⟨hs, a⟩ := reachable ok hf hb req run
  obtain ⟨s, last, alone⟩ := a.outermost
  refine ⟨⟨hs, a.length, fun u head => ?_⟩, s, last, alone, Resource.sound ok hf hb req alone⟩
  cases k with
  | nil => simp at head
  | cons v k =>
    obtain rfl : v = u := by simpa using head
    exact a.safe ok hf hb req

section Machine
variable {P : Platform}

def contract (read : MachineState P → List State) (t : Tree) (f : Nat) (F : Fn) (B : Block)
    (c₀ : Nat) : Contract P where
  pre m := read m = [initial f B c₀]
  post m := Safe t f F B c₀ (read m)
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

/-- The observation of the activations is a premise. One machine step may
correspond to no nested step or to several. -/
def residual (t : Tree) (allowed : Nat → Prop) (M : MachineSemantics P)
    (init : MachineState P) (read : MachineState P → List State) (f : Nat) (B : Block)
    (c₀ : Nat) : List Assumption :=
  [⟨"entry, activations and counter binding", .binaryBinding, read init = [initial f B c₀]⟩,
   ⟨"handler entry and return, atomic counter actions and excluded writers", .binaryBinding,
    ∀ m l m', Reachable M init m → M.step m l m' → Steps t allowed (read m) (read m')⟩]

theorem verified (ok : check t = true) (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀) (M : MachineSemantics P)
    (init : MachineState P) (read : MachineState P → List State)
    (ledger : AllAssumptionsHold (residual t allowed M init read f B c₀)) :
    ContractSatisfied M init (contract read t f F B c₀) := by
  have first := ledger.1
  refine ⟨first, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro m reach
  have both : Reachable M init m ∧ Steps t allowed [initial f B c₀] (read m) := by
    refine Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun m => Reachable M init m ∧ Steps t allowed [initial f B c₀] (read m))
      ⟨.refl _, by rw [first]; exact .refl _⟩ ?_ m reach
    intro a l b h step
    exact ⟨h.1.step step, h.2.trans (ledger.2.1 a l b h.1 step)⟩
  exact sound ok hf hb req both.2

end Machine
end Solver.Resource.Nested
