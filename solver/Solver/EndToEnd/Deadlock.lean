import Solver.Core
import Solver.Machine.Interrupt

/-! Deadlock freedom from ranked waiting. Agents are threads, handlers or
devices. Resources are whatever can be waited for: locks, completions,
acknowledgements, or the return of a handler. The projection from machine
states to holders and waiters is supplied by the caller.

Every waiter must rank each resource it holds below the one it waits for.
This local condition excludes every finite set of agents waiting on one
another, however many agents and resources the system has. -/
namespace Solver.EndToEnd.Deadlock
open Solver.Core

structure Graph (Agent Res : Type) where
  holds : Agent → Res → Prop
  waits : Agent → Res → Prop

variable {Agent Res : Type} {g : Graph Agent Res}

def Ordered (g : Graph Agent Res) (rank : Res → Nat) : Prop :=
  ∀ a h w, g.holds a h → g.waits a w → rank h < rank w

/-- A nonempty finite set in which every member waits for a resource held by
a member. A resource with several holders blocks if any of them is stuck. -/
def Deadlocked (g : Graph Agent Res) : Prop :=
  ∃ stuck : List Agent, stuck ≠ [] ∧
    ∀ a ∈ stuck, ∃ r, g.waits a r ∧ ∃ b ∈ stuck, g.holds b r

private theorem exists_max {α : Type} (f : α → Nat) :
    ∀ l : List α, l ≠ [] → ∃ m ∈ l, ∀ b ∈ l, f b ≤ f m
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, .head _, by simp⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, mem, top⟩ := exists_max f (b :: rest) (by simp)
    by_cases le : f a ≤ f m
    · refine ⟨m, .tail _ mem, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le
      · exact top x hx
    · refine ⟨a, .head _, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact Nat.le_trans (top x hx) (Nat.le_of_lt (Nat.lt_of_not_le le))

theorem Ordered.not_deadlocked {rank : Res → Nat} (ordered : Ordered g rank) :
    ¬ Deadlocked g := by
  classical
  rintro ⟨stuck, nonempty, blocked⟩
  let wanted (a : Agent) : Nat :=
    if h : a ∈ stuck then rank (Classical.choose (blocked a h)) else 0
  have value (a : Agent) (h : a ∈ stuck) :
      wanted a = rank (Classical.choose (blocked a h)) := dite_eq_left h
  obtain ⟨m, mem, top⟩ := exists_max wanted stuck nonempty
  obtain ⟨_, b, bmem, held⟩ := Classical.choose_spec (blocked m mem)
  have higher := ordered b _ _ held (Classical.choose_spec (blocked b bmem)).1
  have le := top b bmem
  rw [value b bmem, value m mem] at le
  exact Nat.not_lt_of_le le higher

/-- If anyone waits, then some waited resource is free, or some holder of a
waited resource is not waiting at all. `agents` need only contain the waiters. -/
theorem Ordered.exists_runnable {rank : Res → Nat} (ordered : Ordered g rank)
    (agents : List Agent) (covers : ∀ a r, g.waits a r → a ∈ agents)
    {a : Agent} {r : Res} (waiting : g.waits a r) :
    (∃ b q, g.waits b q ∧ ∀ o, ¬ g.holds o q) ∨
      ∃ o b q, g.holds o q ∧ g.waits b q ∧ ∀ q', ¬ g.waits o q' := by
  classical
  refine Classical.byContradiction fun none => ordered.not_deadlocked ?_
  let waiters := agents.filter fun x => decide (∃ q, g.waits x q)
  have member (x : Agent) (q : Res) (h : g.waits x q) : x ∈ waiters :=
    List.mem_filter.mpr ⟨covers x q h, decide_eq_true ⟨q, h⟩⟩
  refine ⟨waiters, List.ne_nil_of_mem (member a r waiting), fun x hx => ?_⟩
  obtain ⟨q, wants⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  have ⟨o, held⟩ : ∃ o, g.holds o q :=
    Classical.byContradiction fun free =>
      none (.inl ⟨x, q, wants, fun o h => free ⟨o, h⟩⟩)
  have ⟨q', blocked⟩ : ∃ q', g.waits o q' :=
    Classical.byContradiction fun running =>
      none (.inr ⟨o, x, q, held, wants, fun q' h => running ⟨q', h⟩⟩)
  exact ⟨q, wants, o, member o q' blocked, held⟩

/-- A certificate lists the observed (held class, wanted class) pairs. Ranks
are found outside and only compared here. -/
def check {Class : Type} (rank : Class → Nat) (edges : List (Class × Class)) : Bool :=
  edges.all fun e => decide (rank e.1 < rank e.2)

/-- The coverage premise ties the table to the graph: no nesting is omitted. -/
theorem check_sound {Class : Type} {rank : Class → Nat} {edges : List (Class × Class)}
    (classOf : Res → Class) (ok : check rank edges = true)
    (cover : ∀ a h w, g.holds a h → g.waits a w → (classOf h, classOf w) ∈ edges) :
    Ordered g (rank ∘ classOf) := fun a h w held wants =>
  of_decide_eq_true (List.all_eq_true.mp ok _ (cover a h w held wants))

section Machine
variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)
  (view : MachineState P → Graph Agent Res)

def contract : Contract P where
  pre s := s = init
  post s := ¬ Deadlocked (view s)
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

/-- The rank may differ between states, as when objects are renamed on reuse. -/
theorem satisfied
    (ordered : ∀ s, Reachable M init s → ∃ rank, Ordered (view s) rank) :
    ContractSatisfied M init (contract init view) where
  initPre := rfl
  stepGuar _ _ _ _ _ := trivial
  reachPost s reach :=
    have ⟨_, h⟩ := ordered s reach
    h.not_deadlocked
  traceOk _ _ _ := trivial

/-- A state with a waiter has a step, given that a free resource can be granted
and that a holder which waits for nothing can run. -/
theorem progress {s : MachineState P} {rank : Res → Nat} (ordered : Ordered (view s) rank)
    (agents : List Agent) (covers : ∀ a r, (view s).waits a r → a ∈ agents)
    {a : Agent} {r : Res} (waiting : (view s).waits a r)
    (grant : ∀ b q, (view s).waits b q → (∀ o, ¬ (view s).holds o q) → ∃ l t, M.step s l t)
    (run : ∀ o b q, (view s).holds o q → (view s).waits b q →
      (∀ q', ¬ (view s).waits o q') → ∃ l t, M.step s l t) :
    ∃ l t, M.step s l t := by
  rcases ordered.exists_runnable agents covers waiting with
    ⟨b, q, wants, free⟩ | ⟨o, b, q, held, wants, idle⟩
  · exact grant b q wants free
  · exact run o b q held wants idle

end Machine

/-! ## Nested handlers

A frame is `(cpu, d)`: depth `0` is the interrupted base context and larger
depths are handlers stacked on it. A suspended frame waits for the frames above
it to return, and each of those holds that resource. A running frame holds
nothing on this account unless it is a handler. -/
section Frames
variable {Lock : Type} (locks : Graph (CpuId × Nat) Lock) (depth : CpuId → Nat)

abbrev FrameRes (Lock : Type) := Lock ⊕ (CpuId × Nat)

def frames : Graph (CpuId × Nat) (FrameRes Lock) where
  holds a
    | .inl l => locks.holds a l
    | .inr (c, d) => a.1 = c ∧ d < a.2 ∧ a.2 ≤ depth c
  waits a
    | .inl l => locks.waits a l
    | .inr (c, d) => a = (c, d) ∧ d < depth c

/-- `level c d` ranks the return to frame `d`. A lock held by a suspended
frame ranks below that return, and a lock awaited above it ranks higher. -/
structure Nesting (rank : Lock → Nat) (level : CpuId → Nat → Nat) : Prop where
  order : Ordered locks rank
  levels : ∀ c d k, d < k → k < depth c → level c d < level c k
  held : ∀ c d l, locks.holds (c, d) l → d < depth c → rank l < level c d
  awaited : ∀ c d k l, locks.waits (c, k) l → d < k → k ≤ depth c → level c d < rank l

theorem Nesting.ordered {rank : Lock → Nat} {level : CpuId → Nat → Nat}
    (n : Nesting locks depth rank level) :
    Ordered (frames locks depth) (Sum.elim rank fun p => level p.1 p.2) := by
  rintro ⟨c, k⟩ (h | ⟨i, d⟩) (w | ⟨j, e⟩) held wants
  · exact n.order _ _ _ held wants
  · obtain ⟨eq, below⟩ := wants
    cases eq
    exact n.held _ _ _ held below
  · obtain ⟨rfl, above, within⟩ := held
    exact n.awaited _ _ _ _ wants above within
  · obtain ⟨rfl, above, _⟩ := held
    obtain ⟨eq, below⟩ := wants
    cases eq
    exact n.levels _ _ _ above below

/-- A handler waiting for a lock that a frame beneath it holds can never be
granted it. No rank assignment accepts such a state. -/
theorem inversion_deadlocked {c d k : Nat} {l : Lock} (held : locks.holds (c, d) l)
    (wants : locks.waits (c, k) l) (above : d < k) (within : k ≤ depth c) :
    Deadlocked (frames locks depth) := by
  refine ⟨[(c, d), (c, k)], by simp, fun a mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨.inr (c, d), ⟨rfl, Nat.lt_of_lt_of_le above within⟩, (c, k), by simp,
      rfl, above, within⟩
  · rw [List.mem_singleton.mp mem]
    exact ⟨.inl l, wants, (c, d), .head _, held⟩

theorem Nesting.no_inversion {rank : Lock → Nat} {level : CpuId → Nat → Nat}
    (n : Nesting locks depth rank level) {c d k : Nat} {l : Lock}
    (held : locks.holds (c, d) l) (above : d < k) (within : k ≤ depth c) :
    ¬ locks.waits (c, k) l := fun wants =>
  (n.ordered locks depth).not_deadlocked
    (inversion_deadlocked locks depth held wants above within)

end Frames

section Controller
open Solver.Machine.Interrupt
variable {P : Platform} {Lock : Type} (M : MachineSemantics (platform P))
  (init : MachineState (platform P))
  (locks : MachineState (platform P) → Graph (CpuId × Nat) Lock)

/-- The nesting depth is the controller's in-service stack. -/
def serviceFrames (s : MachineState (platform P)) : Graph (CpuId × Nat) (FrameRes Lock) :=
  frames (locks s) fun c => (s.irq.inService c).length

theorem service_satisfied
    (nesting : ∀ s, Reachable M init s → ∃ rank level,
      Nesting (locks s) (fun c => (s.irq.inService c).length) rank level) :
    ContractSatisfied M init (contract init (serviceFrames locks)) :=
  satisfied M init _ fun s reach =>
    have ⟨_, _, n⟩ := nesting s reach
    ⟨_, n.ordered _ _⟩

end Controller

end Solver.EndToEnd.Deadlock
