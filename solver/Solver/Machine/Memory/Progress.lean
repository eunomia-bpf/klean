import Solver.Machine.Memory
import Solver.Core.Progress

/-! Store buffers drain under fair propagation. The machine may interleave the
memory rules with any other agent which leaves the buffer in question alone.
Fairness of propagation is a premise about the run: the safety rules permit a
store to stay buffered forever. -/
namespace Solver.Machine.Memory
open Solver.Core

variable {P : Platform}

/-- The pending stores of processor `c`, oldest first. -/
abbrev buffer (s : State P .x86Tso) (c : CpuId) : List Write :=
  (s.memorySys : Queues).stores c

/-- Propagation of the oldest buffered store of processor `c`. -/
def Drain (c : CpuId) : StepSet (platform P .x86Tso) :=
  fun s l t => l = .tau ∧ ∃ w, buffer s c = w :: buffer t c

/-- The step which writes the buffered byte `b` of processor `c` to memory. -/
def Commits (c : CpuId) (a : PhysAddr) (b : UInt8) : StepSet (platform P .x86Tso) :=
  fun s l t => l = .tau ∧ buffer s c = (a, b) :: buffer t c ∧ t.memory a = b

/-- A machine containing the buffered memory rules, in which every other step
preserves the buffer of processor `c`. -/
structure Hosts (M : MachineSemantics (platform P .x86Tso)) (c : CpuId) : Prop where
  includes : ∀ s l t, Step P .x86Tso s l t → M.step s l t
  frame : ∀ s l t, M.step s l t → Step P .x86Tso s l t ∨ buffer t c = buffer s c

theorem hosts_memory (c : CpuId) : Hosts (semantics P .x86Tso) c :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => .inl h⟩

/-- The three ways a memory step can act on one buffer. -/
theorem step_buffer {s t : State P .x86Tso} {l : Label}
    (h : Step P .x86Tso s l t) (c : CpuId) :
    buffer t c = buffer s c ∨
    (∃ w, buffer t c = buffer s c ++ [w] ∧
      ∃ dom a v o, l = .vis (.memWrite c dom a 1 v o)) ∨
    (l = .tau ∧ ∃ a b, buffer s c = (a, b) :: buffer t c ∧ t.memory a = b) := by
  cases h with
  | load => exact .inl rfl
  | @store j dom o s _ _ a b =>
    by_cases strong : o = .seqCst
    · exact .inl (by simp [buffer, strong, commit])
    by_cases same : c = j
    · subst j
      exact .inr (.inl ⟨(a, b), by simp [buffer, strong, issue, put], _, _, _, _, rfl⟩)
    · exact .inl (by simp [buffer, strong, issue, put, same])
  | @propagate j a b tail _ _ fifo =>
    by_cases same : c = j
    · subst j
      refine .inr (.inr ⟨rfl, a, b, ?_, by simp [put]⟩)
      simpa [buffer, put] using fifo
    · exact .inl (by simp [buffer, put, same])
  | rmw => exact .inl (by simp [buffer, commit])
  | fence => exact .inl rfl
  | publish _ dev => cases dev
  | postWrite _ dev => cases dev
  | complete _ dev => cases dev
  | mmioRead _ dev => cases dev

private theorem drain_enabled {M : MachineSemantics (platform P .x86Tso)} {c : CpuId}
    (hosts : Hosts M c) {s : State P .x86Tso} (busy : buffer s c ≠ []) :
    Enabled M (Drain c) s := by
  cases queue : buffer s c with
  | nil => exact (busy queue).elim
  | cons w tail =>
    obtain ⟨a, b⟩ := w
    refine ⟨.tau, _, hosts.includes _ _ _ (Step.propagate s rfl queue), rfl, (a, b), ?_⟩
    simp [buffer, put, queue]

variable {M : MachineSemantics (platform P .x86Tso)} {c : CpuId}

/-- Every buffered store reaches memory, however many stores follow it. -/
theorem eventually_commits (hosts : Hosts M c) (r : Run M)
    (fair : r.WeaklyFair (Drain c)) {n : Nat} {a : PhysAddr} {b : UInt8}
    (held : (a, b) ∈ (r.state n).memorySys.stores c) :
    ∃ m, n ≤ m ∧ r.Takes (Commits c a b) m := by
  obtain ⟨front, back, queue⟩ := List.append_of_mem held
  refine r.eventually_takes (ι := Unit) Nat.lt_wfRel.wf (fun _ => Drain c) (fun _ => ())
    (fun _ => fair)
    (fun k s => ∃ front back, buffer s c = front ++ (a, b) :: back ∧ front.length = k)
    (Commits c a b) ?_ ?_ (k := front.length) ⟨front, back, queue, rfl⟩
  · intro k s _ ⟨front, back, queue, _⟩
    exact drain_enabled hosts (by rw [queue]; simp)
  intro k s l t _ ⟨front, back, queue, depth⟩ step
  have kept : buffer t c = buffer s c →
      (∃ front back, buffer t c = front ++ (a, b) :: back ∧ front.length = k) ∧
        ¬ Drain c s l t := by
    intro same
    refine ⟨⟨front, back, same.trans queue, depth⟩, fun ⟨_, w, popped⟩ => ?_⟩
    have := congrArg List.length popped
    rw [same] at this
    simp at this
  rcases hosts.frame s l t step with memory | same
  case inr => exact .inr (.inr (kept same))
  rcases step_buffer memory c with same | ⟨w, grown, _⟩ | ⟨quiet, a', b', popped, written⟩
  · exact .inr (.inr (kept same))
  · refine .inr (.inr ⟨⟨front, back ++ [w], by simp [grown, queue], depth⟩, ?_⟩)
    intro ⟨_, x, popped⟩
    have := congrArg List.length popped
    rw [grown] at this
    simp at this
    omega
  · rw [queue] at popped
    cases front with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at popped
      obtain ⟨⟨rfl, rfl⟩, rest⟩ := popped
      exact .inl ⟨quiet, by rw [queue, ← rest]; rfl, written⟩
    | cons head front =>
      simp only [List.cons_append, List.cons.injEq] at popped
      exact .inr (.inl ⟨front.length,
        show front.length < k from depth ▸ Nat.lt_succ_self _,
        front, back, popped.2.symm, rfl⟩)

/-- Once processor `c` stops storing, its buffer becomes and stays empty. -/
theorem eventually_empty (hosts : Hosts M c) (r : Run M)
    (fair : r.WeaklyFair (Drain c)) {n : Nat}
    (quiet : ∀ m, n ≤ m → ∀ dom a v o, r.label m ≠ .vis (.memWrite c dom a 1 v o))
    (frame : ∀ m, n ≤ m → Step P .x86Tso (r.state m) (r.label m) (r.state (m + 1)) ∨
      (r.state (m + 1)).memorySys.stores c = (r.state m).memorySys.stores c) :
    ∃ m, n ≤ m ∧ ∀ j, m ≤ j → (r.state j).memorySys.stores c = [] := by
  have shrink : ∀ m, n ≤ m → buffer (r.state (m + 1)) c = buffer (r.state m) c ∨
      ∃ w, buffer (r.state m) c = w :: buffer (r.state (m + 1)) c := by
    intro m after
    rcases frame m after with memory | same
    case inr => exact .inl same
    rcases step_buffer memory c with same | ⟨_, _, dom, a, v, o, wrote⟩ | ⟨_, a, b, popped, _⟩
    · exact .inl same
    · exact (quiet m after dom a v o wrote).elim
    · exact .inr ⟨_, popped⟩
  have closed : ∀ m, n ≤ m → buffer (r.state m) c = [] →
      ∀ j, m ≤ j → buffer (r.state j) c = [] := by
    intro m after empty j later
    induction later with
    | refl => exact empty
    | step later ih =>
      rcases shrink _ (Nat.le_trans after later) with same | ⟨w, popped⟩
      · exact same.trans ih
      · rw [ih] at popped
        cases popped
  suffices drains : ∀ k m, n ≤ m → (buffer (r.state m) c).length = k →
      ∃ j, m ≤ j ∧ buffer (r.state j) c = [] by
    obtain ⟨m, after, empty⟩ := drains _ n (Nat.le_refl n) rfl
    exact ⟨m, after, closed m after empty⟩
  intro k
  induction k using Nat.strongRecOn with
  | _ k lower =>
    intro m after length
    cases queue : buffer (r.state m) c with
    | nil => exact ⟨m, Nat.le_refl m, queue⟩
    | cons w tail =>
      obtain ⟨a, b⟩ := w
      have head : (a, b) ∈ (r.state m).memorySys.stores c := by
        change (a, b) ∈ buffer (r.state m) c
        rw [queue]
        exact List.mem_cons_self ..
      obtain ⟨j, later, taken⟩ := eventually_commits hosts r fair head
      have monotone : ∀ i, m ≤ i →
          (buffer (r.state i) c).length ≤ (buffer (r.state m) c).length := by
        intro i past
        induction past with
        | refl => exact Nat.le_refl _
        | step past ih =>
          rcases shrink _ (Nat.le_trans after past) with same | ⟨w, popped⟩
          · exact same ▸ ih
          · have := congrArg List.length popped
            simp only [List.length_cons, Nat.succ_eq_add_one] at this ih ⊢
            omega
      have popped := congrArg List.length taken.2.2.1
      have bound := monotone j later
      simp only [List.length_cons] at popped
      obtain ⟨i, past, empty⟩ := lower (buffer (r.state (j + 1)) c).length
        (by omega) (j + 1) (by omega) rfl
      exact ⟨i, by omega, empty⟩

end Solver.Machine.Memory
