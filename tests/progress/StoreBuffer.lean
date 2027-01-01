import Solver.Machine.Memory.Progress

open Solver.Core Solver.Machine Solver.Machine.Memory

variable {P : Platform}

/-- Interrupt controller steps interleave with the buffered memory rules without
touching any store buffer, so the drain theorems apply to the combination. -/
def interrupted (ports : Interrupt.Ports (platform P .x86Tso)) :
    MachineSemantics (platform (Interrupt.platform P) .x86Tso) :=
  ⟨fun s l t => Step _ .x86Tso s l t ∨ Interrupt.Step ports s l t⟩

theorem interrupted_hosts (ports : Interrupt.Ports (platform P .x86Tso)) (c : CpuId) :
    Hosts (interrupted ports) c where
  includes _ _ _ h := .inl h
  frame s l t h := h.imp_right fun irq => by
    have same : t.memorySys = s.memorySys :=
      (Interrupt.memory_frame (P := platform P .x86Tso) irq).2
    exact congrArg (fun q : Queues => q.stores c) same

example (ports : Interrupt.Ports (platform P .x86Tso)) (c : CpuId)
    (r : Run (interrupted ports)) (fair : r.WeaklyFair (Drain c)) (n : Nat)
    (a : PhysAddr) (b : UInt8) (held : (a, b) ∈ (r.state n).memorySys.stores c) :
    ∃ m, n ≤ m ∧ r.Takes (Commits c a b) m :=
  eventually_commits (interrupted_hosts ports c) r fair held

variable (s : State P .x86Tso) (c : CpuId) (a : PhysAddr) (b : UInt8)

/-- A run which never propagates. Every safety rule permits it. -/
def stalled : Run (semantics P .x86Tso) where
  state _ := issue s c a b
  label _ := .tau
  next _ := .inr ⟨rfl, rfl⟩

theorem stalled_unfair (clean : s.memorySys.stores c = []) :
    ¬ (stalled s c a b).WeaklyFair (Drain c) := by
  intro fair
  have queue : (issue s c a b).memorySys.stores c = [(a, b)] := by
    simp [issue, put, clean]
  obtain ⟨m, _, _, _, w, popped⟩ := fair 0 (fun _ _ =>
    ⟨.tau, _, Step.propagate _ rfl queue, rfl, (a, b), by simp [buffer, put, stalled, queue]⟩)
  have := congrArg List.length popped
  simp [buffer, stalled] at this

def drained : State P .x86Tso :=
  { issue s c a b with
    memory := put (issue s c a b).memory a b
    memorySys := { (issue s c a b).memorySys with
      stores := put (issue s c a b).memorySys.stores c [] } }

def propagating (clean : s.memorySys.stores c = []) : Run (semantics P .x86Tso) where
  state
    | 0 => issue s c a b
    | _ + 1 => drained s c a b
  label _ := .tau
  next
    | 0 => .inl (Step.propagate _ rfl (by simp [issue, put, clean]))
    | _ + 1 => .inr ⟨rfl, rfl⟩

/-- The fairness premise is satisfiable: propagating once and then stopping is a
fair run of every buffer. -/
theorem propagating_fair (clean : ∀ j, s.memorySys.stores j = []) (j : CpuId) :
    (propagating s c a b (clean c)).WeaklyFair (Drain j) := by
  intro n enabled
  obtain ⟨l, t, _, _, w, popped⟩ := enabled (n + 1) (by omega)
  have empty : (drained s c a b).memorySys.stores j = [] := by
    by_cases same : j = c
    · simp [drained, put, same]
    · simp [drained, issue, put, same, clean j]
  change (drained s c a b).memorySys.stores j = _ at popped
  rw [empty] at popped
  cases popped

example (clean : ∀ j, s.memorySys.stores j = []) :
    ∃ m, (propagating s c a b (clean c)).Takes (Commits c a b) m := by
  obtain ⟨m, _, taken⟩ := eventually_commits (hosts_memory c) _
    (propagating_fair s c a b clean c) (n := 0) (a := a) (b := b)
    (by simp [propagating, issue, put, clean c])
  exact ⟨m, taken⟩
