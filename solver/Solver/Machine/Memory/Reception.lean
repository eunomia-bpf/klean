import Solver.Machine.Memory

namespace Solver.Machine.Memory.Reception
open Solver.Core

variable {P : Platform} {m : MemoryModel} {M : MachineSemantics (platform P m)}
  {pending : State P m → List Transfer} {s t : State P m} {x : PhysAddr} {b : UInt8}

/-- A completion names only a device and transaction. Recover the physical
destination from the outstanding list, never from a fresh translation. -/
def Completion {Q : Platform} (pending : MachineState Q → List Transfer) (s : MachineState Q)
    (l : Label) (t : MachineState Q) : Prop :=
  match l with
  | .vis (.dmaCompletion d id) =>
    ∃ tx ∈ pending s, tx.dev = d ∧ tx.id = id ∧
      t.memory = DMA.commit s.memory tx ∧ pending t = (pending s).erase tx
  | _ => t.memory = s.memory

theorem dma_completion {base : Platform} {spec : DeviceSpec}
    {u w : DMA.State base spec} {l : Label} (step : DMA.Step base spec u l w)
    (other : ∀ e, l = .vis e → e.category ≠ .cpuMem) :
    Completion (fun z : DMA.State base spec => z.iommu.outstanding) u l w := by
  cases step with
  | complete tx _ present => exact ⟨tx, present, rfl, rfl, rfl, rfl⟩
  | io _ _ a _ _ _ =>
    cases a with
    | mk space _ _ _ write => cases space <;> cases write <;> rfl
  | issue => unfold DMA.transferEvent; split <;> rfl
  | cpuWrite => exact (other _ rfl rfl).elim
  | _ => rfl

/-- Coherent inbound path. CPU steps can also advance their control state.
Other hardware may update the device, controller or translation caches. -/
def Frame (M : MachineSemantics (platform P m)) (pending : State P m → List Transfer) : Prop :=
  ∀ s l t, M.step s l t →
    (∃ u, Step P m s l u ∧ t.memorySys = u.memorySys ∧ t.memory = u.memory) ∨
    (t.memorySys = s.memorySys ∧ (∀ e, l = .vis e → e.category ≠ .cpuMem) ∧
      Completion pending s l t)

theorem Frame.queues (frame : Frame M pending) : QueueProjection (P := P) (m := m) M := by
  intro a l z step
  rcases frame a l z step with ⟨u, mem, same, _⟩ | ⟨same, other, _⟩
  · exact .inl ⟨u, mem, same⟩
  · exact .inr ⟨by rw [same], by rw [same], other⟩

theorem committed (frame : Frame M pending) {tx : Transfer}
    (done : M.step s (.vis (.dmaCompletion tx.dev tx.id)) t)
    (unique : ∀ y ∈ pending s, y.dev = tx.dev → y.id = tx.id → y = tx)
    (write : tx.payload = some b) (clean : DrainedAt s.memorySys tx.pa) :
    tx ∈ pending s ∧ pending t = (pending s).erase tx ∧
      Stable t tx.pa b (dmaView t tx.pa) := by
  rcases frame _ _ _ done with ⟨_, mem, _⟩ | ⟨same, _, commit⟩
  · cases mem
  · obtain ⟨y, present, dev, id, ram, removed⟩ := commit
    have eq := unique y present dev id
    subst y
    exact ⟨present, removed, by rw [same]; exact clean, by simp [ram, DMA.commit, write], rfl⟩

/-- Without physical addresses in completion labels, conservatively reject
another completion until the load. CPU writes are checked by address. -/
def Unchanged (x : PhysAddr) (tr : Trace) : Prop :=
  ∀ l ∈ tr, ¬ WritesByte x l ∧ ∀ d id, l ≠ .vis (.dmaCompletion d id)

theorem preserve (frame : Frame M pending) {tr : Trace} {dma : UInt8}
    (run : Steps M s tr t) (quiet : Unchanged x tr) (before : Stable s x b dma) :
    Stable t x b dma := by
  induction run with
  | refl => exact before
  | @step a z _ l _ hs _ ih =>
    obtain ⟨noWrite, noCompletion⟩ := quiet l (List.mem_cons_self ..)
    apply ih (fun j hj => quiet j (List.mem_cons_of_mem _ hj))
    rcases frame a l z hs with ⟨u, mem, eq, ram⟩ | ⟨eq, _, effect⟩
    · simpa only [Stable, dmaView, eq, ram] using stable_step mem before noWrite
    · have ram : z.memory = a.memory := by
        cases l with
        | tau => exact effect
        | vis e => cases e <;> first | exact effect | exact (noCompletion _ _ rfl).elim
      simpa only [Stable, dmaView, eq, ram] using before

/-- The TSO forwarding search skips stores to unrelated bytes. -/
theorem load_value (frame : Frame M pending) {c val dom order dma}
    (load : M.step s (.vis (.memRead c dom x 1 val order)) t)
    (stable : Stable s x b dma) : val = b.toUInt64 := by
  rcases frame _ _ _ load with ⟨_, mem, _⟩ | ⟨_, other, _⟩
  · cases mem
    have skip (xs : List Write) (absent : ∀ z, (x,z) ∉ xs) :
        xs.foldl (fun acc w => if w.1 = x then w.2 else acc) b = b := by
      induction xs with
      | nil => rfl
      | cons w ws ih =>
        have ne : w.1 ≠ x := by
          intro eq
          exact absent w.2 (by simp [← eq])
        rw [List.foldl_cons, ite_eq_right ne]
        exact ih fun z hz => absent z (List.mem_cons_of_mem _ hz)
    simp [read, stable.2.1, skip _ (stable.1 c).1]
  · exact (other _ rfl rfl).elim

end Solver.Machine.Memory.Reception
