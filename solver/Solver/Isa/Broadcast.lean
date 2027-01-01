import Solver.Machine.Arch.Broadcast
import Solver.Isa.JitRefinement

/-! Checked scalar rows and privileged invalidation sites share an
instruction address space. A compiler clobber labels retirement as in
the scalar table. Only a response can remove a pending request. -/
namespace Solver.Isa.Broadcast
open Solver.Core Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.Broadcast
open Jit

variable {p : Platform} {A : Type}

abbrev Sites := Word → Option (Code × EnvSpec.Asm.Site)

def bound (sites : Sites) (table : FamilyTable A) (pc : Word)
    (op : Code) (site : EnvSpec.Asm.Site) : Prop :=
  table pc = none ∧ sites pc = some (op, site)

def issued (cfg : Policy p) (sites : Sites) (table : FamilyTable A) (i : CpuId)
    (s : World p) (l : Label) (t : World p) : Prop :=
  let cpu := ((s.cpus i).arch : State).isa
  ∃ op site, bound sites table cpu.rip op site ∧ X64.fetch cpu 3 = op.bytes ∧
    ready cfg s i op ∧ l = marker site i ∧ t = issue cfg s i op

def hardware (cfg : Policy p) (sites : Sites) (table : FamilyTable A) :
    MachineSemantics (System p) where
  step s l t := (∃ i, issued cfg sites table i s l t) ∨ (response cfg).step s l t

variable (cfg : Policy p) (sites : Sites) (table : FamilyTable A)
  (b : Backend (System p) A X86.GPR)

def simulation (checked : b.Checked table) :
    ForwardSim (CpuRule.interleave (b.actual table) (hardware cfg sites table))
      (CpuRule.interleave (b.spec table) (hardware cfg sites table)) some :=
  b.simulation table checked _

/-- The descriptor uses the register file at launch, irrespective of
later scalar writes. The program supplies fetch permission, translation
coherence, opcode support, legal operands and the access drain condition. -/
def Effect (op : Code) (bs : Bytes) : Prop :=
  op.bytes = bs ∧ ∀ {P : Platform} {K V : Type} (policy : Policy P) (program : Sites)
    (rows : FamilyTable K) (site : EnvSpec.Asm.Site) (s : World P) (i : CpuId)
    (regs : RegMap V X86.GPR) (mem : MemRel),
    let a : State := (s.cpus i).arch
    bound program rows a.isa.rip op site → X64.fetch a.isa 3 = bs → ready policy s i op →
    let t := issue policy s i op
    let z : State := (t.cpus i).arch
    (hardware policy program rows).step s (marker site i) t ∧
    (X64.observe z.isa).project regs mem =
      { (X64.observe a.isa).project regs mem with pc := a.isa.rip + 3 } ∧
    z.shadow = false ∧ irqEnabled z = irqEnabled a ∧
    (t.cpus i).control = (s.cpus i).control ∧
    (∀ j, (t.cpus j).tlb = (s.cpus j).tlb) ∧
    (op = .invlpgb → ∀ j, j < policy.count →
      t.bus.2 i j = request a :: s.bus.2 i j ∧ ¬ ready policy t i .tlbsync) ∧
    (op = .tlbsync → empty s i ∧ policy.drained s i ∧ t.bus = s.bus)

theorem effect (op : Code) {bs : Bytes} (enc : op.bytes = bs) : Effect op bs := by
  subst bs
  refine ⟨rfl, ?_⟩
  intro P K V policy program rows site s i regs mem a pc fetch ok t z
  refine ⟨Or.inl ⟨i, op, site, pc, fetch, ok, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases op <;> simp only [z, t, issue, replaceCpu, ite_true] <;> rfl
  · cases op <;> simp [z, t, issue, replaceCpu, retire]
  · cases op <;> simp [z, t, issue, replaceCpu, retire, irqEnabled, a]
  · cases op <;> simp [t, issue, replaceCpu]
  · intro j
    by_cases e : j = i <;> cases op <;> simp [t, issue, replaceCpu, e]
  · rintro rfl j hj
    exact ⟨(launch policy s i j hj).1, (launch policy s i j hj).2.2⟩
  · rintro rfl
    exact ⟨(ok.2.2.2.2 rfl).1, (ok.2.2.2.2 rfl).2, rfl⟩

/-- The abstract scalar frame suffices even for calls and stores.
This machine has no page fills. Additional interference must preserve
the disjunction or separately rule out stale refills. -/
theorem protected_steps (checked : b.Checked table)
    {s t : World p} {tr : Trace} {i j : CpuId} {r : Request} {x : VirtAddr} {old : PhysAddr}
    (hit : cfg.selects r j x = true)
    (steps : Steps (CpuRule.interleave (b.actual table) (hardware cfg sites table)) s tr t)
    (start : Protected i j r x old s) : Protected i j r x old t := by
  obtain ⟨_, path, rfl⟩ := (simulation cfg sites table b checked).sound_steps steps (s₂ := s) rfl
  refine Steps.invariant_induction (Inv := Protected i j r x old) ?_ path start
  rintro u l v h (⟨k, d, ⟨_, _, _, _, tlb, _⟩, rfl⟩ | ⟨k, hk⟩ | response)
  · rcases h with queued | absent
    · exact Or.inl queued
    · right
      by_cases e : j = k
      · subst k
        simpa [replaceCpu, tlb] using absent
      · simpa [replaceCpu, e] using absent
  · obtain ⟨op, _, _, _, _, _, rfl⟩ := hk
    exact issue_preserves cfg k op h
  · exact response_preserves hit h response

/-- A visible compiler marker at a bound synchronization PC cannot come
from a scalar row, a different CPU, or an asynchronous acknowledgment. -/
theorem sync_step
    (pc : ∀ a, (b.observe a).pc = (a : State).isa.rip)
    {s t : World p} {i : CpuId} {site : EnvSpec.Asm.Site}
    (atSync : bound sites table ((s.cpus i).arch : State).isa.rip .tlbsync site)
    (step : (CpuRule.interleave (b.actual table) (hardware cfg sites table)).step
      s (.vis (.fence i .compilerBarrier)) t) :
    empty s i ∧ cfg.drained s i ∧ t = issue cfg s i .tlbsync := by
  rcases step with ⟨k, _, ⟨row, enabled, label, _⟩, _⟩ | ⟨k, hk⟩ | ⟨_, _, _, _, _, _, label, _⟩
  · have eq : i = k := by
      unfold Row.label at label
      split at label
      · cases label
      · unfold marker at label
        split at label <;> cases label
        rfl
    subst k
    have found := enabled.1
    rw [pc, atSync.1] at found
    contradiction
  · obtain ⟨op, _, found, _, ok, label, eq⟩ := hk
    unfold marker at label
    split at label <;> cases label
    cases Option.some.inj (found.2.symm.trans atSync.2)
    exact ⟨(ok.2.2.2.2 rfl).1, (ok.2.2.2.2 rfl).2, eq⟩
  · cases label

theorem completed (checked : b.Checked table)
    (pc : ∀ a, (b.observe a).pc = (a : State).isa.rip)
    {s u t : World p} {tr : Trace} {i j : CpuId} {x : VirtAddr} {site : EnvSpec.Asm.Site}
    (target : j < cfg.count) (hit : cfg.selects (request (s.cpus i).arch) j x = true)
    (steps : Steps (CpuRule.interleave (b.actual table) (hardware cfg sites table))
      (issue cfg s i .invlpgb) tr u)
    (atSync : bound sites table ((u.cpus i).arch : State).isa.rip .tlbsync site)
    (step : (CpuRule.interleave (b.actual table) (hardware cfg sites table)).step
      u (.vis (.fence i .compilerBarrier)) t) :
    ((t.cpus j).tlb : Tlb) x = none ∧ cfg.drained u i := by
  obtain ⟨done, drained, rfl⟩ := sync_step cfg sites table b pc atSync step
  refine ⟨?_, drained⟩
  have queued := (launch cfg s i j target).1
  have same : ((issue cfg u i .tlbsync).cpus j).tlb = (u.cpus j).tlb := by
    by_cases e : j = i <;> simp [issue, replaceCpu, e]
  rw [same]
  cases h : ((u.cpus j).tlb : Tlb) x with
  | none => rfl
  | some old =>
    have safe := protected_steps cfg sites table b checked (i := i) (old := old)
      hit steps (Or.inl (by rw [queued]; exact List.mem_cons_self))
    rcases safe with wait | absent
    · simp [done j] at wait
    · exact (absent h).elim

end Solver.Isa.Broadcast
