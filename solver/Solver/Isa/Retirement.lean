import Solver.Isa.Refinement

/-! Repeated execution of a single instruction site on one CPU.
An outstanding compiler marker must be emitted before the next issue.
The extra bit tracks the site continuation, separate from architectural
interrupt state and the enclosing platform's pending events. -/
namespace Solver.Isa.Retirement
open Solver.Core EnvSpec Klean.Isa.IsaDischarge

def platform (p : Platform) : Platform :=
  { p with PendingState := p.PendingState × Bool }

variable {p : Platform}

structure Action (p : Platform) where
  effect : p.ArchState → p.ArchState → Prop
  label : Label := .tau
  ready : p.MemoryState → Prop := fun _ => True

abbrev State (p : Platform) := MachineState (platform p)

def pending (s : State p) (i : CpuId) : Bool := (s.cpus i).pending.2

def put (s : State p) (i : CpuId) (b : p.ArchState) (due : Bool) : State p :=
  let c := s.cpus i
  replaceCpu s i { c with arch := b, pending := (c.pending.1, due) }

def machine (site : Asm.Site) (i : CpuId) (op : Action p) :
    MachineSemantics (platform p) where
  step s l t :=
    if pending s i then
      "memory" ∈ site.clobbers ∧ l = marker site i ∧ t = put s i (s.cpus i).arch false
    else
      op.ready s.memorySys ∧ l = op.label ∧ ∃ b, op.effect (s.cpus i).arch b ∧
        t = put s i b (site.clobbers.contains "memory")

theorem marker_only (site : Asm.Site) (i : CpuId) (op : Action p)
    {s t : State p} {l : Label} (due : pending s i = true)
    (h : (machine site i op).step s l t) :
    l = .vis (.fence i .compilerBarrier) ∧ ¬pending t i ∧
    (t.cpus i).arch = (s.cpus i).arch ∧ t.memorySys = s.memorySys := by
  simp only [machine, due, ite_true] at h
  obtain ⟨mem, rfl, rfl⟩ := h
  simp [marker, mem, pending, put, replaceCpu]

theorem complete (site : Asm.Site) (i : CpuId) (op : Action p)
    (s : State p) (b : p.ArchState) (start : pending s i = false)
    (ready : op.ready s.memorySys) (h : op.effect (s.cpus i).arch b) :
    Steps (machine site i op) s (siteTrace site i op.label) (put s i b false) := by
  have issue : (machine site i op).step s op.label (put s i b (site.clobbers.contains "memory")) := by
    simp only [machine, start, Bool.false_eq_true, ite_false]
    exact ⟨ready, trivial, b, h, rfl⟩
  unfold siteTrace
  split
  · next mem =>
    rw [mem] at issue
    refine Steps.step issue (Steps.single ?_)
    have overwrite : put (put s i b true) i ((put s i b true).cpus i).arch false =
        put s i b false := by
      simp [put, replaceCpu]
      funext j
      split <;> simp_all
    simp only [machine, overwrite]
    rw [ite_eq_left (by simp [pending, put, replaceCpu])]
    exact ⟨by simpa using mem, trivial, trivial⟩
  · next mem =>
    rw [Bool.eq_false_iff.mpr mem] at issue
    exact Steps.single issue

/-- Even an arbitrary finite execution starting and ending at a site
boundary has exactly one marker per clobbering instruction, in order. -/
theorem trace_shape (site : Asm.Site) (i : CpuId) (op : Action p)
    {s t : State p} {tr : Trace} (path : Steps (machine site i op) s tr t)
    (done : pending t i = false) :
    ∃ n, tr = (if pending s i then [marker site i] else []) ++
      (List.replicate n (siteTrace site i op.label)).flatten := by
  induction path with
  | refl => exact ⟨0, by simp [done]⟩
  | step h _ ih =>
    obtain ⟨n, eq⟩ := ih done
    simp only [machine] at h
    split at h
    · next due =>
      obtain ⟨_, rfl, rfl⟩ := h
      exact ⟨n, by rw [eq, ite_eq_left due]; simp [pending, put, replaceCpu]⟩
    · next free =>
      obtain ⟨_, rfl, b, _, rfl⟩ := h
      refine ⟨n + 1, ?_⟩
      rw [eq, ite_eq_right free, List.replicate_succ]
      unfold siteTrace
      cases mem : site.clobbers.contains "memory" <;>
        simp [pending, put, replaceCpu]

def refine (site : Asm.Site) (i : CpuId) {a b : Action p}
    (label : a.label = b.label) (ready : ∀ q, a.ready q → b.ready q)
    (effect : ∀ x y, a.effect x y → b.effect x y) :
    ForwardSim (machine site i a) (machine site i b) some where
  rel := Eq
  sim := by
    rintro s l t _ rfl h
    refine ⟨t, Steps.single (M := machine site i b) (l := l) ?_, rfl⟩
    simp only [machine] at h ⊢
    split at h <;> rename_i he
    · rw [ite_eq_left he]
      exact h
    · rw [ite_eq_right he]
      obtain ⟨hq, rfl, x, hx, ht⟩ := h
      exact ⟨ready _ hq, label, x, effect _ _ hx, ht⟩

def x86Action (p : Platform) (f : X86.Cpu → X86.Cpu) : Action (Machine.Arch.X86.platform p) where
  effect a b := a.isa.stopped = false ∧ b = Machine.Arch.X86.retire a (f a.isa)

def x86Sim (p : Platform) (site : Asm.Site) (i : CpuId) {op : X86.Instr} {f}
    (checked : x86 [op] f) :
    ForwardSim (machine site i (x86Action p (X86.step op))) (machine site i (x86Action p f)) some :=
  refine site i rfl (fun _ => id) (by
    rintro a _ ⟨live, rfl⟩
    exact ⟨live, congrArg (Machine.Arch.X86.retire a) (checked a.isa live).1⟩)

def armAction (p : Platform) (word : BitVec 32) (f : ArmState → ArmState) :
    Action (Machine.Arch.Arm.platform p) where
  effect a b := read_err a.isa = .None ∧ fetch_inst (read_pc a.isa) a.isa = some word ∧
    b = ({ a with isa := f a.isa } : Machine.Arch.Arm.State)

def armSim (p : Platform) (site : Asm.Site) (i : CpuId) {word : BitVec 32} {f}
    (checked : arm64 word f) :
    ForwardSim (machine site i (armAction p word stepi)) (machine site i (armAction p word f)) some :=
  refine site i rfl (fun _ => id) (by
    rintro a _ ⟨live, fetch, rfl⟩
    refine ⟨live, fetch, ?_⟩
    rw [(arm64_step checked a.isa live fetch).1])

end Solver.Isa.Retirement
