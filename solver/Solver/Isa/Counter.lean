import Solver.Isa.Refinement
import Solver.Machine.Arch.Counter

/-! One selected instruction path. LFENCE has its own x86lean retirement
before sampling. Its sequential effect is silent. Ordering of speculative
loads and selection of executable bytes require separate platform evidence.
Only the final retirement can issue a compiler marker. -/
namespace Solver.Isa.Counter
open Solver.Core Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.Counter EnvSpec

structure Code where
  op : Machine.Arch.X86.Counter.Op
  fenced : Bool

def Code.bytes (code : Code) : List (BitVec 8) :=
  (if code.fenced then [0x0f, 0xae, 0xe8] else []) ++ code.op.bytes

def lfence : X86.Instr := ⟨.hintop .lfence, 3⟩

theorem lfence_checked : Klean.Isa.IsaDischarge.x86 [lfence] (fun cpu => cpu.advance 3) := by
  apply Klean.Isa.IsaDischarge.x86_one
  intro cpu live
  exact ⟨by simp [lfence, X86.step, live, X86.Cpu.advance, X86.Cpu.setRip], live⟩

inductive Phase where
  | fence | sample | barrier | done
  deriving DecidableEq

def Code.start (code : Code) : Phase := if code.fenced then .fence else .sample

def Code.input (code : Code) (a : State) : State :=
  if code.fenced then retire a (a.isa.advance 3) else a

theorem fence_shadow (a : State) (off : irqEnabled a = false) (live : a.isa.stopped = false) :
    let b := { sti a with isa := a.isa.advance 1 }
    let c := retire b (X86.step lfence b.isa)
    deliverable b = false ∧ deliverable c = true ∧ c.isa.rip = a.isa.rip + 4 := by
  intro b c
  have he : X86.step lfence b.isa = b.isa.advance 3 := (lfence_checked b.isa live).1
  refine ⟨(sti_shadow a off a.isa).2.1, (sti_shadow a off c.isa).2.2.1, ?_⟩
  unfold c
  rw [he]
  simp [b, retire, X86.Cpu.advance, BitVec.add_assoc]

abbrev base (p : Platform) : Platform :=
  { platform p with PendingState := p.PendingState × Phase }

variable {p : Platform}
abbrev World (p : Platform) := MachineState (base p)

def phase (s : World p) (i : CpuId) : Phase := (s.cpus i).pending.2

def put (s : World p) (i : CpuId) (a : State) (next : Phase) : World p :=
  let c := s.cpus i
  replaceCpu s i { c with arch := a, pending := (c.pending.1, next) }

abbrev Tag := Machine.Arch.X86.Counter.Op → Option (BitVec 32) → Nat

def event (tag : Tag) (i : CpuId) (op : Machine.Arch.X86.Counter.Op) (a : State) (r : Sample) : Label :=
  .vis (.readSysReg i (tag op (selector op a)) r.value.toNat.toUInt64)

def afterRead (site : Asm.Site) : Phase :=
  if site.clobbers.contains "memory" then .barrier else .done

def machine (code : Code) (site : Asm.Site) (i : CpuId) (tag : Tag) (src : Source)
    (exec : X86.Cpu → X86.Cpu) : MachineSemantics (base p) where
  step s l t :=
    let a : State := (s.cpus i).arch
    match phase s i with
    | .fence => code.fenced = true ∧ a.isa.stopped = false ∧ l = .tau ∧
        t = put s i (retire a (exec a.isa)) .sample
    | .sample => ∃ r, accepts src i code.op a r ∧ l = event tag i code.op a r ∧
        t = put s i (finish code.op a r) (afterRead site)
    | .barrier => "memory" ∈ site.clobbers ∧ l = marker site i ∧ t = put s i a .done
    | .done => False

def simulation (p : Platform) (code : Code) (site : Asm.Site) (i : CpuId) (tag : Tag)
    (actual spec : Source) (ok : AllAssumptionsHold [responses actual spec]) :
    ForwardSim (machine (p := p) code site i tag actual (X86.step lfence))
      (machine (p := p) code site i tag spec (fun cpu => cpu.advance 3)) some where
  rel := Eq
  sim := by
    rintro s l t _ rfl h
    refine ⟨t, Steps.single (M := machine code site i tag spec _) (l := l) ?_, rfl⟩
    simp only [machine] at h ⊢
    cases hph : phase s i <;> rw [hph] at h <;> first | exact h | skip
    · obtain ⟨f, live, label, eq⟩ := h
      have he : X86.step lfence ((s.cpus i).arch : State).isa =
          ((s.cpus i).arch : State).isa.advance 3 := (lfence_checked _ live).1
      exact ⟨f, live, label, by rwa [he] at eq⟩
    · obtain ⟨r, valid, rest⟩ := h
      exact ⟨r, ok.1 _ _ _ _ valid, rest⟩

abbrev run (code : Code) (site : Asm.Site) (i : CpuId) (tag : Tag) (src : Source) :=
  machine (p := p) code site i tag src (X86.step lfence)

private theorem sample_steps (code : Code) (site : Asm.Site) (i : CpuId) (tag : Tag)
    (src : Source) (s : World p) (r : Sample) (start : phase s i = .sample)
    (valid : accepts src i code.op (s.cpus i).arch r) :
    let a : State := (s.cpus i).arch
    Steps (run code site i tag src) s (siteTrace site i (event tag i code.op a r))
      (put s i (finish code.op a r) .done) := by
  intro a
  let b := finish code.op a r
  have read : (run code site i tag src).step s (event tag i code.op a r)
      (put s i b (afterRead site)) := by
    simp only [run, machine, start]
    exact ⟨r, valid, rfl, rfl⟩
  unfold siteTrace
  split
  · next mem =>
    simp only [afterRead, mem, ite_true] at read
    refine Steps.step read (Steps.single ?_)
    simp only [run, machine, phase, put, replaceCpu, ite_true]
    refine ⟨by simpa using mem, trivial, ?_⟩
    congr 1
    funext j
    split <;> simp_all [b]
  · next mem =>
    simp only [afterRead, ite_eq_right mem] at read
    exact Steps.single read

def Effect (code : Code) (bytes : List (BitVec 8)) : Prop :=
  code.bytes = bytes ∧
  ∀ {q : Platform} (site : Asm.Site) (i : CpuId) (tag : Tag) (src : Source)
    (s : World q) (r : Sample),
    let a := code.input (s.cpus i).arch
    phase s i = code.start → accepts src i code.op a r →
    ∃ t, Steps (run code site i tag src) s
        ((if code.fenced then [.tau] else []) ++ siteTrace site i (event tag i code.op a r)) t ∧
      Result code.op a (t.cpus i).arch r ∧ phase t i = .done ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb ∧
      t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem effect (code : Code) {bytes} (enc : code.bytes = bytes) : Effect code bytes := by
  refine ⟨enc, ?_⟩
  intro q site i tag src s r a start valid
  let u := if code.fenced then put s i a .sample else s
  have first : Steps (run code site i tag src) s (if code.fenced then [.tau] else []) u := by
    unfold u
    split
    · next f =>
      apply Steps.single
      simp only [Code.start, f, ite_true] at start
      simp only [run, machine, start]
      have live := valid.1
      simp [a, Code.input, f, retire, X86.Cpu.advance] at live
      have he : X86.step lfence ((s.cpus i).arch : State).isa =
          ((s.cpus i).arch : State).isa.advance 3 := (lfence_checked ((s.cpus i).arch : State).isa live).1
      exact ⟨f, live, trivial, by rw [he]; simp [a, Code.input, f]⟩
    · exact Steps.refl _
  have ready : phase u i = .sample ∧ (u.cpus i).arch = a := by
    cases f : code.fenced <;>
      simp [Code.start, u, f, phase, put, replaceCpu, a, Code.input] at start ⊢
    exact start
    rfl
  have path := sample_steps code site i tag src u r ready.1 (by rw [ready.2]; exact valid)
  simp only [ready.2] at path
  refine ⟨_, first.trans path, ?_⟩
  simp only [phase, put, replaceCpu, ite_true]
  refine ⟨finish_result _ _ _, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases f : code.fenced <;> simp [u, f, put, replaceCpu]
  all_goals intro j hj; simp [hj]

/-- Every completed path samples exactly once. There is no earlier
compiler barrier and the sample is taken after any LFENCE retirement. -/
theorem trace_shape (code : Code) (site : Asm.Site) (i : CpuId) (tag : Tag) (src : Source)
    {s t : World p} {tr : Trace} (path : Steps (run code site i tag src) s tr t)
    (start : phase s i = code.start) (done : phase t i = .done) :
    let a := code.input (s.cpus i).arch
    ∃ r, accepts src i code.op a r ∧
      tr = (if code.fenced then [.tau] else []) ++ siteTrace site i (event tag i code.op a r) ∧
      (t.cpus i).arch = finish code.op a r := by
  have last {u : World p} {ls} (h : Steps (run code site i tag src) u ls t)
      (atEnd : phase u i = .done) : ls = [] ∧ t = u := by
    cases h with
    | refl => exact ⟨rfl, rfl⟩
    | step step _ => simp [run, machine, atEnd] at step
  have tailRead {u : World p} {ls} (h : Steps (run code site i tag src) u ls t)
      (after : phase u i = afterRead site) :
      ls = (if site.clobbers.contains "memory" then [marker site i] else []) ∧
      (t.cpus i).arch = (u.cpus i).arch := by
    unfold afterRead at after
    split at after
    · next mem =>
      cases h with
      | refl => simp [done] at after
      | step step tail =>
        simp only [run, machine, after] at step
        obtain ⟨_, rfl, rfl⟩ := step
        obtain ⟨rfl, eq⟩ := last tail (by simp [phase, put, replaceCpu])
        rw [eq]
        rw [ite_eq_left mem]; simp [put, replaceCpu]
    · next mem =>
      obtain ⟨rfl, eq⟩ := last h after
      rw [ite_eq_right mem, eq]; exact ⟨rfl, rfl⟩
  have read {u : World p} {ls} (h : Steps (run code site i tag src) u ls t)
      (atRead : phase u i = .sample) :
      let a : State := (u.cpus i).arch
      ∃ r, accepts src i code.op a r ∧ ls = siteTrace site i (event tag i code.op a r) ∧
        (t.cpus i).arch = finish code.op a r := by
    cases h with
    | refl => simp [done] at atRead
    | step step tail =>
      simp only [run, machine, atRead] at step
      obtain ⟨r, ok, rfl, rfl⟩ := step
      obtain ⟨eq, arch⟩ := tailRead tail (by simp [phase, put, replaceCpu])
      exact ⟨r, ok, by rw [eq]; unfold siteTrace; split <;> rfl,
        by simpa [put, replaceCpu] using arch⟩
  cases f : code.fenced <;> simp [Code.start, Code.input, f] at start ⊢
  · exact read path start
  cases path with
  | refl => simp [done] at start
  | step step tail =>
    simp only [run, machine, start] at step
    obtain ⟨_, live, rfl, rfl⟩ := step
    have he : X86.step lfence ((s.cpus i).arch : State).isa =
        ((s.cpus i).arch : State).isa.advance 3 := (lfence_checked _ live).1
    simpa [put, replaceCpu, he] using read tail (by simp [phase, put, replaceCpu])

end Solver.Isa.Counter
