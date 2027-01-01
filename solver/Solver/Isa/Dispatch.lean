import Solver.Isa.Refinement

/-! Instruction selection for multi-instruction sites. The same lookup
governs execution and specification. For x86, correspondence between this
lookup and linked code is a separate obligation. AArch64 also checks fetch.
Only the last instruction carries the site's compiler marker. -/
namespace Solver.Isa.Dispatch
open Solver.Core EnvSpec Klean.Isa.IsaDischarge

variable {p : Platform}

structure Entry (p : Platform) where
  actual : CpuRule p
  effect : CpuRule p
  sound : ∀ i c l d, actual i c l d → effect i c l d

abbrev Lookup (p : Platform) := CpuId → CpuState p → Option (Entry p)

def issue (lookup : Lookup p) (selectRule : Entry p → CpuRule p) : CpuRule p :=
  fun i c l d => ∃ e, lookup i c = some e ∧ selectRule e i c l d

theorem refine (lookup : Lookup p) (i : CpuId) (c : CpuState p) (l : Label) (d : CpuState p)
    (h : issue lookup Entry.actual i c l d) : issue lookup Entry.effect i c l d := by
  obtain ⟨e, found, step⟩ := h
  exact ⟨e, found, e.sound i c l d step⟩

def simulation (lookup : Lookup p) :
    ForwardSim (CpuRule.machine (issue lookup Entry.actual))
      (CpuRule.machine (issue lookup Entry.effect)) some :=
  CpuRule.refine (refine lookup)

def interior (site : Asm.Site) : Asm.Site := { site with clobbers := [] }

def x86Entry (site : Asm.Site) {op : X86.Instr} {f : X86.Cpu → X86.Cpu}
    (checked : x86 [op] f) : Entry (Machine.Arch.X86.platform p) where
  actual := x86Rule site (X86.step op)
  effect := x86Rule site f
  sound i c l d h := (x86_effect site checked i c l d h).1

def armEntry (site : Asm.Site) {word : BitVec 32} {f : ArmState → ArmState}
    (checked : arm64 word f) : Entry (Machine.Arch.Arm.platform p) where
  actual := armRule site word stepi
  effect := armRule site word f
  sound i c l d h := (arm_effect site checked i c l d h).1

/-- The selector is undefined outside the two PCs and on other CPUs. -/
def pair (pc : CpuState p → BitVec 64) (i : CpuId) (start next : BitVec 64)
    (first last : Entry p) : Lookup p :=
  fun j c => if j ≠ i then none else if pc c = start then some first
    else if pc c = next then some last else none

/-! A dispatcher selects a complete site key and issuing CPU. Steps outside
the selected family can change any part of the machine. -/
namespace Occurrence

abbrev Select (p : Platform) :=
  MachineState p → Label → MachineState p → Option (CpuId × Asm.Key)

abbrev Rule (p : Platform) :=
  Asm.Key → CpuId → MachineState p → Label → MachineState p → Prop

def selected (dispatch : Select p) (accept : Asm.Key → Bool) (rule : Rule p) :
    MachineSemantics p where
  step s l t := ∀ i k, dispatch s l t = some (i, k) → accept k = true → rule k i s l t

def residual (M : MachineSemantics p) (dispatch : Select p) (accept : Asm.Key → Bool)
    (actual : Rule p) : List Assumption :=
  [⟨"site dispatch and instruction binding", .binaryBinding,
    ∀ s l t, M.step s l t → (selected dispatch accept actual).step s l t⟩]

def Verified (accept : Asm.Key → Bool) (actual effect : Rule p) : Prop :=
  ∀ (M : MachineSemantics p) (dispatch : Select p),
    AllAssumptionsHold (residual M dispatch accept actual) →
    ∀ {s tr t}, Steps M s tr t → Steps (selected dispatch accept effect) s tr t

theorem replay {accept : Asm.Key → Bool} {actual effect : Rule p}
    (checked : ∀ k, accept k = true → ∀ i s l t, actual k i s l t → effect k i s l t) :
    Verified accept actual effect := by
  intro M dispatch ledger s tr t path
  let sim : ForwardSim M (selected dispatch accept effect) some :=
    { rel := Eq
      sim := by
        rintro a l b _ rfl step
        refine ⟨b, Steps.single (l := l) ?_, rfl⟩
        intro i k found ok
        exact checked k ok i a l b (ledger.1 a l b step i k found ok) }
  obtain ⟨_, run, rfl⟩ := sim.sound_steps path (s₂ := s) rfl
  have eq : mapTrace some tr = tr := by
    clear run path
    induction tr <;> simp_all [mapTrace]
  exact eq ▸ run

/-- The binding supplies a zero-instruction interval and the compiler's
marker. The interrupt shadow, software control and memory are unchanged. -/
def empty (hardware : MachineSemantics p) : Rule p :=
  fun k i s l t => Steps hardware s [] t ∧ l = marker k.site i

def compilerOnly : Rule p :=
  fun k i s l t => (CpuRule.machine (barrier k.site)).step s l t ∧
    l = .vis (.fence i .compilerBarrier) ∧ t = s

/-- Check both local interpreters and the exact occurrence on the
instrumented machine. This does not assert any ordering of device writes. -/
def BarrierCertificate (key : Asm.Key) (hardware : MachineSemantics p) : Prop :=
  ∀ E : AsmEnv, E.classify key .sequential = .CompilerBarrier ∧
  x86 [] id ∧ (∀ a : ArmState, run 0 a = a) ∧
  Verified (fun k => decide (k = key)) (empty hardware) compilerOnly

theorem barrierReplay (key : Asm.Key) (hk : key.site.isBarrier = true)
    (hardware : MachineSemantics p) : BarrierCertificate key hardware := by
  have boundary : key.site.boundary = .barrier := by
    have shape := hk
    simp only [Asm.Site.isBarrier, Bool.and_eq_true, Bool.not_eq_true'] at shape
    unfold Asm.Site.boundary
    grind
  intro E
  obtain ⟨classified, hx, ha⟩ := AsmEnv.compiler_barrier boundary E
  refine ⟨classified, hx, ha, replay ?_⟩
  rintro k found i s l t ⟨path, rfl⟩
  obtain rfl := of_decide_eq_true found
  cases path
  have hm : k.site.clobbers.contains "memory" = true := by
    simp only [Asm.Site.isBarrier, Bool.and_eq_true] at hk
    exact hk.1.2
  rw [show marker k.site i = .vis (.fence i .compilerBarrier) by simp only [marker, hm, ite_true]]
  exact ⟨barrier_step _ _ _ hk, rfl, rfl⟩

open Machine.Arch.Arm

/-- The ISA contract for `n` one-byte padding `nop`s, for any bound `n`
(the directive's `2^N - 1` limit is supplied by the caller, never baked
in). Zero padding is the empty contract. -/
def p2alignContract : Nat → AsmContract
  | 0 => AsmContract.x86 ⟨.nop none, 1⟩ [] (fun u => u.setRip (u.rip + 1))
      (by intro s hs; exact ⟨by simp [_root_.X86.step, hs], hs⟩)
  | m + 1 => AsmContract.x86 ⟨.nop none, 1⟩ (List.replicate m ⟨.nop none, 1⟩)
      (fun u => u.setRip (u.rip + BitVec.ofNat 64 (m + 1)))
      (by exact nopRun (m + 1))

/-- Padding execution: one retirement of the `n`-`nop` run. Memory and
data registers are unchanged by the run itself; the first retirement
clears the interrupt shadow. -/
def padding (p : Platform) (site : Asm.Site) (n : Nat) : Rule (Machine.Arch.X86.platform p) :=
  fun _k i s l t =>
    l = marker site i ∧ (s.cpus i).arch.isa.stopped = false ∧
    (t.cpus i).arch = Machine.Arch.X86.retire (s.cpus i).arch
      ((fun u => u.setRip (u.rip + BitVec.ofNat 64 n)) (s.cpus i).arch.isa)

/-- The padding effect: the same run with the shadow explicitly cleared,
as after any retirement. -/
def paddingEffect (p : Platform) (site : Asm.Site) (n : Nat) : Rule (Machine.Arch.X86.platform p) :=
  fun _k i s l t =>
    l = marker site i ∧ (s.cpus i).arch.isa.stopped = false ∧
    (t.cpus i).arch.shadow = false ∧
    (t.cpus i).arch.isa =
      ((fun u => u.setRip (u.rip + BitVec.ofNat 64 n)) (s.cpus i).arch.isa)

/-- A `.p2align`-only site (bound `n` on the padding length) is discharged
by the generic `nop` run: the contract holds for every `n`, and padding
execution refines to the shadow-cleared effect. Byte binding of the
padding stays a premise, as in `residual`. -/
theorem p2alignReplay (key : Asm.Key) (n : Nat) :
    (p2alignContract n).target = .x86 ∧
    Verified (fun k => decide (k = key)) (padding p key.site n)
      (paddingEffect p key.site n) := by
  refine ⟨by cases n <;> rfl, replay ?_⟩
  rintro k found i s l t ⟨hl, live, eq⟩
  obtain rfl := of_decide_eq_true found
  unfold paddingEffect
  rw [eq]
  exact ⟨hl, live, rfl, rfl⟩

def fetched (word : BitVec 32) : Rule (platform p) :=
  fun k i s l t => armRule (p := p) k.site word stepi i (s.cpus i) l (t.cpus i)

def progress : Rule (platform p) :=
  fun k i s l t =>
    let a : State := (s.cpus i).arch
    let b : State := (t.cpus i).arch
    l = marker k.site i ∧ read_pc b.isa = read_pc a.isa + 4 ∧ read_err b.isa = .None

/-- The fetched word proves progress and preserves the site marker.
Register values on arbitrary inputs require a separate data contract. -/
theorem armReplay (word : BitVec 32)
    (checked : ∀ a : ArmState, read_err a = .None →
      fetch_inst (read_pc a) a = some word →
      read_pc (stepi a) = read_pc a + 4 ∧ read_err (stepi a) = .None)
    (accept : Asm.Key → Bool) :
    Verified accept (fetched (p := p) word) progress := by
  apply replay
  rintro k _ i s l t ⟨live, fetch, label, cpu⟩
  unfold progress
  rw [cpu]
  exact ⟨label, checked _ live fetch⟩

end Occurrence

end Solver.Isa.Dispatch
