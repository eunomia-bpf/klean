import Solver.Machine.Arch.X86
import Solver.Machine.Arch.PortIO
import Solver.Machine.Arch.Arm
import Solver.Isa.AsmContract
import Solver.Isa.System

/-! Local instruction refinement. Each transition is one retirement, so
interrupts can interleave even inside a multi-instruction template. The
compiler marker is observable but never a hardware fence. Byte binding,
physical memory coherence and other CPU rules require a separate frame
proof before lifting to a linked program. -/
namespace Solver.Isa
open Solver.Core EnvSpec
open Klean.Isa.IsaDischarge

def marker (site : Asm.Site) (i : CpuId) : Label :=
  if site.clobbers.contains "memory" then .vis (.fence i .compilerBarrier) else .tau

theorem memory_visible (site : Asm.Site) (i : CpuId)
    (h : "memory" ∈ site.clobbers) :
    mapTrace some [marker site i] = [.vis (.fence i .compilerBarrier)] := by
  simp [mapTrace, marker, h]

variable {p : Platform}

/-- Zero instructions: even the STI shadow remains unchanged. -/
def barrier (site : Asm.Site) : CpuRule p :=
  fun i c l d => site.isBarrier = true ∧ l = marker site i ∧ d = c

theorem barrier_step (site : Asm.Site) (i : CpuId) (s : MachineState p)
    (h : site.isBarrier = true) :
    (CpuRule.machine (barrier site)).step s (.vis (.fence i .compilerBarrier)) s := by
  have hm : site.clobbers.contains "memory" = true := by
    simp only [Asm.Site.isBarrier, Bool.and_eq_true] at h
    exact h.1.2
  refine ⟨i, s.cpus i, ⟨h, by simp only [marker, hm, ite_true], rfl⟩, ?_⟩
  exact (replaceCpu_self s i).symm

/-- Operations already carrying a visible hardware event need a separate
compiler marker. This extra step neither retires nor advances the PC. -/
def withClobber (R : CpuRule p) (site : Asm.Site) : CpuRule p :=
  fun i c l d => R i c l d ∨
    ("memory" ∈ site.clobbers ∧ l = .vis (.fence i .compilerBarrier) ∧ d = c)

theorem clobber_steps {R : CpuRule p} (site : Asm.Site) (i : CpuId)
    (memory : "memory" ∈ site.clobbers) {s t : MachineState p} {l : Label}
    (step : (CpuRule.machine R).step s l t) :
    Steps (CpuRule.machine (withClobber R site)) s [l, marker site i] t := by
  refine Steps.step (s₂ := t) ?_ (Steps.single ?_)
  · obtain ⟨j, d, h, eq⟩ := step
    exact ⟨j, d, Or.inl h, eq⟩
  · refine ⟨i, t.cpus i, Or.inr ⟨memory, by simp [marker, memory], rfl⟩, ?_⟩
    exact (replaceCpu_self t i).symm

def x86Rule (site : Asm.Site) (f : X86.Cpu → X86.Cpu) : CpuRule (Machine.Arch.X86.platform p) :=
  fun i c l d =>
    let a : Machine.Arch.X86.State := c.arch
    a.isa.stopped = false ∧ l = marker site i ∧ d = { c with arch := Machine.Arch.X86.retire a (f a.isa) }

theorem x86_effect (site : Asm.Site) {op : X86.Instr} {f : X86.Cpu → X86.Cpu}
    (checked : x86 [op] f) (i : CpuId) (c : CpuState (Machine.Arch.X86.platform p)) (l : Label) (d)
    (h : x86Rule site (X86.step op) i c l d) :
    x86Rule site f i c l d ∧ (d.arch : Machine.Arch.X86.State).isa.stopped = false := by
  obtain ⟨live, rfl, rfl⟩ := h
  obtain ⟨eq, ok⟩ := checked (c.arch : Machine.Arch.X86.State).isa live
  change X86.step op _ = _ at eq
  rw [eq]
  exact ⟨⟨live, rfl, rfl⟩, ok⟩

def x86Sim (p : Platform) (site : Asm.Site) {op : X86.Instr} {f : X86.Cpu → X86.Cpu}
    (checked : x86 [op] f) :
    ForwardSim (CpuRule.machine (x86Rule (p := p) site (X86.step op)))
      (CpuRule.machine (x86Rule (p := p) site f)) some :=
  CpuRule.refine fun i c l d h => (x86_effect site checked i c l d h).1

def armRule (site : Asm.Site) (word : BitVec 32) (f : ArmState → ArmState) :
    CpuRule (Machine.Arch.Arm.platform p) :=
  fun i c l d =>
    let a : Machine.Arch.Arm.State := c.arch
    read_err a.isa = .None ∧ fetch_inst (read_pc a.isa) a.isa = some word ∧
    l = marker site i ∧ d = { c with arch := { a with isa := f a.isa } }

theorem arm_effect (site : Asm.Site) {word : BitVec 32} {f : ArmState → ArmState}
    (checked : arm64 word f) (i : CpuId) (c : CpuState (Machine.Arch.Arm.platform p)) (l : Label) (d)
    (h : armRule site word stepi i c l d) :
    armRule site word f i c l d ∧ read_err (d.arch : Machine.Arch.Arm.State).isa = .None := by
  obtain ⟨live, fetch, rfl, rfl⟩ := h
  obtain ⟨eq, ok⟩ := arm64_step checked (c.arch : Machine.Arch.Arm.State).isa live fetch
  rw [eq]
  exact ⟨⟨live, fetch, rfl, rfl⟩, ok⟩

def armSim (p : Platform) (site : Asm.Site) {word : BitVec 32} {f : ArmState → ArmState}
    (checked : arm64 word f) :
    ForwardSim (CpuRule.machine (armRule (p := p) site word stepi))
      (CpuRule.machine (armRule (p := p) site word f)) some :=
  CpuRule.refine fun i c l d h => (arm_effect site checked i c l d h).1

/-- Link a local instruction invariant to an enclosing implementation.
Interference must stutter on the projection or satisfy the same transfer. -/
theorem instruction_safety (M : MachineSemantics p) (i : CpuId)
    (actual spec : CpuRule p) (init : MachineState p) (inv : CpuState p → Prop)
    (residual : List Assumption)
    (frame : AllAssumptionsHold residual → ∀ s l t, M.step s l t →
      t.cpus i = s.cpus i ∨ actual i (s.cpus i) l (t.cpus i))
    (effect : ∀ c l d, actual i c l d → spec i c l d)
    (start : inv (init.cpus i))
    (preserve : ∀ c l d, inv c → spec i c l d → inv d)
    (hold : AllAssumptionsHold residual) :
    ∀ s, Reachable M init s → inv (s.cpus i) :=
  View.frameLift_sound (fun s => s.cpus i) (actual i) (frame hold) start
    (fun c l d hc h => preserve c l d hc (effect c l d h))

section
open Machine.Arch.X86

/-- Concrete CLI/STI subrelation. No software control predicate occurs in
its guard. Other instructions require their own retirement evidence. -/
def maskRule (cfg : Config) : CpuRule (platform p) :=
  rule cfg (fun _ _ op => op = .cli ∨ op = .sti)

def irqProjection (i : CpuId) (s : MachineState (platform p)) : Bool × Bool :=
  let a : State := (s.cpus i).arch
  (irqEnabled a, a.shadow)

/-- Close the interrupt-frame premise of the existing certificate for this
subrelation by exhibiting the corresponding system-interface retirement. -/
theorem mask_frame (cfg : Config) (i : CpuId) :
    (Klean.Isa.System.interruptFrame (CpuRule.machine (maskRule (p := p) cfg))
      (irqProjection i)).proposition := by
  rintro s l _ ⟨j, d, ⟨op, hop, _, eq⟩, rfl⟩
  by_cases h : i = j
  · subst j
    let a : State := (s.cpus i).arch
    let b : Klean.Isa.System.State := ⟨a.isa, irqEnabled a, a.shadow⟩
    let sys : Klean.Isa.System.Platform := ⟨fun _ => none, fun _ _ => false⟩
    right
    rcases hop with rfl | rfl
    · refine ⟨sys, .cli, 1, b, ⟨a.isa.advance 1, false, false⟩, rfl, ?_, rfl⟩
      have hd := congrArg Prod.snd eq
      change _ = d at hd
      rw [← hd]
      simp [irqProjection, replaceCpu, execute, cli, irqEnabled]
    · refine ⟨sys, .sti, 1, b, ⟨a.isa.advance 1, true, !irqEnabled a⟩, rfl, ?_, rfl⟩
      have hd := congrArg Prod.snd eq
      change _ = d at hd
      rw [← hd]
      simp [irqProjection, replaceCpu, execute, sti, irqEnabled, a]
  · left
    simp [irqProjection, replaceCpu, h]

/-- A successful two-instruction path. Interrupts can still interleave at
the intermediate state. This path assumes no intervening stack writes. -/
theorem saveFlags_steps (cfg : Config) (site : Asm.Site) (i : CpuId)
    (s : MachineState (platform p)) (dst : X86.GPR) (len : Nat)
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (ne : dst ≠ .rsp) :
    let op : X86.Instr := ⟨.pop .q (.reg dst), len⟩
    let push : CpuRule (platform p) := rule cfg (fun j _ o => j = i ∧ o = .pushfq)
    let pop := x86Rule (p := p) site (X86.step op)
    let M := CpuRule.machine (P := platform p) (fun j c l d => push j c l d ∨ pop j c l d)
    ∃ t, Steps M s [.tau, marker site i] t ∧
      ((t.cpus i).arch : State).isa.regs.get dst = savedFlags (s.cpus i).arch ∧
      ((t.cpus i).arch : State).isa.regs.get .rsp = ((s.cpus i).arch : State).isa.regs.get .rsp := by
  intro op push pop M
  let a : State := (s.cpus i).arch
  let b := pushfq a
  let mid := replaceCpu s i { s.cpus i with arch := b }
  let last := retire b (X86.step op b.isa)
  let t := replaceCpu mid i { mid.cpus i with arch := last }
  have hm : (mid.cpus i).arch = b := by simp [mid, replaceCpu]; rfl
  have ht : (t.cpus i).arch = last := by simp [t, replaceCpu]; rfl
  refine ⟨t, Steps.step (s₂ := mid) ?_ (Steps.single ?_), ?_⟩
  · exact ⟨i, _, Or.inl ⟨.pushfq, ⟨rfl, rfl⟩, trivial, rfl⟩, rfl⟩
  · refine ⟨i, _, Or.inr ?_, rfl⟩
    unfold pop x86Rule
    rw [hm]
    exact ⟨live, rfl, rfl⟩
  · rw [ht]
    have h := saveFlags a dst len live ne
    exact ⟨h.1, h.2.1⟩

/-- Invalidation is local to the issuing CPU, including for cached aliases
that the configured page equivalence identifies. -/
theorem invalidate_step (cfg : Config) (i : CpuId) (s : MachineState (platform p))
    (va : VirtAddr) (len : Nat) (kernel : ((s.cpus i).arch : State).mode = .kernel) :
    let R : CpuRule (platform p) := rule cfg (fun j _ o => j = i ∧ o = .invlpg va len)
    ∃ t, (CpuRule.machine R).step s (.vis (.tlbInvalidate i (some va))) t ∧
      (t.cpus i).tlb va = none ∧ ∀ j, j ≠ i → (t.cpus j).tlb = (s.cpus j).tlb := by
  intro R
  let c := (execute cfg i (s.cpus i) (.invlpg va len)).2
  refine ⟨replaceCpu s i c, ⟨i, c, ⟨.invlpg va len, ⟨rfl, rfl⟩, kernel, rfl⟩, rfl⟩, ?_, ?_⟩
  · simp [replaceCpu, c, execute, invlpg]
  · intro j hj
    simp [replaceCpu, hj]

end

/-- Extend an eventful machine with the compiler-only step. A completed
site includes exactly the marker requested by its clobbers. -/
def marked (M : MachineSemantics p) (site : Asm.Site) (i : CpuId) : MachineSemantics p where
  step s l t := M.step s l t ∨
    ("memory" ∈ site.clobbers ∧ l = .vis (.fence i .compilerBarrier) ∧ t = s)

def siteTrace (site : Asm.Site) (i : CpuId) (l : Label) : Trace :=
  if site.clobbers.contains "memory" then [l, marker site i] else [l]

theorem marked_steps {M : MachineSemantics p} {s t : MachineState p} {l : Label}
    (site : Asm.Site) (i : CpuId) (step : M.step s l t) :
    Steps (marked M site i) s (siteTrace site i l) t := by
  unfold siteTrace
  split
  · next h =>
      exact Steps.step (Or.inl step) (Steps.single (Or.inr
        ⟨by simpa using h, by simp only [marker, h, ite_true], rfl⟩))
  · exact Steps.single (Or.inl step)

/-- Shared compiler markers survive simulation without hiding hardware events. -/
def markedSim {M N : MachineSemantics p} (S : ForwardSim M N some)
    (site : Asm.Site) (i : CpuId) : ForwardSim (marked M site i) (marked N site i) some where
  rel := S.rel
  sim := by
    rintro s l t u related (step | ⟨mem, rfl, rfl⟩)
    · obtain ⟨v, path, hv⟩ := S.sim s l t u related step
      cases path with
      | step edge tail =>
        cases tail
        exact ⟨_, Steps.single (M := marked N site i) (Or.inl edge), hv⟩
    · exact ⟨u, Steps.single (M := marked N site i) (Or.inr ⟨mem, rfl, rfl⟩), related⟩

section
open Machine.Arch.X86

/-- Bind an exact canonical encoding to a successful device exchange and
the complete register effect. The caller must supply a matching bus step. -/
def PortEffect (op : PortIO.Instruction) (bytes : List (BitVec 8)) : Prop :=
  op.bytes = bytes ∧ ∀ {base : Platform} (bus : MachineSemantics (platform base))
    (site : Asm.Site) (i : CpuId) (s u : MachineState (platform base)) (reply : X86.Val),
    let a : State := (s.cpus i).arch
    let l := Label.vis (op.event i a reply)
    a.mode = .kernel → a.isa.stopped = false → bus.step s l u → u.cpus = s.cpus →
    ∃ t, Steps (marked (PortIO.machine bus op) site i) s (siteTrace site i l) t ∧
      t.devices = u.devices ∧ t.bus = u.bus ∧
      (t.cpus i).control = (s.cpus i).control ∧
      PortIO.Result op a (t.cpus i).arch reply

theorem port_effect (op : PortIO.Instruction) {bytes : List (BitVec 8)}
    (enc : op.bytes = bytes) : PortEffect op bytes := by
  subst bytes
  refine ⟨rfl, ?_⟩
  intro base bus site i s u v a l k live response frame
  let c : CpuState (platform base) := { s.cpus i with arch := op.finish a v }
  refine ⟨replaceCpu u i c, marked_steps site i ?_, rfl, rfl, ?_⟩
  · exact ⟨i, v, u, k, live, rfl, response, frame, rfl⟩
  · simp only [replaceCpu, ite_true]
    exact ⟨rfl, PortIO.finish_effect op a v⟩

theorem swapgs_steps (cfg : Config) (site : Asm.Site) (i : CpuId) (s : MachineState (platform p))
    (kernel : ((s.cpus i).arch : State).mode = .kernel)
    (live : ((s.cpus i).arch : State).isa.stopped = false) :
    let R : CpuRule (platform p) := rule cfg (fun j c o =>
      j = i ∧ (c.arch : State).isa.stopped = false ∧ o = .swapgs)
    ∃ t, Steps (marked (CpuRule.machine R) site i) s (siteTrace site i .tau) t ∧
      let a : State := (s.cpus i).arch
      let b : State := (t.cpus i).arch
      b.read .gsBase = a.read .kernelGsBase ∧ b.read .kernelGsBase = a.read .gsBase ∧
      b.isa.rip = a.isa.rip + 3 ∧ b.shadow = false ∧ flags b = flags a ∧
      (t.cpus i).control = (s.cpus i).control := by
  intro R
  let c := (execute cfg i (s.cpus i) .swapgs).2
  refine ⟨replaceCpu s i c, marked_steps site i ?_, ?_⟩
  · exact ⟨i, c, ⟨.swapgs, ⟨rfl, live, rfl⟩, kernel, rfl⟩, rfl⟩
  · simp only [replaceCpu, ite_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end Solver.Isa
