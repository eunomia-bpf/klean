import Solver.Isa.Refinement
import Solver.Machine.Arch.RepeatStore

/-! One x86lean step performs one store or the final zero-count test.
Only the latter retires the instruction and emits the site marker. -/
namespace Solver.Isa.RepeatStore
open Solver.Core Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.RepeatStore
open EnvSpec Klean.Isa.IsaDischarge X86

def instr (sz : Size) : Instr := ⟨.repstrop .rep .stos sz, (bytes sz).length⟩

def update (sz : Size) (c : Cpu) : Cpu :=
  if c.regs.get .rcx = 0 then c.advance (bytes sz).length else store sz c

theorem checked (sz : Size) : x86 [instr sz] (update sz) := by
  apply x86_one
  intro c live
  have applies : repApplies .rep .stos = true := rfl
  by_cases h : c.regs.get .rcx = 0
  · exact ⟨by simp [instr, step, live, applies, h, update, Cpu.advance, Cpu.setRip],
      by rw [update, ite_eq_left h]; exact live⟩
  · refine ⟨?_, by rw [update, ite_eq_right h]; exact live⟩
    simp [instr, step, live, applies, update, RepPrefix.terminates, stringIter, store]
    rfl

variable {p : Platform}

/-- The enclosing program supplies instruction selection. Fault and
fallthrough leave the site. The silent loop retains the restart PC. -/
def rule (site : Asm.Site) (pol : Policy) (sz : Size) (f : Cpu → Cpu) :
    CpuRule (platform p) :=
  fun i c l d =>
    let a : State := c.arch
    a.isa.stopped = false ∧
    if count a = 0 then
      l = marker site i ∧ d = { c with arch := retire a (f a.isa) }
    else
      match denied pol sz a c.tlb with
      | none => l = .tau ∧ d = { c with arch := { a with isa := f a.isa } }
      | some (va, code) =>
        l = .vis (.exceptionEnter i 14 code.toNat.toUInt64) ∧
        d = { c with arch := pageFault a (pol.gate a) va code }

abbrev machine (p : Platform) (site : Asm.Site) (pol : Policy) (sz : Size) :=
  CpuRule.machine (rule (p := p) site pol sz (step (instr sz)))

def simulation (p : Platform) (site : Asm.Site) (pol : Policy) (sz : Size) :
    ForwardSim (machine p site pol sz)
      (CpuRule.machine (rule (p := p) site pol sz (update sz))) some :=
  CpuRule.refine (by
    intro i c l d h
    have eq : step (instr sz) (c.arch : State).isa = update sz (c.arch : State).isa :=
      (checked sz _ h.1).1
    simp only [rule, eq] at h ⊢
    exact h)

/-- Neither a fault nor a successful store can serve as the compiler
boundary. This holds for every observed fence, including on other CPUs. -/
theorem fence_requires_empty (site : Asm.Site) (pol : Policy) (sz : Size) (i : CpuId)
    {s t : MachineState (platform p)}
    (h : (machine p site pol sz).step s (.vis (.fence i .compilerBarrier)) t) :
    "memory" ∈ site.clobbers ∧ count (s.cpus i).arch = 0 ∧
      ((t.cpus i).arch : State).shadow = false ∧ (t.cpus i).control = (s.cpus i).control := by
  obtain ⟨j, c, ⟨_, step⟩, rfl⟩ := h
  split at step
  · next empty =>
    obtain ⟨label, rfl⟩ := step
    unfold marker at label
    split at label
    · next mem =>
      cases label
      exact ⟨by simpa using mem, empty, by simp [replaceCpu, retire], by simp [replaceCpu]⟩
    · contradiction
  · split at step <;> simp at step

theorem stores (site : Asm.Site) (pol : Policy) (sz : Size) (i : CpuId)
    (s : MachineState (platform p)) (n : Nat)
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (bound : n ≤ count (s.cpus i).arch)
    (ok : permitted pol sz (s.cpus i).tlb n (s.cpus i).arch) :
    ∃ t, Steps (machine p site pol sz) s (List.replicate n .tau) t ∧
      (t.cpus i).arch = prefixState sz n (s.cpus i).arch ∧
      (t.cpus i).tlb = (s.cpus i).tlb ∧ (t.cpus i).control = (s.cpus i).control ∧
      ∀ j, j ≠ i → t.cpus j = s.cpus j := by
  induction n generalizing s with
  | zero => exact ⟨s, .refl _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let a : State := (s.cpus i).arch
    let c : CpuState (platform p) := { s.cpus i with arch := iteration sz a }
    let u := replaceCpu s i c
    have self : u.cpus i = c := by simp [u, replaceCpu]
    have pos : 0 < count a := Nat.lt_of_lt_of_le (Nat.succ_pos n) bound
    have nz : a.isa.regs.get .rcx ≠ 0 := by
      intro eq
      simp [count, eq] at pos
    have eq : step (instr sz) a.isa = store sz a.isa :=
      (show step (instr sz) a.isa = update sz a.isa from (checked sz a.isa live).1).trans
        (ite_eq_right nz)
    have allow : denied pol sz a (s.cpus i).tlb = none := ok.1
    have one : (machine p site pol sz).step s .tau u := by
      refine ⟨i, c, ⟨live, ?_⟩, rfl⟩
      simp only [show (s.cpus i).arch = a from rfl, ite_eq_right (Nat.ne_of_gt pos), allow, eq]
      exact ⟨trivial, rfl⟩
    have less : n ≤ count (iteration sz a) := by
      rw [(progress sz a pos).1]
      change n + 1 ≤ count a at bound
      omega
    obtain ⟨t, path, out, tlb, ctrl, other⟩ := ih u (by rw [self]; exact live)
      (by rw [self]; exact less) (by rw [self]; exact ok.2)
    rw [self] at out tlb ctrl
    rw [List.replicate_succ]
    refine ⟨t, .step one path, out, tlb, ctrl, ?_⟩
    intro j hj
    rw [other j hj]
    simp [u, replaceCpu, hj]

/-- The zero-count test never consults memory, even for an initially empty
range. A completed clobbering site emits exactly one compiler fence. -/
def Effect (sz : Size) (encoding : List (BitVec 8)) : Prop :=
  bytes sz = encoding ∧ x86 [instr sz] (update sz) ∧
  ∀ {base : Platform} (site : Asm.Site) (pol : Policy) (i : CpuId)
    (s : MachineState (platform base)),
    let a : State := (s.cpus i).arch
    let n := count a
    a.isa.stopped = false → permitted pol sz (s.cpus i).tlb n a →
    ∃ t, Steps (machine base site pol sz) s (List.replicate n .tau ++ [marker site i]) t ∧
      let b : State := (t.cpus i).arch
      b.isa = (prefixState sz n a).isa.advance encoding.length ∧ count b = 0 ∧
      irqEnabled b = irqEnabled a ∧ b.shadow = false ∧
      (t.cpus i).control = (s.cpus i).control ∧ ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem effect (sz : Size) {encoding : List (BitVec 8)} (enc : bytes sz = encoding) :
    Effect sz encoding := by
  subst encoding
  refine ⟨rfl, checked sz, ?_⟩
  intro base site pol i s a n live ok
  obtain ⟨u, path, arch, _, ctrl, other⟩ := stores site pol sz i s n live (Nat.le_refl _) ok
  let b := prefixState sz n a
  obtain ⟨left, _, running, irq, _⟩ := remaining sz n a (Nat.le_refl _)
  have zero : count b = 0 := left.trans (Nat.sub_self _)
  have empty : b.isa.regs.get .rcx = 0 := BitVec.toNat_eq.mpr zero
  have live' : b.isa.stopped = false := running.trans live
  have eq : step (instr sz) b.isa = b.isa.advance (bytes sz).length :=
    (show step (instr sz) b.isa = update sz b.isa from (checked sz b.isa live').1).trans
      (ite_eq_left empty)
  let c : CpuState (platform base) := { u.cpus i with arch := retire b (b.isa.advance (bytes sz).length) }
  have last : (machine base site pol sz).step u (marker site i) (replaceCpu u i c) := by
    refine ⟨i, c, ?_, rfl⟩
    change (u.cpus i).arch = b at arch
    simp only [rule, arch, live', zero, ite_true, eq]
    exact ⟨trivial, trivial, rfl⟩
  refine ⟨_, path.trans (.single last), ?_⟩
  simp only [replaceCpu, ite_true]
  exact ⟨rfl, zero, irq, rfl, ctrl, fun j hj => by simp [hj, other j hj]⟩

/-- A denied element leaves the completed prefix intact. The frame points
at the original REP, with RCX and RDI ready for retry after fault handling. -/
theorem fault (site : Asm.Site) (pol : Policy) (sz : Size) (i : CpuId)
    (s : MachineState (platform p)) (n : Nat) (va : VirtAddr) (code : Val)
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (bound : n < count (s.cpus i).arch)
    (ok : permitted pol sz (s.cpus i).tlb n (s.cpus i).arch)
    (bad : denied pol sz (prefixState sz n (s.cpus i).arch) (s.cpus i).tlb = some (va, code)) :
    let a : State := (s.cpus i).arch
    let b := prefixState sz n a
    ∃ t, Steps (machine p site pol sz) s
        (List.replicate n .tau ++ [.vis (.exceptionEnter i 14 code.toNat.toUInt64)]) t ∧
      let f : State := (t.cpus i).arch
      f.cr .cr2 = va.toBitVec ∧ f.isa.mem = b.isa.mem ∧ count f = count a - n ∧
      f.isa.regs.get .rdi = b.isa.regs.get .rdi ∧
      f.frames.head? = some ⟨a.mode, a.isa.rip, b.isa.regs.get .rsp, flags b, 14, some code⟩ ∧
      (t.cpus i).control = (s.cpus i).control := by
  intro a b
  obtain ⟨u, path, arch, tlb, ctrl, _⟩ := stores site pol sz i s n live (Nat.le_of_lt bound) ok
  obtain ⟨left, pc, running, _, _, mode⟩ := remaining sz n a (Nat.le_of_lt bound)
  have nz : count b ≠ 0 := by rw [show count b = count a - n from left]; exact Nat.sub_ne_zero_of_lt bound
  let g := pol.gate b
  let c : CpuState (platform p) := { u.cpus i with arch := pageFault b g va code }
  have last : (machine p site pol sz).step u (.vis (.exceptionEnter i 14 code.toNat.toUInt64))
      (replaceCpu u i c) := by
    refine ⟨i, c, ?_, rfl⟩
    change (u.cpus i).arch = b at arch
    change denied pol sz b (s.cpus i).tlb = _ at bad
    have run : b.isa.stopped = false := running.trans live
    rw [← tlb] at bad
    simp only [rule, arch, run, ite_eq_right nz, bad]
    exact ⟨trivial, trivial, rfl⟩
  refine ⟨_, path.trans (.single last), ?_⟩
  simp only [replaceCpu, ite_true, c]
  change b.mode = a.mode at mode
  change b.isa.rip = a.isa.rip at pc
  rw [← pc, ← mode]
  unfold pageFault enter
  cases g.mask <;> exact ⟨rfl, rfl, left, rfl, rfl, ctrl⟩

end Solver.Isa.RepeatStore
