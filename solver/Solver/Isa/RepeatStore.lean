import Solver.Isa.JitRefinement
import Solver.Machine.Arch.RepeatStore

/-! One x86lean step performs one store or the final zero-count test.
Only the latter retires the instruction and emits the site marker. -/
namespace Solver.Isa.Repeat
open Solver.Core Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.Repeat
open EnvSpec Klean.Isa.IsaDischarge X86

def operation (k : Code) : StringOp :=
  match k.src with | .memory => .movs | .accumulator => .stos

def instr (k : Code) : Instr := ⟨.repstrop .rep (operation k) k.size, (bytes k).length⟩

def update (k : Code) (c : Cpu) : Cpu :=
  if c.regs.get .rcx = 0 then c.advance (bytes k).length else store k c

theorem checked (k : Code) : x86 [instr k] (update k) := by
  apply x86_one
  intro c live
  have applies : repApplies .rep (operation k) = true := by
    unfold operation
    split <;> rfl
  by_cases h : c.regs.get .rcx = 0
  · exact ⟨by simp [instr, step, live, applies, h, update, Cpu.advance, Cpu.setRip],
      by rw [update, ite_eq_left h]; exact live⟩
  · refine ⟨?_, ?_⟩
    · simp [instr, step, live, applies, update, RepPrefix.terminates]
      obtain ⟨src, sz⟩ := k
      cases src <;> rfl
    · rw [update, ite_eq_right h]
      obtain ⟨src, sz⟩ := k
      cases src <;> exact live

variable {p : Platform}

/-- The enclosing program supplies instruction selection. Fault and
fallthrough leave the site. The silent loop retains the restart PC. -/
def rule (site : Asm.Site) (pol : Policy) (k : Code) (f : Cpu → Cpu) :
    CpuRule (platform p) :=
  fun i c l d =>
    let a : State := c.arch
    a.isa.stopped = false ∧
    if count a = 0 then
      l = marker site i ∧ d = { c with arch := retire a (f a.isa) }
    else
      match denied pol k a c.tlb with
      | none => l = .tau ∧ d = { c with arch := { a with isa := f a.isa } }
      | some (va, code) =>
        l = .vis (.exceptionEnter i 14 code.toNat.toUInt64) ∧
        d = { c with arch := pageFault a (pol.gate a) va code }

abbrev machine (p : Platform) (site : Asm.Site) (pol : Policy) (k : Code) :=
  CpuRule.machine (rule (p := p) site pol k (step (instr k)))

def simulation (p : Platform) (site : Asm.Site) (pol : Policy) (k : Code) :
    ForwardSim (machine p site pol k)
      (CpuRule.machine (rule (p := p) site pol k (update k))) some :=
  CpuRule.refine (by
    intro i c l d h
    have eq : step (instr k) (c.arch : State).isa = update k (c.arch : State).isa :=
      (checked k _ h.1).1
    simp only [rule, eq] at h ⊢
    exact h)

/-- Neither a fault nor a successful store can serve as the compiler
boundary. This holds for every observed fence, including on other CPUs. -/
theorem fence_requires_empty (site : Asm.Site) (pol : Policy) (k : Code) (i : CpuId)
    {s t : MachineState (platform p)}
    (h : (machine p site pol k).step s (.vis (.fence i .compilerBarrier)) t) :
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

theorem stores (site : Asm.Site) (pol : Policy) (k : Code) (i : CpuId)
    (s : MachineState (platform p)) (n : Nat)
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (bound : n ≤ count (s.cpus i).arch)
    (ok : permitted pol k (s.cpus i).tlb n (s.cpus i).arch) :
    ∃ t, Steps (machine p site pol k) s (List.replicate n .tau) t ∧
      (t.cpus i).arch = prefixState k n (s.cpus i).arch ∧
      (t.cpus i).tlb = (s.cpus i).tlb ∧ (t.cpus i).control = (s.cpus i).control ∧
      ∀ j, j ≠ i → t.cpus j = s.cpus j := by
  induction n generalizing s with
  | zero => exact ⟨s, .refl _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let a : State := (s.cpus i).arch
    let c : CpuState (platform p) := { s.cpus i with arch := iteration k a }
    let u := replaceCpu s i c
    have self : u.cpus i = c := by simp [u, replaceCpu]
    have pos : 0 < count a := Nat.lt_of_lt_of_le (Nat.succ_pos n) bound
    have nz : a.isa.regs.get .rcx ≠ 0 := by
      intro eq
      simp [count, eq] at pos
    have eq : step (instr k) a.isa = store k a.isa :=
      (show step (instr k) a.isa = update k a.isa from (checked k a.isa live).1).trans
        (ite_eq_right nz)
    have allow : denied pol k a (s.cpus i).tlb = none := ok.1
    have one : (machine p site pol k).step s .tau u := by
      refine ⟨i, c, ⟨live, ?_⟩, rfl⟩
      simp only [show (s.cpus i).arch = a from rfl, ite_eq_right (Nat.ne_of_gt pos), allow, eq]
      exact ⟨trivial, rfl⟩
    have less : n ≤ count (iteration k a) := by
      rw [(progress k a pos).1]
      change n + 1 ≤ count a at bound
      omega
    obtain ⟨t, path, out, tlb, ctrl, other⟩ := ih u
      (by rw [self]; cases k with | mk src size => cases src <;> exact live)
      (by rw [self]; exact less) (by rw [self]; exact ok.2)
    rw [self] at out tlb ctrl
    rw [List.replicate_succ]
    refine ⟨t, .step one path, out, tlb, ctrl, ?_⟩
    intro j hj
    rw [other j hj]
    simp [u, replaceCpu, hj]

/-- The zero-count test never consults memory, even for an initially empty
range. A completed clobbering site emits exactly one compiler fence. -/
def Effect (k : Code) (encoding : List (BitVec 8)) : Prop :=
  bytes k = encoding ∧ x86 [instr k] (update k) ∧
  ∀ {base : Platform} (site : Asm.Site) (pol : Policy) (i : CpuId)
    (s : MachineState (platform base)),
    let a : State := (s.cpus i).arch
    let n := count a
    a.isa.stopped = false → permitted pol k (s.cpus i).tlb n a →
    ∃ t, Steps (machine base site pol k) s (List.replicate n .tau ++ [marker site i]) t ∧
      let b : State := (t.cpus i).arch
      b.isa = (prefixState k n a).isa.advance encoding.length ∧ count b = 0 ∧
      irqEnabled b = irqEnabled a ∧ b.shadow = false ∧
      (t.cpus i).control = (s.cpus i).control ∧ ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem effect (k : Code) {encoding : List (BitVec 8)} (enc : bytes k = encoding) :
    Effect k encoding := by
  subst encoding
  refine ⟨rfl, checked k, ?_⟩
  intro base site pol i s a n live ok
  obtain ⟨u, path, arch, _, ctrl, other⟩ := stores site pol k i s n live (Nat.le_refl _) ok
  let b := prefixState k n a
  obtain ⟨left, _, running, irq, _⟩ := remaining k n a (Nat.le_refl _)
  have zero : count b = 0 := left.trans (Nat.sub_self _)
  have empty : b.isa.regs.get .rcx = 0 := BitVec.toNat_eq.mpr zero
  have live' : b.isa.stopped = false := running.trans live
  have eq : step (instr k) b.isa = b.isa.advance (bytes k).length :=
    (show step (instr k) b.isa = update k b.isa from (checked k b.isa live').1).trans
      (ite_eq_left empty)
  let c : CpuState (platform base) := { u.cpus i with arch := retire b (b.isa.advance (bytes k).length) }
  have last : (machine base site pol k).step u (marker site i) (replaceCpu u i c) := by
    refine ⟨i, c, ?_, rfl⟩
    change (u.cpus i).arch = b at arch
    simp only [rule, arch, live', zero, ite_true, eq]
    exact ⟨trivial, trivial, rfl⟩
  refine ⟨_, path.trans (.single last), ?_⟩
  simp only [replaceCpu, ite_true]
  exact ⟨rfl, zero, irq, rfl, ctrl, fun j hj => by simp [hj, other j hj]⟩

/-- A denied element leaves the completed prefix intact. The frame points
at the original REP. The exact gate state permits pageFault_retry
when the handler preserves the interrupted context. -/
theorem fault (site : Asm.Site) (pol : Policy) (k : Code) (i : CpuId)
    (s : MachineState (platform p)) (n : Nat) (va : VirtAddr) (code : Val)
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (bound : n < count (s.cpus i).arch)
    (ok : permitted pol k (s.cpus i).tlb n (s.cpus i).arch)
    (bad : denied pol k (prefixState k n (s.cpus i).arch) (s.cpus i).tlb = some (va, code)) :
    let a : State := (s.cpus i).arch
    let b := prefixState k n a
    ∃ t, Steps (machine p site pol k) s
        (List.replicate n .tau ++ [.vis (.exceptionEnter i 14 code.toNat.toUInt64)]) t ∧
      let f : State := (t.cpus i).arch
      f = pageFault b (pol.gate b) va code ∧
      f.cr .cr2 = va.toBitVec ∧ f.isa.mem = b.isa.mem ∧ count f = count a - n ∧
      f.isa.regs.get .rdi = b.isa.regs.get .rdi ∧ f.isa.regs.get .rsi = b.isa.regs.get .rsi ∧
      f.frames.head? = some ⟨a.mode, a.isa.rip, b.isa.regs.get .rsp, flags b, 14, some code⟩ ∧
      (t.cpus i).control = (s.cpus i).control := by
  intro a b
  obtain ⟨u, path, arch, tlb, ctrl, _⟩ := stores site pol k i s n live (Nat.le_of_lt bound) ok
  obtain ⟨left, pc, running, _, _, mode⟩ := remaining k n a (Nat.le_of_lt bound)
  have nz : count b ≠ 0 := by rw [show count b = count a - n from left]; exact Nat.sub_ne_zero_of_lt bound
  let g := pol.gate b
  let c : CpuState (platform p) := { u.cpus i with arch := pageFault b g va code }
  have last : (machine p site pol k).step u (.vis (.exceptionEnter i 14 code.toNat.toUInt64))
      (replaceCpu u i c) := by
    refine ⟨i, c, ?_, rfl⟩
    change (u.cpus i).arch = b at arch
    change denied pol k b (s.cpus i).tlb = _ at bad
    have run : b.isa.stopped = false := running.trans live
    rw [← tlb] at bad
    simp only [rule, arch, run, ite_eq_right nz, bad]
    exact ⟨trivial, trivial, rfl⟩
  refine ⟨_, path.trans (.single last), ?_⟩
  simp only [replaceCpu, ite_true, c]
  refine ⟨rfl, ?_⟩
  change b.mode = a.mode at mode
  change b.isa.rip = a.isa.rip at pc
  rw [← pc, ← mode]
  unfold pageFault enter
  cases g.mask <;> exact ⟨rfl, rfl, left, rfl, rfl, rfl, ctrl⟩

open Jit

/-- Full-length witness check, including the repeat and operand-size prefixes. -/
def decode (k : Code) (bs : Bytes) : Option Instr :=
  if bs = bytes k then some (instr k) else none

def bound (k : Code) (bs : Bytes) (a : State) : Prop :=
  decode k bs = some (instr k) ∧ X64.fetch a.isa bs.length = bs

def entry (site : Asm.Site) (pol : Policy) (k : Code) (bs : Bytes) :
    Dispatch.Entry (platform p) where
  actual i c l d := bound k bs c.arch ∧ rule site pol k (step (instr k)) i c l d
  effect i c l d := bound k bs c.arch ∧ rule site pol k (update k) i c l d
  sound := by
    rintro i c l d ⟨fetch, h⟩
    have eq : step (instr k) (c.arch : State).isa = update k (c.arch : State).isa :=
      (checked k _ h.1).1
    refine ⟨fetch, ?_⟩
    simpa only [rule, eq] using h

/-- REP rows mark the end of a site. An unmarked or malformed row
cannot use the fallback. Each restart checks the current instruction bytes. -/
def lookup (table : FamilyTable Code) (pol : Policy) (other : Dispatch.Lookup (platform p)) :
    Dispatch.Lookup (platform p) :=
  fun i c => match table (c.arch : State).isa.rip with
    | none => other i c
    | some row => row.site.map fun site => entry site pol row.op row.bytes

theorem issue_iff (table : FamilyTable Code) (pol : Policy) (other : Dispatch.Lookup (platform p))
    (site : Asm.Site) (k : Code) (bs : Bytes)
    (i : CpuId) (c d : CpuState (platform p)) (l : Label)
    (hit : table (c.arch : State).isa.rip = some ⟨k, bs, some site⟩) :
    Dispatch.issue (lookup table pol other) Dispatch.Entry.actual i c l d ↔
      bs = bytes k ∧ X64.fetch (c.arch : State).isa bs.length = bs ∧
      rule site pol k (step (instr k)) i c l d := by
  simp [Dispatch.issue, lookup, hit, entry, bound, decode, and_assoc]

/-- Dynamic write sets use the current source bytes at every iteration,
including aliasing and either direction of traversal. -/
def writes (k : Code) (a : State) :=
  X64.stores (a.isa.regs.get .rdi) (value k a.isa) k.size.bytes

def outside (k : Code) (x : Word) : Nat → State → Prop
  | 0, _ => True
  | n+1, a => x ∉ (writes k a).map Prod.fst ∧ outside k x n (iteration k a)

theorem mapped {V : Type} (regs : RegMap V GPR) (mem : MemRel) (r : V) (x : Word)
    (k : Code) (n : Nat) (a : State)
    (hr : regs r ≠ .rcx ∧ regs r ≠ .rdi ∧ (k.src = .memory → regs r ≠ .rsi))
    (hx : outside k (mem x) n a) :
    let project := fun t : State => (X64.observe t.isa).project regs mem
    let b := prefixState k n a
    (project b).reg r = (project a).reg r ∧ (project b).mem x = (project a).mem x := by
  induction n generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨reg, byte⟩ := ih (iteration k a) hx.2
    refine ⟨reg.trans ?_, byte.trans ?_⟩
    · change (store k a.isa).regs.get (regs r) = a.isa.regs.get (regs r)
      obtain ⟨src, sz⟩ := k
      cases src <;> simp [store, Cpu.setReg, Cpu.writeMem, Ne.symm hr.1, Ne.symm hr.2.1]
      exact Regs.get_set_ne _ _ _ _ (Ne.symm (hr.2.2 rfl))
    · have frame := patch_frame a.isa.mem.read (writes k a) (mem x) hx.1
      change (store k a.isa).mem.read (mem x) = a.isa.mem.read (mem x)
      obtain ⟨src, sz⟩ := k
      cases src <;> simpa only [store, Cpu.setReg, Cpu.writeMem, Mem.writeSize,
        X64.write_bytes, writes] using frame

end Solver.Isa.Repeat

namespace Solver.Isa.RepeatStore
open Solver.Core Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.RepeatStore
open EnvSpec Klean.Isa.IsaDischarge X86

variable {p : Platform}

abbrev instr (sz : Size) := Repeat.instr (code sz)
abbrev update (sz : Size) := Repeat.update (code sz)
abbrev rule (site : Asm.Site) (pol : Policy) (sz : Size) (f : Cpu → Cpu) : CpuRule (platform p) :=
  Repeat.rule site pol.extend (code sz) f
abbrev machine (p : Platform) (site : Asm.Site) (pol : Policy) (sz : Size) :=
  Repeat.machine p site pol.extend (code sz)
abbrev Effect (sz : Size) := Repeat.Effect (code sz)

theorem checked (sz : Size) : x86 [instr sz] (update sz) :=
  Repeat.checked (code sz)

def simulation (p : Platform) (site : Asm.Site) (pol : Policy) (sz : Size) :
    ForwardSim (machine p site pol sz)
      (CpuRule.machine (rule (p := p) site pol sz (update sz))) some :=
  Repeat.simulation p site pol.extend (code sz)

theorem fence_requires_empty (site : Asm.Site) (pol : Policy) (sz : Size) (i : CpuId)
    {s t : MachineState (platform p)}
    (h : (machine p site pol sz).step s (.vis (.fence i .compilerBarrier)) t) :
    "memory" ∈ site.clobbers ∧ count (s.cpus i).arch = 0 ∧
      ((t.cpus i).arch : State).shadow = false ∧ (t.cpus i).control = (s.cpus i).control :=
  Repeat.fence_requires_empty site pol.extend (code sz) i h

theorem stores (site : Asm.Site) (pol : Policy) (sz : Size) (i : CpuId)
    (s : MachineState (platform p)) (n : Nat)
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (bound : n ≤ count (s.cpus i).arch)
    (ok : permitted pol sz (s.cpus i).tlb n (s.cpus i).arch) :
    ∃ t, Steps (machine p site pol sz) s (List.replicate n .tau) t ∧
      (t.cpus i).arch = prefixState sz n (s.cpus i).arch ∧
      (t.cpus i).tlb = (s.cpus i).tlb ∧ (t.cpus i).control = (s.cpus i).control ∧
      ∀ j, j ≠ i → t.cpus j = s.cpus j :=
  Repeat.stores site pol.extend (code sz) i s n live bound ok

theorem effect (sz : Size) {encoding : List (BitVec 8)} (enc : bytes sz = encoding) :
    Effect sz encoding :=
  Repeat.effect (code sz) enc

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
  obtain ⟨t, path, _, cr, mem, left, dst, _, frame, ctrl⟩ :=
    Repeat.fault site pol.extend (RepeatStore.code sz) i s n va code live bound ok bad
  exact ⟨t, path, cr, mem, left, dst, frame, ctrl⟩

end Solver.Isa.RepeatStore
