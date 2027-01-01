import Std.Data.HashMap.Lemmas
import Solver.Isa.Jit.X86
import Solver.Isa.Jit.Arm

/-! PC-indexed translation validation. A table can be implemented by any
lookup structure. Static validation covers every selected row, while
fetch and successful execution are runtime premises. A missing row is
a boundary, never evidence of termination or whole-program coverage. -/
namespace Solver.Isa.Jit
open Solver.Core

structure Row (Op : Type) where
  op : Op
  bytes : Bytes
  /-- Only the final instruction of an inline site carries its clobbers. -/
  site : Option EnvSpec.Asm.Site := none

abbrev FamilyTable (Op : Type) := Word → Option (Row Op)

variable {P Q : Platform} {Op R V : Type} [DecidableEq R]

def Row.label (row : Row Op) (i : CpuId) : Label :=
  match row.site with
  | none => .tau
  | some site => marker site i

theorem Row.memory (row : Row Op) (i : CpuId) (site : EnvSpec.Asm.Site)
    (last : row.site = some site) (mem : "memory" ∈ site.clobbers) :
    row.label i = .vis (.fence i .compilerBarrier) := by
  simp [label, last, marker, mem]

namespace Backend
variable (b : Backend P Op R) (table : FamilyTable Op)

def Checked : Prop := ∀ pc row, table pc = some row → b.check row.op row.bytes = true

/-- Validate all rows and build a PC index in one pass. A duplicate
address or malformed encoding rejects the entire input. -/
def index : List (Word × Row Op) → Std.HashMap Word (Row Op) → Option (Std.HashMap Word (Row Op))
  | [], acc => some acc
  | (pc, row) :: rest, acc =>
    if acc.contains pc || !b.check row.op row.bytes then none
    else index rest (acc.insert pc row)

private theorem index_sound (rows : List (Word × Row Op)) (acc out : Std.HashMap Word (Row Op))
    (valid : b.Checked (fun pc => acc[pc]?)) (ok : b.index rows acc = some out) :
    b.Checked (fun pc => out[pc]?) := by
  induction rows generalizing acc with
  | nil => cases ok; exact valid
  | cons entry rest ih =>
    obtain ⟨pc, row⟩ := entry
    rw [index] at ok
    split at ok
    · contradiction
    next guard =>
      apply ih _ _ ok
      intro addr selected found
      simp only [Std.HashMap.getElem?_insert] at found
      split at found
      · cases found
        simp at guard
        exact guard.2
      · exact valid _ _ found

theorem checked_rows (rows : List (Word × Row Op)) (out : Std.HashMap Word (Row Op))
    (ok : b.index rows ∅ = some out) : b.Checked (fun pc => out[pc]?) :=
  b.index_sound rows ∅ out (by intro pc row h; simp at h) ok

def enabled (s : P.ArchState) (row : Row Op) : Prop :=
  table (b.observe s).pc = some row ∧ b.live s ∧ b.ready row.op row.bytes s

def actual : CpuRule P := fun i c l d =>
  ∃ row, b.enabled table c.arch row ∧ l = row.label i ∧
    d = { c with arch := b.execute row.op c.arch }

/-- The abstract instruction specifies the next PC, all registers and
all bytes. Unobserved ISA state such as flags remains concrete at issue. -/
def spec : CpuRule P := fun i c l d =>
  ∃ row, b.enabled table c.arch row ∧ l = row.label i ∧
    d.control = c.control ∧ d.tlb = c.tlb ∧ d.pending = c.pending ∧ b.live d.arch ∧
    b.observe d.arch = (b.effect row.op c.arch).apply (b.observe c.arch)

theorem sound (checked : b.Checked table) (i : CpuId) (c : CpuState P) (l : Label) (d)
    (step : b.actual table i c l d) : b.spec table i c l d := by
  obtain ⟨row, h, rfl, rfl⟩ := step
  exact ⟨row, h, rfl, rfl, rfl, rfl, b.correct _ _ _ (checked _ _ h.1) h.2.2 h.2.1⟩

def simulation (checked : b.Checked table) (env : MachineSemantics P) :
    ForwardSim (CpuRule.interleave (b.actual table) env)
      (CpuRule.interleave (b.spec table) env) some :=
  CpuRule.interleaveSim env (b.sound table checked)

variable (regs : RegMap V R) (mem : MemRel)

def project (s : P.ArchState) := (b.observe s).project regs mem

theorem frame (checked : b.Checked table) (s : P.ArchState) (row : Row Op)
    (h : b.enabled table s row) (r : V) (x : Word)
    (hr : (b.effect row.op s).dst.map Prod.fst ≠ some (regs r))
    (hx : mem x ∉ (b.effect row.op s).writes.map Prod.fst) :
    let t := b.project regs mem (b.execute row.op s)
    t.reg r = (b.project regs mem s).reg r ∧ t.mem x = (b.project regs mem s).mem x := by
  unfold project
  rw [(b.correct _ _ _ (checked _ _ h.1) h.2.2 h.2.1).2]
  exact Delta.frame _ _ _ _ _ _ hr hx

/-- One obligation per family for an independent VM. The relation can
interpret a native PC via a code map. It need not identify guest and host
addresses. The obligation refers only to the calculated write set and
successor, without unfolding either ISA interpreter. -/
def Implements (vm : CpuRule Q) (rel : Snapshot V → CpuState Q → Prop) (f : Family) : Prop :=
  ∀ i s row q, b.family row.op = f → b.enabled table s row →
    rel (b.project regs mem s) q →
    ∃ q', vm i q (row.label i) q' ∧
      rel (((b.effect row.op s).apply (b.observe s)).project regs mem) q'

def vmSim (checked : b.Checked table) (vm : CpuRule Q) (rel : Snapshot V → CpuState Q → Prop)
    (matchesVM : ∀ f, b.Implements table regs mem vm rel f) :
    ForwardSim (CpuRule.machine (b.actual table)) (CpuRule.machine vm) some where
  rel s t := ∀ i, rel (b.project regs mem (s.cpus i).arch) (t.cpus i)
  sim := by
    rintro s l _ t linked ⟨i, d, step, rfl⟩
    obtain ⟨row, h, rfl, _, _, _, _, eq⟩ := b.sound table checked i _ _ _ step
    obtain ⟨q, hq, link⟩ := matchesVM _ i _ row _ rfl h (linked i)
    refine ⟨replaceCpu t i q, Steps.single (M := CpuRule.machine vm) (l := row.label i)
      ⟨i, q, hq, rfl⟩, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [replaceCpu, ite_true, project, eq] using link
    · simpa only [replaceCpu, ite_eq_right hj] using linked j

end Backend

namespace X64.Arithmetic
open Solver.Machine.Arch.X86

/-- A multi-instruction site needs a PC and fetch binding at each
intermediate state. Only the final row emits the compiler marker. -/
def Bound (table : FamilyTable Code) (site : EnvSpec.Asm.Site) :
    List Arithmetic → X86.Cpu → Prop
  | [], _ => True
  | a :: rest, s =>
    table s.rip = some ⟨a.code, encode a.code, if rest.isEmpty then some site else none⟩ ∧
    fetch s (encode a.code).length = encode a.code ∧ Bound table site rest (a.update s)

private theorem issue {p : Platform} (table : FamilyTable Code) (site : EnvSpec.Asm.Site)
    (i : CpuId) (a : Arithmetic) (rest : List Arithmetic) (s : MachineState (platform p))
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (bound : Bound table site (a :: rest) ((s.cpus i).arch : State).isa) :
    ∃ t, (CpuRule.machine ((backend p).actual table)).step s
      (if rest.isEmpty then marker site i else .tau) t ∧
      ((t.cpus i).arch : State).isa = a.update ((s.cpus i).arch : State).isa := by
  obtain ⟨found, bytesEq, _⟩ := bound
  let u := ((s.cpus i).arch : State).isa
  let c : CpuState (platform p) := { s.cpus i with arch := retire (s.cpus i).arch (a.update u) }
  have eq : execute a.code u = a.update u := by
    unfold execute
    rw [fetched (op := a.code) (bs := encode a.code) (by simp [decode]) bytesEq]
    exact (a.single u live).1
  refine ⟨replaceCpu s i c, ⟨i, c, ⟨_, ⟨found, live, bytesEq, trivial⟩, ?_, ?_⟩, rfl⟩, ?_⟩
  · cases rest <;> rfl
  · change c = { s.cpus i with arch := retire (s.cpus i).arch (execute a.code u) }
    rw [eq]
  · simp [replaceCpu, c, retire, u]

theorem block {p : Platform} (table : FamilyTable Code) (site : EnvSpec.Asm.Site)
    (i : CpuId) (a : Arithmetic) (rest : List Arithmetic) (s : MachineState (platform p))
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (bound : Bound table site (a :: rest) ((s.cpus i).arch : State).isa) :
    ∃ t, Steps (CpuRule.machine ((backend p).actual table)) s
      (List.replicate rest.length .tau ++ [marker site i]) t ∧
      ((t.cpus i).arch : State).isa = run (a :: rest) ((s.cpus i).arch : State).isa := by
  induction rest generalizing a s with
  | nil =>
    obtain ⟨t, step, post⟩ := issue table site i a [] s live bound
    exact ⟨t, Steps.single step, post⟩
  | cons b bs ih =>
    obtain ⟨t, step, post⟩ := issue table site i a (b :: bs) s live bound
    have ok : ((t.cpus i).arch : State).isa.stopped = false := by
      rw [post]
      exact (a.single _ live).2
    obtain ⟨v, path, done⟩ := ih b t ok (by rw [post]; exact bound.2.2)
    rw [post] at done
    exact ⟨v, Steps.step step path, done⟩

end X64.Arithmetic

end Solver.Isa.Jit

/-! Compatibility bounds for the original counter API. -/
namespace Klean.Isa

/-- Abstract ISA instruction: `.hlt` is kind `0`. -/
structure JitInstr where
  kind : Nat
  deriving DecidableEq, Repr

/-- Run a decoded program; kind `0` halts. -/
def runProg : List JitInstr → Nat → Nat
  | [], n => n
  | i :: rest, n =>
      if i.kind = 0 then n else runProg rest (n + 1)

theorem runProg_mono (prog : List JitInstr) (n : Nat) : n ≤ runProg prog n := by
  induction prog generalizing n with
  | nil => exact Nat.le_refl n
  | cons i rest ih =>
      by_cases h : i.kind = 0
      · simp only [runProg, ite_eq_left h]; exact Nat.le_refl n
      · simp only [runProg, ite_eq_right h]
        exact Nat.le_trans (Nat.le_succ n) (ih (n + 1))

/-- Bounded run of a decoded program. -/
def stepProg : List JitInstr → Nat → Nat → Nat
  | [], n, _ => n
  | i :: rest, n, k =>
      match k with
      | 0 => n
      | k + 1 => if i.kind = 0 then n else stepProg rest (n + 1) k

theorem stepProg_mono : ∀ (k : Nat) (prog : List JitInstr) (n : Nat),
    n ≤ stepProg prog n k := by
  intro k
  induction k with
  | zero => intro prog n; cases prog <;> exact Nat.le_refl n
  | succ k ih =>
      intro prog n
      cases prog with
      | nil => exact Nat.le_refl n
      | cons i rest =>
          simp only [stepProg]
          by_cases h : i.kind = 0
          · simp only [ite_eq_left h]; exact Nat.le_refl n
          · simp only [ite_eq_right h]
            exact Nat.le_trans (Nat.le_succ n) (ih rest (n + 1))

end Klean.Isa
