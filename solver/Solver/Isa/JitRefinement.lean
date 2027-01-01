import Solver.Isa.Syscall
import Solver.Isa.Jit.Body
import Solver.Isa.Dispatch
import Solver.Isa.Bytes
import Std.Data.HashMap.Lemmas
import Solver.Isa.Jit.X86
import Solver.Isa.Jit.Arm
import Solver.Isa.Jit.Literal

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

theorem vmStep (checked : b.Checked table) (vm : CpuRule Q) (rel : Snapshot V → CpuState Q → Prop)
    (matchesVM : ∀ f, b.Implements table regs mem vm rel f)
    {s : MachineState P} {u : MachineState Q} {i : CpuId} {l : Label} {d : CpuState P}
    (linked : ∀ j, rel (b.project regs mem (s.cpus j).arch) (u.cpus j))
    (step : b.actual table i (s.cpus i) l d) :
    ∃ q, vm i (u.cpus i) l q ∧
      ∀ j, rel (b.project regs mem ((replaceCpu s i d).cpus j).arch) ((replaceCpu u i q).cpus j) := by
  obtain ⟨row, h, rfl, _, _, _, _, eq⟩ := b.sound table checked i _ _ _ step
  obtain ⟨q, hq, link⟩ := matchesVM _ i _ row _ rfl h (linked i)
  refine ⟨q, hq, ?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [replaceCpu, ite_true, project, eq] using link
  · simpa only [replaceCpu, ite_eq_right hj] using linked j

def vmSim (checked : b.Checked table) (vm : CpuRule Q) (rel : Snapshot V → CpuState Q → Prop)
    (matchesVM : ∀ f, b.Implements table regs mem vm rel f) :
    ForwardSim (CpuRule.machine (b.actual table)) (CpuRule.machine vm) some where
  rel s t := ∀ i, rel (b.project regs mem (s.cpus i).arch) (t.cpus i)
  sim := by
    rintro s l _ t linked ⟨i, d, step, rfl⟩
    obtain ⟨q, hq, link⟩ := b.vmStep table regs mem checked vm rel matchesVM linked step
    exact ⟨replaceCpu t i q, .single (M := CpuRule.machine vm) (l := l) ⟨i, q, hq, rfl⟩, link⟩

/-- Relate mixed executions without hiding hardware events. A guest
supplies one rule per scalar family and a separate transfer for the
environment. The shared frame can relate queues and translations on
platforms with different CPU state types. -/
def interleavedVmSim (checked : b.Checked table) (vm : CpuRule Q)
    (rel : Snapshot V → CpuState Q → Prop)
    (matchesVM : ∀ f, b.Implements table regs mem vm rel f)
    (host : MachineSemantics P) (guest : MachineSemantics Q)
    (frame : MachineState P → MachineState Q → Prop)
    (localFrame : ∀ s u i a d l, frame s u → vm i (u.cpus i) l d →
      frame (replaceCpu s i { s.cpus i with arch := a }) (replaceCpu u i d))
    (external : ∀ s l t u, frame s u →
      (∀ i, rel (b.project regs mem (s.cpus i).arch) (u.cpus i)) → host.step s l t →
      ∃ v, guest.step u l v ∧ frame t v ∧
        ∀ i, rel (b.project regs mem (t.cpus i).arch) (v.cpus i)) :
    ForwardSim (CpuRule.interleave (b.actual table) host) (CpuRule.interleave vm guest) some where
  rel s u := frame s u ∧ ∀ i, rel (b.project regs mem (s.cpus i).arch) (u.cpus i)
  sim := by
    rintro s l t u ⟨fr, link⟩ (⟨i, d, step, rfl⟩ | env)
    · obtain ⟨q, hq, next⟩ := b.vmStep table regs mem checked vm rel matchesVM link step
      obtain ⟨_, _, _, rfl⟩ := step
      exact ⟨replaceCpu u i q, .single (M := CpuRule.interleave vm guest) (l := l)
        (Or.inl ⟨i, q, hq, rfl⟩), localFrame _ _ _ _ _ _ fr hq, next⟩
    · obtain ⟨v, hv, next⟩ := external s l t u fr link env
      exact ⟨v, .single (M := CpuRule.interleave vm guest) (l := l) (Or.inr hv), next⟩

/-- A guest operation ends at the first marked row. Intermediate PCs,
including taken branches, come from actual execution. A missing row or a
failed fetch cannot complete an expansion. -/
inductive Expansion : P.ArchState → List (Delta R) → EnvSpec.Asm.Site → P.ArchState → Prop
  | last {a op bs site} (ok : b.enabled table a ⟨op, bs, some site⟩) :
      Expansion a [b.effect op a] site (b.execute op a)
  | more {a op bs ds site z} (ok : b.enabled table a ⟨op, bs, none⟩)
      (tail : Expansion (b.execute op a) ds site z) :
      Expansion a (b.effect op a :: ds) site z

/-- A fixed table cannot skip the first boundary or choose a different
sequence of writes at the same initial state. -/
theorem expansion_unique {a y z : P.ArchState} {ds es : List (Delta R)}
    {s t : EnvSpec.Asm.Site} (left : b.Expansion table a ds s y)
    (right : b.Expansion table a es t z) : ds = es ∧ s = t ∧ y = z := by
  induction left generalizing es t z with
  | last h =>
    cases right with
    | last g => cases Option.some.inj (h.1.symm.trans g.1); exact ⟨rfl, rfl, rfl⟩
    | more g _ => cases Option.some.inj (h.1.symm.trans g.1)
  | more h _ ih =>
    cases right with
    | last g => cases Option.some.inj (h.1.symm.trans g.1)
    | more g tail =>
      cases Option.some.inj (h.1.symm.trans g.1)
      obtain ⟨rfl, rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl, rfl⟩

def applyDeltas (ds : List (Delta R)) (s : Snapshot R) :=
  ds.foldl (fun t d => d.apply t) s

theorem expansion_sound (checked : b.Checked table)
    {a z : P.ArchState} {ds : List (Delta R)} {site : EnvSpec.Asm.Site}
    (run : b.Expansion table a ds site z) :
    b.live z ∧ b.observe z = applyDeltas ds (b.observe a) := by
  induction run with
  | last h => exact b.correct _ _ _ (checked _ _ h.1) h.2.2 h.2.1
  | more h _ ih =>
    rw [(b.correct _ _ _ (checked _ _ h.1) h.2.2 h.2.1).2] at ih
    exact ih

/-- Check the dynamic footprint of each instruction in execution order.
Address calculations include any register writes earlier in the block. -/
theorem expansion_frame (checked : b.Checked table)
    {a z : P.ArchState} {ds : List (Delta R)} {site : EnvSpec.Asm.Site}
    (run : b.Expansion table a ds site z) (r : V) (x : Word)
    (hr : ∀ d ∈ ds, d.dst.map Prod.fst ≠ some (regs r))
    (hx : ∀ d ∈ ds, mem x ∉ d.writes.map Prod.fst) :
    (b.project regs mem z).reg r = (b.project regs mem a).reg r ∧
    (b.project regs mem z).mem x = (b.project regs mem a).mem x := by
  induction run with
  | last h => exact b.frame table regs mem checked _ _ h r x (hr _ (by simp)) (hx _ (by simp))
  | more h _ ih =>
    obtain ⟨rr, mm⟩ := ih (fun d hd => hr d (List.mem_cons_of_mem _ hd))
      (fun d hd => hx d (List.mem_cons_of_mem _ hd))
    obtain ⟨reg, byte⟩ := b.frame table regs mem checked _ _ h r x (hr _ (by simp)) (hx _ (by simp))
    exact ⟨rr.trans reg, mm.trans byte⟩

theorem expand (i : CpuId) (s : MachineState P)
    {z : P.ArchState} {ds : List (Delta R)} {site : EnvSpec.Asm.Site}
    (run : b.Expansion table (s.cpus i).arch ds site z) :
    Steps (CpuRule.machine (b.actual table)) s
      (List.replicate (ds.length - 1) .tau ++ [marker site i])
      (replaceCpu s i { s.cpus i with arch := z }) := by
  generalize eq : (s.cpus i).arch = a at run
  induction run generalizing s with
  | last h =>
    rw [← eq] at h ⊢
    exact .single ⟨i, _, ⟨_, h, rfl, rfl⟩, rfl⟩
  | @more a op bs ds site z h tail ih =>
    let c := { s.cpus i with arch := b.execute op a }
    let u := replaceCpu s i c
    have self : u.cpus i = c := by simp [u, replaceCpu]
    have rest := ih u (by rw [self])
    have nonempty : ds ≠ [] := by cases tail <;> simp
    have len : (b.effect op a :: ds).length - 1 = ds.length - 1 + 1 := by
      cases ds <;> simp_all
    rw [len, List.replicate_succ, List.cons_append]
    have one : b.actual table i (s.cpus i) .tau c := by
      subst a
      exact ⟨_, h, rfl, rfl⟩
    refine .step (s₂ := u) ⟨i, c, one, rfl⟩ ?_
    have collapse (d : CpuState P) : replaceCpu u i d = replaceCpu s i d := by
      simp only [u, replaceCpu]
      congr 1
      funext j
      by_cases e : j = i <;> simp [e]
    rw [self, collapse] at rest
    exact rest

def grouped : CpuRule P := fun i c l d =>
  ∃ ds site z, b.Expansion table c.arch ds site z ∧ l = marker site i ∧ d = { c with arch := z }

/-- One transfer per guest family, on the projected result of all writes.
The classifier maps native entry PCs to guest operations independently of
the number and kinds of instructions used to implement each operation. -/
def GroupImplements {F : Type} (classify : Word → F) (vm : CpuRule Q)
    (rel : Snapshot V → CpuState Q → Prop) (f : F) : Prop :=
  ∀ i a ds site z g, classify (b.observe a).pc = f → b.Expansion table a ds site z →
    rel (b.project regs mem a) g →
    ∃ g', vm i g (marker site i) g' ∧ rel ((applyDeltas ds (b.observe a)).project regs mem) g'

def groupSim {F : Type} (classify : Word → F) (checked : b.Checked table)
    (vm : CpuRule Q) (rel : Snapshot V → CpuState Q → Prop)
    (ok : ∀ f, b.GroupImplements table regs mem classify vm rel f) :
    ForwardSim (CpuRule.machine (b.grouped table)) (CpuRule.machine vm) some where
  rel s t := ∀ j, rel (b.project regs mem (s.cpus j).arch) (t.cpus j)
  sim := by
    rintro s l _ t linked ⟨i, d, ⟨ds, site, z, run, rfl, rfl⟩, rfl⟩
    obtain ⟨g, step, next⟩ := ok _ i _ _ _ _ _ rfl run (linked i)
    refine ⟨replaceCpu t i g, .single ⟨i, g, step, rfl⟩, ?_⟩
    intro j
    by_cases eq : j = i
    · subst j
      simpa only [replaceCpu, ite_true, project, (b.expansion_sound table checked run).2] using next
    · simpa [replaceCpu, eq] using linked j

def visible : Label → Option Label
  | .tau => none
  | .vis e => some (.vis e)

/-- Separate retirements realize the grouped execution, preserving all
visible markers. The converse needs an interference and boundary proof. -/
theorem expand_trace {s t : MachineState P} {tr : Trace}
    (path : Steps (CpuRule.machine (b.grouped table)) s tr t) :
    ∃ fine, Steps (CpuRule.machine (b.actual table)) s fine t ∧
      mapTrace visible fine = mapTrace visible tr := by
  induction path with
  | refl => exact ⟨[], .refl _, rfl⟩
  | @step a _ _ _ ls one _ ih =>
    obtain ⟨i, d, ⟨ds, site, z, run, rfl, rfl⟩, rfl⟩ := one
    obtain ⟨fine, tail, same⟩ := ih
    have silent (n : Nat) : mapTrace visible (List.replicate n .tau) = [] := by
      induction n <;> simp_all only [List.replicate_zero, List.replicate_succ, mapTrace, visible]
    refine ⟨_, (b.expand table i a run).trans tail, ?_⟩
    rw [mapTrace_append, mapTrace_append, silent, List.nil_append, same]
    exact (mapTrace_append visible [marker site i] ls).symm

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

namespace Solver.Isa.Jit.Expansion.X64
open Solver.Core Solver.Machine.Arch.X86 X86 Klean.Isa.IsaDischarge

abbrev Table := FamilyTable (Jit.X64.Code ⊕ Code)

def Effect (w : Bool) (r : GPR) (v : Val) (u : UnKind) (bs : Bytes) : Prop :=
  let a := Code.mk w r (.literal v)
  let b := Code.mk w r (.unary u)
  bs = encoding w r v u ∧ x86 [a.instr, b.instr] (b.update ∘ a.update) ∧
  ∀ {p : Platform} (site : EnvSpec.Asm.Site) (s : MachineState (platform p)) (i : CpuId)
    (table : Table),
    let c := s.cpus i
    let cpu := (c.arch : State).isa
    cpu.stopped = false → fetch cpu.mem cpu.rip bs.length = bs →
    table cpu.rip = some ⟨.inr a, a.bytes, none⟩ →
    table (cpu.rip + BitVec.ofNat 64 a.bytes.length) = some ⟨.inr b, b.bytes, some site⟩ →
    ∃ z, (mixed p).Expansion table c.arch [delta a cpu, delta b (a.update cpu)] site z ∧
      Steps (CpuRule.machine ((mixed p).actual table)) s [.tau, marker site i]
        (replaceCpu s i { c with arch := z }) ∧
      (z : State).isa = b.update (a.update cpu) ∧ (z : State).shadow = false ∧
      irqEnabled z = irqEnabled c.arch

theorem effect (w : Bool) (r : GPR) (v : Val) (u : UnKind) {bs : Bytes}
    (enc : bs = encoding w r v u) : Effect w r v u bs := by
  unfold Effect
  intro a b
  refine ⟨enc, x86_append a.checked b.checked, ?_⟩
  intro p site s i table c cpu live image first last
  rw [enc, encoding, List.length_append, fetch_append] at image
  obtain ⟨left, right⟩ := List.append_inj image (by simp [fetch])
  let mid := retire c.arch (a.update cpu)
  let z := retire mid (b.update mid.isa)
  have eq : (mixed p).execute (.inr a) c.arch = mid :=
    congrArg (retire c.arch) ((fetched a cpu a.bytes (by simp [Code.decode]) left).trans
      (a.checked _ live).1)
  have bound : (mixed p).enabled table mid ⟨.inr b, b.bytes, some site⟩ := by
    refine ⟨?_, (a.checked _ live).2, ?_⟩
    · change table (a.update cpu).rip = _
      rw [(a.linear cpu).2]
      exact last
    · change fetch (a.update cpu).mem (a.update cpu).rip b.bytes.length = b.bytes
      rw [(a.linear cpu).1, (a.linear cpu).2]
      exact right
  have endEq : (mixed p).execute (.inr b) mid = z :=
    congrArg (retire mid) ((fetched b mid.isa b.bytes (by simp [Code.decode]) bound.2.2).trans
      (b.checked _ (a.checked _ live).2).1)
  have run : (mixed p).Expansion table c.arch [delta a cpu, delta b mid.isa] site z := by
    have tail := Backend.Expansion.last bound
    rw [endEq] at tail
    have start : (mixed p).enabled table c.arch ⟨.inr a, a.bytes, none⟩ := ⟨first, live, left⟩
    exact .more start (eq.symm ▸ tail)
  exact ⟨z, run, (mixed p).expand table i s run, rfl, rfl, rfl⟩

end Solver.Isa.Jit.Expansion.X64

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

/-! A guest instruction may span several native instructions. A silent
interior step can leave the guest at the same PC only if the simulation
relation still holds. A visible event always needs a matching guest step. -/
namespace Solver.Isa.Jit.Block
open Solver.Core Solver.Isa.Dispatch

variable {P Q : Platform}

def visible : Label → Option Label
  | .tau => none
  | .vis e => some (.vis e)

def Linked (rel : CpuState P → CpuState Q → Prop)
    (s : MachineState P) (q : MachineState Q) : Prop :=
  ∀ i, rel (s.cpus i) (q.cpus i)

/-- The relation may depend on the native PC, for instance to recover
a temporarily spilled register. Apply one transfer rule per family. -/
def Transfer (spec : CpuRule P) (vm : CpuRule Q) (rel : CpuState P → CpuState Q → Prop) : Prop :=
  ∀ i c l d q, spec i c l d → rel c q →
    (l = .tau ∧ rel d q) ∨ ∃ u, vm i q l u ∧ rel d u

/-- Remove only silent native stutters. The guest may itself have silent
instructions. Neither compiler barriers nor traps disappear. -/
theorem replay {spec : CpuRule P} {vm : CpuRule Q} {rel : CpuState P → CpuState Q → Prop}
    (transfer : Transfer spec vm rel)
    {s t : MachineState P} {tr : Trace} (path : Steps (CpuRule.machine spec) s tr t)
    {q : MachineState Q} (start : Linked rel s q) :
    ∃ u guest, Steps (CpuRule.machine vm) q guest u ∧ Linked rel t u ∧
      mapTrace visible guest = mapTrace visible tr := by
  induction path generalizing q with
  | refl => exact ⟨q, [], .refl _, start, rfl⟩
  | @step s mid t l tr step _ ih =>
    obtain ⟨i, d, localStep, rfl⟩ := step
    rcases transfer i _ _ _ _ localStep (start i) with ⟨rfl, same⟩ | ⟨v, move, next⟩
    · apply ih
      intro j
      by_cases eq : j = i
      · subst j
        simpa only [replaceCpu, ite_true] using same
      · simpa only [replaceCpu, ite_eq_right eq] using start j
    · have linked : Linked rel (replaceCpu s i d) (replaceCpu q i v) := by
        intro j
        by_cases eq : j = i
        · subst j
          simpa only [replaceCpu, ite_true] using next
        · simpa only [replaceCpu, ite_eq_right eq] using start j
      obtain ⟨u, guest, tail, done, labels⟩ := ih linked
      refine ⟨u, l :: guest, .step ⟨i, v, move, rfl⟩ tail, done, ?_⟩
      simp only [mapTrace, labels]

/-- A table may mix arithmetic, memory and control transfers with
faulting instructions. Proofs need only the selected entry's effect. -/
theorem table_replay (table : Lookup P) {vm : CpuRule Q} {rel : CpuState P → CpuState Q → Prop}
    (transfer : Transfer (issue table Entry.effect) vm rel)
    {s t : MachineState P} {tr : Trace}
    (path : Steps (CpuRule.machine (issue table Entry.actual)) s tr t)
    {q : MachineState Q} (start : Linked rel s q) :
    ∃ u guest, Steps (CpuRule.machine vm) q guest u ∧ Linked rel t u ∧
      mapTrace visible guest = mapTrace visible tr :=
  replay transfer (CpuRule.refine_steps (Dispatch.refine table) path) start

end Solver.Isa.Jit.Block

namespace Solver.Isa.Jit.Continuation
open Solver.Core Solver.Isa.Dispatch EnvSpec

variable {p q : Platform} {ι family : Type}

/-- A target supplies a PC map and a family classifier. Lowering supplies
verified native rows. No callee names or calling convention are fixed. -/
structure Program (p : Platform) (ι family : Type) where
  atPC : Word → Option ι
  classify : ι → family
  lower : ι → Row p

namespace Program
variable (prog : Program p ι family) (k : Link p)

def table : FamilyTable p := fun pc => (prog.atPC pc).map prog.lower

/-- Each family proves transfer from the calculated update. The guest must
take a matching step, preserving the complete event including barriers. -/
def Implements (vm : MachineSemantics q) (rel : MachineState p → MachineState q → Prop)
    (f : family) : Prop :=
  ∀ i (s : MachineState p) v op, prog.classify op = f →
    prog.atPC (k.pc (s.cpus i).arch) = some op → (prog.lower op).ready (s.cpus i).arch →
    rel s v → ∃ w, vm.step v ((prog.lower op).label i (s.cpus i).arch) w ∧
      rel (Link.put (prog.lower op) i s) w

/-- Interference can change guest state. The environment must supply a
matching event and re-establish the same relation. -/
def guest (env : MachineSemantics p) (vm : MachineSemantics q)
    (rel : MachineState p → MachineState q → Prop)
    (transfer : ∀ f, prog.Implements k vm rel f)
    (external : ∀ s l t v, env.step s l t → rel s v → ∃ w, vm.step v l w ∧ rel t w) :
    ForwardSim (k.machine prog.table env) vm some where
  rel := rel
  sim := by
    rintro s l t v h (⟨i, d, ⟨e, found, step⟩, rfl⟩ | other)
    · unfold Link.lookup table at found
      obtain ⟨r, selected, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨op, pc, rfl⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨ready, rfl, rfl⟩ := (prog.lower op).entry.sound _ _ _ _ step
      obtain ⟨w, run, post⟩ := transfer _ i s v op rfl pc ready h
      exact ⟨w, Steps.single run, post⟩
    · obtain ⟨w, run, post⟩ := external s l t v other h
      exact ⟨w, Steps.single run, post⟩

theorem completed (env : MachineSemantics p) (vm : MachineSemantics q)
    (rel : MachineState p → MachineState q → Prop)
    (transfer : ∀ f, prog.Implements k vm rel f)
    (external : ∀ s l t v, env.step s l t → rel s v → ∃ w, vm.step v l w ∧ rel t w)
    (site : Asm.Site) (i : CpuId) {s t : MachineState p} {tr : Trace} {v : MachineState q}
    (init : rel s v) (first : prog.table (k.pc (s.cpus i).arch) = some k.call)
    (start : k.call.ready (s.cpus i).arch)
    (body : Steps (k.machine prog.table env) (Link.put k.call i s) tr t)
    (last : prog.table (k.pc (t.cpus i).arch) = some k.exit)
    (done : k.exit.ready (t.cpus i).arch)
    (link : k.saved (t.cpus i).arch = k.saved ((Link.put k.call i s).cpus i).arch) :
    let u := Link.put k.exit i t
    k.pc (u.cpus i).arch = k.next (s.cpus i).arch ∧
    ∃ w, Steps (marked vm site i) v
      (k.call.label i (s.cpus i).arch :: (tr ++ siteTrace site i (k.exit.label i (t.cpus i).arch))) w ∧
      rel u w := by
  obtain ⟨path, pc, _⟩ := k.replay prog.table env site i first start body last done link
  have identity (ls : Trace) : mapTrace some ls = ls := by
    induction ls <;> simp_all only [mapTrace]
  obtain ⟨w, run, post⟩ :=
    (markedSimAcross (prog.guest k env vm rel transfer external) site i).sound_steps path (s₂ := v) init
  rw [identity] at run
  exact ⟨pc, w, run, post⟩

end Program

namespace X64
open Solver.Machine.Arch.X86 _root_.X86

inductive Family where
  | alu64Reg | alu64Imm | alu32 | load | store | branch | jump | call | exit

inductive Instruction where
  | body (code : Code) (site : Asm.Site)
  | call (disp : BitVec 32)
  | exit

/-- The relative displacement is attached to the call site. Near returns
are shared between all callers. Use Dispatch.interior on nonfinal rows
of a multi-instruction template. -/
def program (p : Platform) (atPC : Word → Option Instruction) :
    Program (platform p) Instruction Family where
  atPC := atPC
  classify
    | .body (.alu true _ (.pair ..)) _ => .alu64Reg
    | .body (.alu true _ (.accumulator ..)) _ => .alu64Imm
    | .body (.alu false ..) _ => .alu32
    | .body (.slot true ..) _ => .load
    | .body (.slot false ..) _ => .store
    | .body (.branch none _) _ => .jump
    | .body (.branch (some _) _) _ => .branch
    | .call _ => .call
    | .exit => .exit
  lower
    | .body c site => c.bind p site
    | .call d => (direct p d).call
    | .exit => nearReturn p

abbrev RegMap (V : Type) := V → GPR
abbrev MemRel := Word → Word → Prop

/-- Byte relations need not be injective. Every related address must
avoid the write footprint, including aliases of a protected guest byte. -/
theorem mapped {V : Type} (p : Platform) (regs : RegMap V) (mem : MemRel)
    (c : Code) (site : Asm.Site) (a : State) (v : V) (x : Word)
    (ready : (c.bind p site).ready a)
    (reg : c.dst ≠ some (regs v))
    (safe : ∀ y, mem x y → y ∉ Code.writes a.isa c) (y : Word) (hy : mem x y) :
    let b : State := (c.bind p site).run a
    b.isa.regs.get (regs v) = a.isa.regs.get (regs v) ∧
    b.isa.mem.read y = a.isa.mem.read y ∧ b.shadow = false ∧ irqEnabled b = irqEnabled a := by
  rw [(c.bind p site).correct a ready]
  obtain ⟨hr, hm⟩ := c.preserved _ _ _ reg (safe y hy)
  exact ⟨hr, hm, rfl, rfl⟩

end X64
end Solver.Isa.Jit.Continuation
