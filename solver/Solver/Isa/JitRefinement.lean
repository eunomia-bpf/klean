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

/-! Carry the original code image and any protected register or data
locations across a whole dispatch trace. This removes repeated fetch
obligations only for instructions with a proved frame. A store through an
alias needs the same disjointness proof as a direct store. -/
namespace Solver.Isa.Jit.Image
open Solver.Core Dispatch

variable {P : Platform} {Key Cell : Type}

structure Layout (P : Platform) (Key Cell : Type) where
  pc : P.ArchState → BitVec 64
  read : P.ArchState → Key → Cell

/-- The footprint may include instruction bytes, live registers and
data bytes. An absent key imposes no constraint. -/
abbrev Image (Key Cell : Type) := Key → Option Cell

def Bound (layout : Layout P Key Cell) (im : Image Key Cell) (a : P.ArchState) : Prop :=
  ∀ k v, im k = some v → layout.read a k = v

structure Row (P : Platform) (Key Cell : Type) where
  entry : Entry P
  requires : Key → Cell → Prop
  writes : P.ArchState → Key → Prop

abbrev Table (P : Platform) (Key Cell : Type) := BitVec 64 → Option (Row P Key Cell)

variable (layout : Layout P Key Cell) (im : Image Key Cell) (table : Table P Key Cell)

/-- Static image coverage, an effect frame, and exclusion of writes to
the protected image. The last obligation may depend on the current PC
and mapped operand values. -/
structure Valid : Prop where
  covers : ∀ pc row, table pc = some row → ∀ k v, row.requires k v → im k = some v
  frame : ∀ pc row, table pc = some row → ∀ i c l d, row.entry.effect i c l d →
    ∀ k, ¬row.writes c.arch k → layout.read d.arch k = layout.read c.arch k
  separate : ∀ i c l d row, table (layout.pc c.arch) = some row →
    Bound layout im c.arch → row.entry.effect i c l d →
    ∀ k v, im k = some v → ¬row.writes c.arch k

def issued : CpuRule P := fun i c l d =>
  ∃ row, table (layout.pc c.arch) = some row ∧ row.entry.actual i c l d

def fetched : CpuRule P := fun i c l d =>
  ∃ row, table (layout.pc c.arch) = some row ∧
    (∀ k v, row.requires k v → layout.read c.arch k = v) ∧ row.entry.effect i c l d

def Holds (s : MachineState P) : Prop := ∀ i, Bound layout im (s.cpus i).arch

theorem preserve (valid : Valid layout im table) {s t : MachineState P} {l : Label}
    (start : Holds layout im s) (h : (CpuRule.machine (issued layout table)).step s l t) :
    (CpuRule.machine (fetched layout table)).step s l t ∧ Holds layout im t := by
  obtain ⟨i, d, ⟨row, found, step⟩, rfl⟩ := h
  have he := row.entry.sound i _ _ _ step
  refine ⟨⟨i, d, ⟨row, found, fun k v req =>
    start i k v (valid.covers _ _ found k v req), he⟩, rfl⟩, ?_⟩
  intro j
  by_cases eq : j = i
  · subst j
    simp only [replaceCpu, ite_true]
    intro k v mem
    rw [valid.frame _ _ found _ _ _ _ he k (valid.separate _ _ _ _ _ found (start i) he k v mem)]
    exact start i k v mem
  · simpa only [replaceCpu, ite_eq_right eq] using start j

/-- All labels, including compiler barriers, survive. Interference may
change unprotected locations but must maintain the selected image. -/
def simulation (valid : Valid layout im table) (env : MachineSemantics P)
    (stable : ∀ s l t, Holds layout im s → env.step s l t → Holds layout im t) :
    ForwardSim (CpuRule.interleave (issued layout table) env)
      (CpuRule.interleave (fetched layout table) env) some where
  rel s t := s = t ∧ Holds layout im s
  sim := by
    rintro s l t _ ⟨rfl, start⟩ (issue | other)
    · obtain ⟨step, next⟩ := preserve layout im table valid start issue
      exact ⟨t, Steps.single (M := CpuRule.interleave _ env) (l := l) (.inl step), rfl, next⟩
    · exact ⟨t, Steps.single (M := CpuRule.interleave _ env) (l := l) (.inr other),
        rfl, stable _ _ _ start other⟩

theorem replay (valid : Valid layout im table) {s t : MachineState P} {tr : Trace}
    (start : Holds layout im s) (run : Steps (CpuRule.machine (issued layout table)) s tr t) :
    Steps (CpuRule.machine (fetched layout table)) s tr t ∧ Holds layout im t := by
  induction run with
  | refl => exact ⟨.refl _, start⟩
  | step h _ ih =>
    obtain ⟨step, next⟩ := preserve layout im table valid start h
    obtain ⟨path, done⟩ := ih next
    exact ⟨.step step path, done⟩

/-- Project a protected subset through a register allocation and address
mapping. The maps need not be injective. Every alias must agree with the
same initial cell. -/
theorem mapped {V A : Type} (regs : V → Key) (mem : A → Key)
    (valid : Valid layout im table) {s t : MachineState P} {tr : Trace}
    (start : Holds layout im s) (run : Steps (CpuRule.machine (issued layout table)) s tr t)
    (i : CpuId) (r : V) (x : A) (hr : im (regs r) ≠ none) (hx : im (mem x) ≠ none) :
    let read := fun (z : MachineState P) => layout.read (z.cpus i).arch
    read t (regs r) = read s (regs r) ∧ read t (mem x) = read s (mem x) := by
  have done := (replay layout im table valid start run).2
  have same (k : Key) (h : im k ≠ none) :
      layout.read (t.cpus i).arch k = layout.read (s.cpus i).arch k := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
    exact (done i k v hv).trans (start i k v hv).symm
  exact ⟨same _ hr, same _ hx⟩

/-- A checked family supplies a whole-state update. Frame obligations
are then stated over the update alone, without invoking the interpreter. -/
structure Update (P : Platform) (Key Cell : Type) where
  entry : Entry P
  requires : BitVec 64 → Key → Cell → Prop
  next : P.ArchState → P.ArchState
  exactEffect : ∀ i c l d, entry.effect i c l d → d.arch = next c.arch

def Update.row (pc : BitVec 64) (u : Update P Key Cell) : Row P Key Cell where
  entry := u.entry
  requires := u.requires pc
  writes a k := layout.read (u.next a) k ≠ layout.read a k

def compile (program : BitVec 64 → Option (Update P Key Cell)) : Table P Key Cell :=
  fun pc => (program pc).map (Update.row layout pc)

theorem validate (program : BitVec 64 → Option (Update P Key Cell))
    (covers : ∀ pc u, program pc = some u → ∀ k v, u.requires pc k v → im k = some v)
    (frame : ∀ a u, program (layout.pc a) = some u → Bound layout im a →
      ∀ k v, im k = some v → layout.read (u.next a) k = layout.read a k) :
    Valid layout im (compile layout program) := by
  constructor
  · intro pc e found
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp found
    exact covers pc u hu
  · intro pc e found i c l d step k outside
    obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [u.exactEffect i c l d step]
    exact Classical.byContradiction outside
  · intro i c l d e found bound _ k v h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp found
    exact fun ne => ne (frame c.arch u hu bound k v h)

open Klean.Isa.IsaDischarge EnvSpec

abbrev XKey := Sum X86.GPR X86.Val

def x86Layout (p : Platform) : Layout (Machine.Arch.X86.platform p) XKey X86.Val where
  pc a := a.isa.rip
  read a
    | .inl r => a.isa.regs.get r
    | .inr x => (a.isa.mem.read x).setWidth 64

def byteRange (pc : X86.Val) (bs : List (BitVec 8)) (key : XKey) (v : X86.Val) : Prop :=
  ∃ n : Fin bs.length, key = .inr (pc + BitVec.ofNat 64 n.val) ∧ v = (bs.get n).setWidth 64

/-- The caller supplies the x86 decoder and proves the instruction
boundary. Allocation, translation and decoder fidelity remain explicit. -/
def x86Update {p : Platform} (decode : List (BitVec 8) → Option X86.Instr)
    (bs : List (BitVec 8)) (site : Asm.Site) {op : X86.Instr} {f}
    (_decoded : decode bs = some op) (_length : op.len = bs.length ∧ 0 < op.len ∧ op.len ≤ 15)
    (checked : x86 [op] f) : Update (Machine.Arch.X86.platform p) XKey X86.Val where
  entry := x86Entry site checked
  requires pc := byteRange pc bs
  next a := Machine.Arch.X86.retire a (f a.isa)
  exactEffect := by rintro i c l _ ⟨_, _, rfl⟩; rfl

/-- AArch64 instruction fetch and data reads have independent stores. -/
inductive ArmKey where
  | reg (r : BitVec 5)
  | data (x : BitVec 64)
  | code (pc : BitVec 64)

def armLayout (p : Platform) :
    Layout (Machine.Arch.Arm.platform p) ArmKey (Option (BitVec 64)) where
  pc a := read_pc a.isa
  read a
    | .reg r => some (read_gpr 64 r a.isa)
    | .data x => some ((read_mem x a.isa).setWidth 64)
    | .code pc => (fetch_inst pc a.isa).map (BitVec.setWidth 64)

def armUpdate {p : Platform} (site : Asm.Site)
    (a b c d : BitVec 8) {f} (checked : arm64 (d ++ c ++ b ++ a) f) :
    Update (Machine.Arch.Arm.platform p) ArmKey (Option (BitVec 64)) where
  entry := armEntry site checked
  requires pc k v := k = .code pc ∧ v = some ((d ++ c ++ b ++ a).setWidth 64)
  next s := { s with isa := f s.isa }
  exactEffect := by rintro i c l _ ⟨_, _, _, rfl⟩; rfl

end Solver.Isa.Jit.Image
