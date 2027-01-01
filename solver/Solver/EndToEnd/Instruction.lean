import Solver.EndToEnd.Transport
import Solver.Isa.Refinement

/-! A family of canonical instruction effects on one execution. The dispatcher
identifies a CPU and a complete assembly key on each selected transition.
Interrupts, devices and instructions outside the family may change state
between any two selections. -/
namespace Solver.EndToEnd.Instruction
open Solver.Core EnvSpec _root_.X86

abbrev Data := Regs × Mem × Val × Bool

def observe (s : Cpu) : Data := (s.regs, s.mem, s.rip, s.stopped)

structure Entry where
  op : Instr
  effect : Cpu → Data

abbrev Table := Asm.Key → Option Entry

variable {p : Platform}
abbrev Target (p : Platform) := Machine.Arch.X86.platform p
abbrev Dispatch (p : Platform) :=
  MachineState (Target p) → Label → MachineState (Target p) → Option (CpuId × Asm.Key)

variable (M : MachineSemantics (Target p)) (init : MachineState (Target p))
  (dispatch : Dispatch p) (table : Table)

/-- Byte decoding, operand allocation, choice of sites and correspondence
to the sequential machine rule remain a premise. It mentions no effect. -/
def residual : List Assumption :=
  [⟨"dispatch and sequential instruction binding", .binaryBinding,
    ∀ s l t, M.step s l t → ∀ i k e, dispatch s l t = some (i, k) → table k = some e →
      Solver.Isa.x86Rule (p := p) k.site (X86.step e.op) i (s.cpus i) l (t.cpus i)⟩]

/-- The result may stop. Preserve that observation and the compiler marker
without interpreting a memory clobber as a hardware fence. -/
def specification : MachineSemantics (Target p) where
  step s l t := ∀ i k e, dispatch s l t = some (i, k) → table k = some e →
    let a : Machine.Arch.X86.State := (s.cpus i).arch
    let b : Machine.Arch.X86.State := (t.cpus i).arch
    l = Solver.Isa.marker k.site i ∧ observe b.isa = e.effect a.isa ∧ b.shadow = false

def contract : Contract (Target p) where
  pre _ := True
  post s := Reachable (specification dispatch table) init s
  rely _ _ := True
  guarantee s t := ∀ l, M.step s l t → (specification dispatch table).step s l t
  traceSafe tr := ∃ t, Steps (specification dispatch table) init tr t

def Verified (table : Table) : Prop :=
  ∀ {p : Platform} (M : MachineSemantics (Target p)) (init : MachineState (Target p))
    (dispatch : Dispatch p), AllAssumptionsHold (residual M dispatch table) →
      ContractSatisfied M init (contract M init dispatch table)

def Checked (e : Entry) : Prop :=
  ∀ s : Cpu, let u := {s with ms := none}
    observe (X86.step e.op u) = e.effect u

theorem verified (checked : ∀ k e, table k = some e → Checked e) : Verified table := by
  intro p M init dispatch ledger
  have projection : PreservesSteps id M (specification dispatch table) := by
    intro s l t step i k e selected found
    obtain ⟨live, label, cpu⟩ := ledger.1 s l t step i k e selected found
    let a : Machine.Arch.X86.State := (s.cpus i).arch
    have run : {a.isa with ms := none} = a.isa := by
      have ok : a.isa.ms = none := by simpa [a, Cpu.stopped] using live
      rw [← ok]
    have law := checked k e found a.isa
    dsimp only at law
    rw [run] at law
    dsimp only [id]
    rw [cpu]
    exact ⟨label, law, rfl⟩
  exact ⟨trivial, fun _ _ _ _ _ _ step => projection step,
    fun _ hr => projection.reaches hr, fun _ s path => ⟨s, projection.trace path⟩⟩

/-- A single proof can cover all occurrences of a canonical instruction.
The selection predicate does not erase the individual keys or clobbers. -/
def occurrences (matchesKey : Asm.Key → Bool) (e : Entry) : Table :=
  fun k => if matchesKey k then some e else none

theorem replay {e : Entry} (checked : Checked e) (matchesKey : Asm.Key → Bool) :
    Verified (occurrences matchesKey e) := by
  apply verified
  intro k other found
  simp only [occurrences] at found
  split at found
  · exact Option.some.inj found ▸ checked
  · contradiction

/-- Replace just this occurrence contract. The dispatch and byte binding
remain a premise alongside the caller's other obligations. -/
theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : Verified table)
    (caller : AllAssumptionsHold (requiresContract M init name
      (contract M init dispatch table) :: rest) → goal) :
    AllAssumptionsHold (residual M dispatch table ++ rest) → goal :=
  dischargeWith caller (proof M init dispatch)

end Solver.EndToEnd.Instruction
