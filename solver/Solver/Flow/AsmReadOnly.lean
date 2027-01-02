import Solver.Flow.ReadOnly
import Solver.Isa.ReadTemplate

/-! Commit of an x86 instruction step to system memory, shared by write
exclusion across inline assembly templates. A recognized read template may
occur anywhere in a body; an implementation must bind each such return to
the execution of one of the instructions the template encodes, and
`Isa.ReadTemplate.frame` then shows that the return preserves memory. -/
namespace Solver.EndToEnd.ReadOnly
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware
open Solver.Isa

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}

def Preserves (s t : System p d) : Prop := t.memory = s.memory ∧ t.memorySys = s.memorySys

/-- How one implementation turns the x86 memory before and after an
instruction into a change of system memory: equal x86 memories change nothing. -/
structure Commit (p : Platform) (d : DeviceSpec) where
  apply : X86.Mem → X86.Mem → System p d → System p d
  unchanged : ∀ m s, Preserves s (apply m m s)

def Commit.none : Commit p d := ⟨fun _ _ s => s, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The system memory after `t` is what committing the step of `i` from some x86
state gives on `s`. -/
def Executes (commit : Commit p d) (i : X86.Instr) (s t : System p d) : Prop :=
  ∃ x : X86.Cpu, Preserves (commit.apply x.mem (X86.step i x).mem s) t

/-- Every encoding of a recognized template preserves system memory. -/
theorem Executes.preserves {commit : Commit p d} {k : ReadTemplate.Kind} {i : X86.Instr}
    (encoded : ReadTemplate.Encodes k i) {s t : System p d} (run : Executes commit i s t) :
    Preserves s t := by
  obtain ⟨x, memory, sys⟩ := run
  rw [ReadTemplate.frame encoded] at memory sys
  exact ⟨memory.trans (commit.unchanged x.mem s).1, sys.trans (commit.unchanged x.mem s).2⟩

/-- A sequence of instructions executed in order from `s` to `t`: each step
commits the step of one instruction from the system the previous step
produced. -/
def ExecutesList (commit : Commit p d) : List X86.Instr → System p d → System p d → Prop
  | [], s, t => Preserves s t
  | i :: is, s, t => ∃ u, Executes commit i s u ∧ ExecutesList commit is u t

theorem ExecutesList.preserves {commit : Commit p d}
    {ks : List ReadTemplate.Kind} {is : List X86.Instr} {s t : System p d}
    (encoded : ReadTemplate.EncodesList ks is) (run : ExecutesList commit is s t) :
    Preserves s t := by
  cases ks with
  | nil =>
      cases is with
      | nil => exact run
      | cons _ _ => cases encoded
  | cons k ks =>
      cases is with
      | nil => cases encoded
      | cons i is =>
          obtain ⟨head, tail⟩ := encoded
          obtain ⟨u, step, rest⟩ := run
          have h1 : Preserves s u := step.preserves head
          have h2 : Preserves u t := ExecutesList.preserves tail rest
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end Solver.EndToEnd.ReadOnly
