import Solver.Isa.Refinement

/-! Observable scalar instruction effects. Memory here is the ISA byte view.
Connecting it to physical storage, translations and interference requires
a separate refinement. -/
namespace Solver.Isa.Jit
open Solver.Core

abbrev Word := BitVec 64
abbrev Bytes := List (BitVec 8)
abbrev Memory := Word → BitVec 8

inductive Family where
  | alu64Reg | alu64Imm | alu32 | load | store | branch | jump | call | exit
  deriving DecidableEq, Repr

structure Snapshot (R : Type) where
  pc : Word
  reg : R → Word
  mem : Memory

/-- Ordered byte writes also describe unaligned and wrapping stores. -/
abbrev Writes := List (Word × BitVec 8)

def patch (m : Memory) : Writes → Memory
  | [] => m
  | (a, b) :: rest => patch (fun x => if x = a then b else m x) rest

theorem patch_frame (m : Memory) (ws : Writes) (x : Word)
    (outside : x ∉ ws.map Prod.fst) : patch m ws x = m x := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at outside
    rw [patch, ih _ outside.2, ite_eq_right outside.1]

structure Delta (R : Type) where
  pc : Word
  dst : Option (R × Word) := none
  writes : Writes := []

variable {R V : Type} [DecidableEq R]

def Delta.apply (d : Delta R) (s : Snapshot R) : Snapshot R :=
  ⟨d.pc, fun r => match d.dst with
    | none => s.reg r
    | some (t, v) => if r = t then v else s.reg r, patch s.mem d.writes⟩

abbrev RegMap (V R : Type) := V → R
abbrev MemRel := Word → Word

/-- Project after a write so aliases, including overlapping byte ranges,
are observed at every mapped location. -/
def Snapshot.project (s : Snapshot R) (regs : RegMap V R) (mem : MemRel) : Snapshot V :=
  ⟨s.pc, s.reg ∘ regs, s.mem ∘ mem⟩

theorem Delta.frame (d : Delta R) (s : Snapshot R) (regs : RegMap V R)
    (mem : MemRel) (r : V) (x : Word)
    (hr : d.dst.map Prod.fst ≠ some (regs r)) (hx : mem x ∉ d.writes.map Prod.fst) :
    let t := (d.apply s).project regs mem
    t.reg r = s.reg (regs r) ∧ t.mem x = s.mem (mem x) := by
  refine ⟨?_, patch_frame _ _ _ hx⟩
  cases h : d.dst with
  | none => simp [Snapshot.project, apply, h]
  | some w =>
    have ne : regs r ≠ w.1 := fun e => hr (by simp [h, e])
    simp [Snapshot.project, apply, h, ne]

/-- A decoder checks the entire encoding against a typed instruction.
The dynamic guard includes fetch at the current PC and defined execution. -/
structure Backend (P : Platform) (Op R : Type) [DecidableEq R] where
  family : Op → Family
  check : Op → Bytes → Bool
  ready : Op → Bytes → P.ArchState → Prop
  live : P.ArchState → Prop
  observe : P.ArchState → Snapshot R
  execute : Op → P.ArchState → P.ArchState
  effect : Op → P.ArchState → Delta R
  correct : ∀ op bs s, check op bs = true → ready op bs s → live s →
    live (execute op s) ∧ observe (execute op s) = (effect op s).apply (observe s)

end Solver.Isa.Jit
