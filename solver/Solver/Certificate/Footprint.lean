import Solver.Certificate.Reclamation

/-! Bind logical retirement and physical isolation to the same byte range.
Offsets and sizes are inputs recovered separately from layout and call data. -/
namespace Solver.Machine.Transaction
open Solver.Core Solver.EndToEnd

structure Field where
  offset : Nat
  width : Nat

structure Extent where
  allocated : Nat
  released : Nat
  fields : List Field

namespace Extent

def checkLayout (e : Extent) : Bool :=
  e.allocated != 0 && e.allocated == e.released && !e.fields.isEmpty &&
    e.fields.all fun f => f.width != 0 && f.offset + f.width <= e.allocated

def bytes (e : Extent) (start : PhysAddr) : Region :=
  fun a => decide (start.toNat ≤ a.toNat ∧ a.toNat < start.toNat + e.released)

/-- A contiguous physical allocation cannot straddle the address limit.
Individual accesses are checked byte by byte, including wrapping accesses. -/
def fits (e : Extent) (start : PhysAddr) : Prop :=
  start.toNat + e.allocated ≤ UInt64.size

variable {P : Platform} (e : Extent) (start : PhysAddr)

def allocation (freed : MachineState P → Prop) : Allocation P where
  reclaimed := freed
  overlaps addr width := ¬ DMA.DisjointBytes (e.bytes start) addr width

theorem field_byte (checked : e.checkLayout = true) (bound : e.fits start)
    (f : Field) (member : f ∈ e.fields) (i : Nat) (inside : i < f.width) :
    e.bytes start (start.toNat + f.offset + i).toUInt64 = true := by
  simp [checkLayout] at checked
  have hw := checked.2 f member
  unfold fits at bound
  have limit : start.toNat + f.offset + i < UInt64.size := by omega
  have exactAddr : (start.toNat + f.offset + i).toUInt64.toNat = start.toNat + f.offset + i :=
    Nat.mod_eq_of_lt limit
  simp only [bytes, decide_eq_true_eq, exactAddr]
  omega

variable (M : MachineSemantics P) (init : MachineState P) (read : MachineState P → State)
  (p : Program) (freed : MachineState P → Prop)

def singleByte (addr : PhysAddr) : Allocation P where
  reclaimed := freed
  overlaps pa width := ∃ j, j < width ∧ (pa.toNat + j).toUInt64 = addr

def fieldsSafe : Prop :=
    ∀ s, Reachable M init s → freed s → ∀ tr t, Steps M s tr t →
      ∀ l ∈ tr, ∀ f ∈ e.fields, ∀ i, i < f.width →
        ¬ touches (singleByte freed (start.toNat + f.offset + i).toUInt64) l

/-- On every suffix after reclaim, even accesses starting outside a field
must miss all its bytes. This includes atomic operations in either context. -/
theorem retired_fields (checked : e.checkLayout = true) (bound : e.fits start)
    (sat : ContractSatisfied M init (retirement M init (e.allocation start freed))) :
    e.fieldsSafe start M init freed := by
  intro s hr hf tr t path l mem f member i inside hit
  apply (sat.reachPost s hr hf tr t path).2 l mem
  have lift (pa : PhysAddr) (width : Nat)
      (h : (singleByte freed (start.toNat + f.offset + i).toUInt64).overlaps pa width) :
      (e.allocation start freed).overlaps pa width := by
    obtain ⟨j, hj, eq⟩ := h
    intro disjoint
    have miss := disjoint j hj
    rw [eq, e.field_byte start checked bound f member i inside] at miss
    contradiction
  cases l with
  | tau => contradiction
  | vis ev => cases ev <;> first | exact lift _ _ hit | contradiction

/-- Projected software and allocation accounting may rely on independent
premises. The device remains a separate obligation after both refinements. -/
theorem release {base : Platform} {d : DeviceSpec} {n : Nat}
    (before : MachineState P → DMA.State base d) (ok : check p n = true)
    (checked : e.checkLayout = true) (bound : e.fits start)
    {left right : List Assumption}
    (accounted : AllAssumptionsHold left → ContractSatisfied M init
      (tracking read (e.allocation start freed) before (e.bytes start)))
    (implemented : AllAssumptionsHold right → ContractSatisfied M init
      (software M read p (e.allocation start freed)))
    (h : AllAssumptionsHold (left ++ (right ++
      [hardware M init read p (e.allocation start freed)]))) :
    e.fieldsSafe start M init freed ∧ noAccessAfterFree M init (e.allocation start freed) ∧
      ∀ s, Reachable M init s → freed s → physicalRelease (before s) (e.bytes start) := by
  apply dischargePairWith (first := "allocation accounting") (second := "projected software effects")
    _ accounted implemented h
  intro ledger
  exact ⟨e.retired_fields start M init freed checked bound
    (retirement_satisfied M init read p _ ok ledger.2),
    reclaim_sound M init read p _ before (e.bytes start) ok ledger⟩

theorem projected (b : Binding) (regs : Registers) (prog : Program) {n : Nat}
    (ok : check prog n = true) :
    ContractSatisfied (execution b regs prog) (encode (initial prog))
      (retirement (execution b regs prog) (encode (initial prog))
        (e.allocation b.pa (region b).reclaimed)) :=
  retirement_refined _ _ (decode b) prog _ (deps := []) ok
    (fun _ => implementationFor b regs prog _) ⟨deviceSpecFor b regs prog _, trivial⟩

/-- A completion starting at the allocation base hits its first byte,
independently of the width of the completion store. -/
theorem lateWrite (b : Binding) (regs : Registers) (prog : Program) {n : Nat}
    (checked : e.checkLayout = true)
    (found : possible prog (fun s => s.freed && s.bus == .outstanding)
      n (initial prog) = true) :
    ¬ noAccessAfterFree (execution b regs prog) (encode (initial prog))
      (e.allocation b.pa (region b).reclaimed) := by
  apply lateWriteFor b regs prog (e.allocation b.pa (region b).reclaimed).overlaps _ found
  intro away
  have miss := away 0 b.positive
  simp [checkLayout] at checked
  simp [bytes] at miss
  omega

end Extent
end Solver.Machine.Transaction
