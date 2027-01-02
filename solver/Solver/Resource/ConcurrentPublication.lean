/-
SPDX-License-Identifier: MIT
Adapted from eunomia-bpf/ebpfos@450b71ea formal/Core/ConcurrentFields.lean and ConcurrentPublication.lean
https://github.com/eunomia-bpf/ebpfos/tree/450b71ea0f1f257ed20991217df94e96fea97e05/formal/Core

MIT License

Copyright (c) 2026 Eunomia Labs

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Solver.Core.Step
import Solver.Core.ByteEffects
import Solver.Resource.Shared
import Solver.ThirdParty.Iris

namespace Solver.Resource.ConcurrentPublication
open Solver.Core

/-- Actual writer and full destination footprint, including device writes. -/
def written : Label → Option (OwnershipMode × PhysAddr × Nat)
  | .vis (.memWrite c _ a n ..) | .vis (.atomicRMW c a n ..)
  | .vis (.mmioWrite c _ a n _) => some (.exclusiveCpu c, a, n)
  | .vis (.dmaWrite d _ a n) => some (.deviceWrite d, a, n)
  | _ => none

def authorized (owner : PhysAddr → OwnershipMode) (l : Label) : Bool :=
  match written l with
  | none => true
  | some (who, p, n) =>
    decide (0 < n ∧ p.toNat + n ≤ 2^64) &&
      (List.range n).all fun i => decide (owner (UInt64.ofNat (p.toNat + i)) = who)

theorem field_owned {owner l who p n} (ok : authorized owner l = true)
    (write : written l = some (who, p, n)) {i : Nat} (hi : i < n) :
    owner (UInt64.ofNat (p.toNat + i)) = who := by
  simp only [authorized, write, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact ok.2 i (List.mem_range.mpr hi)

variable {P : Platform}

/-- The binding of physical changes to their issuing events includes
propagation and device steps. An unrelated write frames the protected byte. -/
def Footprint (s : MachineState P) (l : Label) (t : MachineState P) : Prop :=
  ∀ a, t.memory a ≠ s.memory a →
    ∃ who p n, written l = some (who, p, n) ∧ ByteEffects.span p n a

theorem protected_cell_step {s t : MachineState P} {l a}
    (effect : Footprint s l t)
    (away : ∀ who p n, written l = some (who, p, n) → ¬ ByteEffects.span p n a) :
    t.memory a = s.memory a := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨who, p, n, write, hit⟩ := effect a changed
  exact away who p n write hit

/-- Release publication of a one-byte flag protecting a payload byte.
The observable state is physical memory, including propagation steps. -/
def PublicationInv (flag data : PhysAddr) (value : UInt8) (s : MachineState P) : Prop :=
  s.memory flag ≠ 0 → s.memory data = value

/-- A change to the flag must be a release by its owner, with the data
already visible. Interference cannot change the payload after publication. -/
def permits (leader : CpuId) (flag data : PhysAddr) (value : UInt8)
    (s : MachineState P) (l : Label) (t : MachineState P) : Bool :=
  let owns := match written l with
    | none => true
    | some (who, p, n) => decide (ByteEffects.span p n flag → who = .exclusiveCpu leader)
  owns && if t.memory flag = s.memory flag then
    decide (s.memory flag = 0 ∨ t.memory data = s.memory data)
  else
    match l with
    | .vis (.memWrite c .atomic a 1 v .release) =>
      decide (c = leader ∧ a = flag ∧ s.memory flag = 0 ∧ v = 1 ∧
        t.memory flag = 1 ∧ s.memory data = value ∧ t.memory data = s.memory data)
    | _ => false

theorem preservation {leader flag data value} {s t : MachineState P} {l}
    (inv : PublicationInv flag data value s)
    (ok : permits leader flag data value s l t = true) : PublicationInv flag data value t := by
  intro visible
  have ok := (Bool.and_eq_true_iff.mp ok).2
  split at ok
  · rename_i same
    have ready := same ▸ visible
    exact ((of_decide_eq_true ok).resolve_left ready).trans (inv ready)
  · split at ok
    · obtain ⟨_, _, _, _, _, prior, stable⟩ := of_decide_eq_true ok
      exact stable.trans prior
    · contradiction

theorem history {M : MachineSemantics P} {leader flag data value} {s t : MachineState P}
    {trace} (inv : PublicationInv flag data value s)
    (rely : ∀ a l b, M.step a l b → permits leader flag data value a l b = true)
    (path : Solver.Core.Steps M s trace t) : PublicationInv flag data value t :=
  path.invariant_induction (fun a l b h step => preservation h (rely a l b step)) inv

open _root_.Iris
open scoped Solver.Resource.Shared

/-- The exclusive byte fragment advances to the actual post-state value
while every separately owned assertion survives. -/
theorem owned_update {owner l who p n} (ok : authorized owner l = true)
    (write : written l = some (who, p, n)) {i : Nat} (hi : i < n)
    (s t : MachineState P) (R : UPred (Option (Excl Nat))) :
    let a := UInt64.ofNat (p.toNat + i)
    owner a = who ∧
      (UPred.ownM (some (Excl.excl (s.memory a).toNat)) ∗ R ⊢
        |==> (UPred.ownM (some (Excl.excl (t.memory a).toNat)) ∗ R)) := by
  exact ⟨field_owned ok write hi,
    UPred.ownM_update_frame (Update.option _ _ (Update.exclusive (by trivial))) R⟩

end Solver.Resource.ConcurrentPublication
