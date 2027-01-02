/-
SPDX-License-Identifier: MIT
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
import Solver.Core.Contract
import Solver.Core.Separation

/-!
Adapted from https://github.com/eunomia-bpf/ebpfos at
450b71ea0f1f257ed20991217df94e96fea97e05 (MIT License),
formal/Core/CallerContracts.lean. Typed calls carry a physical write set.
A body proof is conditional on entry. It makes no termination claim.
-/

namespace Solver.Core.CallerContracts
open ByteEffects Separation

variable {P : Platform} {A B C : Type}

/-- The final argument records writes, including stores of unchanged values. -/
abbrev Body (P : Platform) (A B : Type) :=
  A → MachineState P → B → MachineState P → Region → Prop

structure Spec (P : Platform) (A B : Type) where
  pre : A → MachineState P → Prop
  post : A → MachineState P → B → MachineState P → Prop
  frame : MachineState P → MachineState P → Prop
  writes : Region

structure Ensures (c : Spec P A B) (a : A) (s : MachineState P) (b : B)
    (u : MachineState P) (used : Region) : Prop where
  post : c.post a s b u
  frame : c.frame s u
  authority : Within used c.writes
  effect : WritesWithin used s.memory u.memory

def Implements (body : Body P A B) (c : Spec P A B) : Prop :=
  ∀ a s b u used, c.pre a s → body a s b u used → Ensures c a s b u used

def CallerMeets (invokes : A → MachineState P → Prop) (c : Spec P A B) : Prop :=
  ∀ a s, invokes a s → c.pre a s

variable {f : Body P A B} {g : Body P B C} {c : Spec P A B} {d : Spec P B C}
  {a : A} {b : B} {s u : MachineState P} {used : Region}

theorem call_rule {invokes : A → MachineState P → Prop}
    (checkedBody : Implements f c) (caller : CallerMeets invokes c)
    (invoked : invokes a s) (actual : f a s b u used) : Ensures c a s b u used :=
  checkedBody a s b u used (caller a s invoked) actual

theorem Ensures.preserve {visible : Region} (h : Ensures c a s b u used)
    (separate : Disjoint c.writes visible) : Agree visible u.memory s.memory :=
  frame_preserve separate (h.effect.mono h.authority)

def seq (first : Body P A B) (second : Body P B C) : Body P A C :=
  fun arg x result z touched => ∃ mid y left right,
    first arg x mid y left ∧ second mid y result z right ∧ touched = union left right

def Spec.seq (first : Spec P A B) (second : Spec P B C) : Spec P A C where
  pre := first.pre
  post arg x result z := ∃ mid y, first.post arg x mid y ∧ second.post mid y result z
  frame x z := ∃ y, first.frame x y ∧ second.frame y z
  writes := union first.writes second.writes

theorem Implements.seq (left : Implements f c) (right : Implements g d)
    (link : ∀ arg x mid y, c.post arg x mid y → d.pre mid y) :
    Implements (seq f g) (c.seq d) := by
  rintro arg x result z _ entry ⟨mid, y, l, r, h₁, h₂, rfl⟩
  have one := left arg x mid y l entry h₁
  have two := right mid y result z r (link _ _ _ _ one.post) h₂
  exact ⟨⟨mid, y, one.post, two.post⟩, ⟨y, one.frame, two.frame⟩,
    fun p hp => Or.imp (one.authority p) (two.authority p) hp, one.effect.seq two.effect⟩

/-- A trace contract exposes an arbitrary preserved projection to the caller. -/
def traceSpec {α : Type} (k : Contract P) (observe : MachineState P → α)
    (allowed : Region) : Spec P Unit Trace where
  pre _ := k.pre
  post _ _ tr y := k.post y ∧ k.traceSafe tr
  frame x y := observe y = observe x
  writes := allowed

/-- The implementation supplies its actual footprint. A step guarantee must
cover every memory change, even those made during internal transitions. -/
theorem of_contract {M : MachineSemantics P} {k : Contract P} {α : Type}
    {observe : MachineState P → α} {allowed : Region} {body : Body P Unit Trace}
    (checked : ∀ x, k.pre x → ContractSatisfied M x k)
    (preserved : ∀ x y, k.guarantee x y → observe y = observe x)
    (realize : ∀ arg x tr y writes, body arg x tr y writes →
      Steps M x tr y ∧ Within writes allowed ∧
      (∀ i l j, l ∈ tr → Reachable M x i → M.step i l j → WritesWithin writes i.memory j.memory)) :
    Implements body (traceSpec k observe allowed) := by
  intro arg x tr y writes entry actual
  obtain ⟨path, auth, bounded⟩ := realize _ _ _ _ _ actual
  have sat := checked x entry
  refine ⟨⟨sat.reachPost _ ⟨_, path⟩, sat.traceOk _ _ path⟩, ?_, auth,
    protected_history path bounded⟩
  have inv := Steps.invariant_induction (Inv := fun i => Reachable M x i ∧ observe i = observe x)
    (fun i l j h step => ⟨h.1.step step, (preserved i j (sat.stepGuar i l j h.1 step)).trans h.2⟩)
    path ⟨.refl _, rfl⟩
  exact inv.2

end Solver.Core.CallerContracts
