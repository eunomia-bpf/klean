/-
SPDX-License-Identifier: MIT
Adapted from eunomia-bpf/ebpfos@450b71ea formal/Core/DerivedContext.lean and DerivedResources.lean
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
import Solver.Resource.Transformer
import Solver.Resource.ContextTyping

namespace Solver.Resource.DerivedContext
open Solver.Core

variable {P : Platform} {M : MachineSemantics P}

/-- Root coverage and propagation over ordinary calls suffice even for
recursive paths. Context is a projection of the concrete state. -/
theorem derived_contexts_cover_calls {init : MachineState P}
    (context : MachineState P → Bool) (root : context init = true)
    (propagate : ∀ s l t, M.step s l t → context s = true → context t = true)
    {s} (path : Reachable M init s) : context s = true :=
  Reachable.invariant_induction (Inv := fun x => context x = true) root
    (fun a l b h step => propagate a l b step h) s path

open ContextTyping

/-- Along nested calls, even an unbounded recursive path cannot erase a
root restriction. The preemption counter is the existing resource state. -/
theorem recursive_calls_preserve_context {init : MachineState P}
    (ctx : MachineState P → Context) (depth : MachineState P → State)
    (entry : ¬ sleepAllowed (ctx init) (depth init))
    (inherits : ∀ s l t, M.step s l t →
      (∃ k, ctx t = (ctx s).nest k) ∧ depth t = depth s)
    {s} (path : Reachable M init s) : ¬ sleepAllowed (ctx s) (depth s) := by
  apply of_decide_eq_true
  refine derived_contexts_cover_calls (fun a => decide (¬ sleepAllowed (ctx a) (depth a)))
    (decide_eq_true entry) ?_ path
  intro a l b step denied
  obtain ⟨⟨k, nested⟩, same⟩ := inherits a l b step
  rw [nested, same]
  exact decide_eq_true fun allowed => of_decide_eq_true denied (sleep_nested.mp allowed).1

end Solver.Resource.DerivedContext

namespace Solver.Resource.DerivedResources
open Solver.Core

/-- Both holder and physical resource identify the token. -/
abbrev Key := CpuId × PhysAddr
abbrev Held := List Key
abbrev Action := Label → Option (Key × Bool)

/-- Check the existing resource transformer on the selected token. The
additional exclusivity check forbids two holders of one physical lock. -/
def transfer (action : Action) (held : Held) (l : Label) : Option Held := do
  let some (key, acquire) := action l | return held
  let n := if key ∈ held then 1 else 0
  let count ← run n [acquire]
  if acquire then
    guard (count == 1 && !held.any (fun k => k.2 == key.2))
    return key :: held
  else
    guard (count == 0)
    return held.erase key

theorem release_owned {action : Action} {held next : Held} {l : Label} {key : Key}
    (release : action l = some (key, false)) (ok : transfer action held l = some next) :
    key ∈ held ∧ next = held.erase key := by
  by_cases h : key ∈ held <;> simp [transfer, release, h, run, guard] at ok
  exact ⟨h, ok.symm⟩

/-- Resource facts at joins must agree on every incoming edge, including
back edges. Replay uses the concrete labels, without a path bound. -/
theorem reached_state {P : Platform} {M : MachineSemantics P} (action : Action)
    (before : MachineState P → Held)
    (edge : ∀ s l t, M.step s l t → transfer action (before s) l = some (before t))
    {s t trace} (path : Solver.Core.Steps M s trace t) :
    trace.foldlM (transfer action) (before s) = some (before t) := by
  induction path with
  | refl => rfl
  | step step _ ih => simp [List.foldlM_cons, edge _ _ _ step, ih]

def blockingUnion (sites : List Held) (token : Key) : Bool :=
  sites.any fun held => held.contains token

theorem blocking_union_permissions (sites : List Held) (blocked : Key → Bool) :
    (∀ token, blockingUnion sites token = true → blocked token = false) ↔
    (∀ held ∈ sites, ∀ token ∈ held, blocked token = false) := by
  simp only [blockingUnion, List.any_eq_true, List.contains_iff_mem]
  exact ⟨fun h held mem token owns => h token ⟨held, mem, owns⟩,
    fun h token ⟨held, mem, owns⟩ => h held mem token owns⟩

end Solver.Resource.DerivedResources
