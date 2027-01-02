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
import Solver.Resource.ContextTyping

/-!
Adapted from https://github.com/eunomia-bpf/ebpfos at
450b71ea0f1f257ed20991217df94e96fea97e05 (MIT License),
formal/Core/Capabilities.lean. An operation uses held authority, and
release can only retain a subset. Sleeping also requires a valid context.
-/

namespace Solver.Resource.Capabilities
open ContextTyping

structure Operation (Token : Type) where
  requires : List Token
  maySleep : Bool

variable {Token : Type} {op : Operation Token} {c : Context} {s u : State}
  {granted kept : List Token} {t : Tree}

def Permitted (op : Operation Token) (c : Context) (s : State) (held : List Token) : Prop :=
  op.requires ⊆ held ∧ (op.maySleep = true → sleepAllowed c s)

instance [DecidableEq Token] (action : Operation Token) (ctx : Context) (x : State)
    (held : List Token) : Decidable (Permitted action ctx x held) := by
  unfold Permitted
  infer_instance

theorem Permitted.mono (h : Permitted op c s kept) (sub : kept ⊆ granted) :
    Permitted op c s granted :=
  ⟨h.1.trans sub, h.2⟩

theorem Permitted.nested {k : Kind} (h : Permitted op (c.nest k) s granted) :
    Permitted op c s granted :=
  ⟨h.1, fun sleep => (sleep_nested.mp (h.2 sleep)).1⟩

theorem Permitted.non_sleeping (h : Permitted op c s granted) (blocked : ¬ sleepAllowed c s) :
    op.maySleep = false :=
  Bool.eq_false_iff.mpr fun sleep => blocked (h.2 sleep)

theorem missing_capability {token : Token} (needed : token ∈ op.requires)
    (missing : token ∉ granted) : ¬ Permitted op c s granted :=
  fun h => missing (h.1 needed)

/-- Erasable evidence over a resource transition. -/
structure CapabilityStep (t : Tree) (op : Operation Token) (c : Context)
    (s u : State) (before after : List Token) : Prop where
  actual : Step t s u
  permitted : Permitted op c s before
  release : after ⊆ before

theorem capability_actual_step (h : CapabilityStep t op c s u granted kept) :
    Step t s u := h.actual

theorem capability_preservation {ceiling : List Token}
    (h : CapabilityStep t op c s u granted kept) (valid : granted ⊆ ceiling) :
    op.requires ⊆ ceiling ∧ kept ⊆ ceiling :=
  ⟨h.permitted.1.trans valid, h.release.trans valid⟩

/-- Local certificates maintain the admission invariants for each participant.
Each attributed transition may drop authority but cannot introduce any.
Consequently a permitted call at any reachable point stays within entry grants. -/
theorem capability_execution {Actor : Type} {sys : ResourceSystem Actor t}
    {held : State → List Token} (cert : ResourceLocalCertificates sys)
    (operation : Actor → State → State → Operation Token) (context : Actor → State → Context)
    (checked : ∀ p x y, sys.live p → sys.invariant p x → sys.behavior p x y →
      CapabilityStep t (operation p x y) (context p x) x y (held x) (held y))
    (accepted : ResourceAccepted sys s) (path : Steps t s u) :
    held u ⊆ held s ∧ ∀ next ctx, Permitted next ctx u (held u) → next.requires ⊆ held s := by
  have sub : held u ⊆ held s := by
    induction path with
    | refl => exact List.Subset.refl _
    | tail prefixPath step ih =>
      obtain ⟨p, live, action⟩ := sys.covers _ _ step
      have valid := resource_composition cert accepted prefixPath
      have h := checked p _ _ live (valid p live) action
      exact h.release.trans ih
  exact ⟨sub, fun _ _ h => h.1.trans sub⟩

end Solver.Resource.Capabilities
