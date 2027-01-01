import Solver.EndToEnd.PostedBudgetPair

/-! Recover two serial posted streams from a capture with no boundary marker. -/
namespace Solver.EndToEnd.PostedBudget
open Solver.Core Solver.Machine PolledOutput

/-- A port label has no device id. MMIO can distinguish devices even on one CPU. -/
def selects (i : CpuId) (d : DeviceId) : Label → Bool
  | .vis (.portIn j ..) | .vis (.portOut j ..) => j == i
  | .vis (.mmioRead j k ..) | .vis (.mmioWrite j k ..) => j == i && k == d
  | _ => false

variable (c : Config) (i j : CpuId) (a b : DeviceId)

/-- The two endpoints share the same register configuration. -/
def separable : Bool :=
  a != b && (i != j || decide (c.space = .mmio))

/-- Replay each visible projection, then check both possible serial placements
of requests and completions against the entire input. Silent labels cannot be
routed by CPU or device. -/
def replayPair (xs ys : List UInt8) (tr : Trace) : Option (List UInt8 × List UInt8) :=
  let l := tr.filter (selects i a)
  let r := tr.filter (selects j b)
  let first := schedule c i a true l
  let second := schedule c j b true r
  if separable c i j a b ∧ (first ++ second = tr ∨ second ++ first = tr) then
    (replay c i a xs l).bind fun u => (replay c j b ys r).map (Prod.mk u)
  else none

private theorem project (vs bs : List UInt8) (keep : Bool)
    (read : ∀ v, selects i a (.vis ((poll c v).event j b)) = keep)
    (write : ∀ x, selects i a (.vis ((send c x).event j b)) = keep) :
    (schedule c j b true (trace c j b vs bs)).filter (selects i a) =
      if keep then trace c j b vs bs else [] := by
  have silent : selects i a .tau = false := rfl
  induction vs generalizing bs with
  | nil => simp [trace, schedule]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace, schedule]
    | cons x bs =>
      cases h : c.ready v <;> cases keep <;>
        simp [trace, schedule, h, output_poll, output_send, read, write, silent] at ih ⊢ <;>
        apply ih

private theorem own (vs bs : List UInt8) :
    (schedule c i a true (trace c i a vs bs)).filter (selects i a) = trace c i a vs bs := by
  apply project c i i a a vs bs true <;> intro x <;>
    rcases c with ⟨_ | _, _⟩ <;> simp [selects, poll, send, Bus.Access.event, Config.space]

private theorem other (sep : separable c i j a b = true) (vs bs : List UInt8) :
    (schedule c j b true (trace c j b vs bs)).filter (selects i a) = [] := by
  apply project c i j a b vs bs false <;> intro x <;>
    rcases c with ⟨_ | _, _⟩ <;>
    simp [separable, Config.space, selects, poll, send, Bus.Access.event] at sep ⊢ <;>
    grind

/-- Both orders recover the same consumed samples. An unused tail after the
last payload byte cannot be recovered from a capture. -/
theorem replayPair_generated (sep : separable c i j a b = true) (xs ys us vs : List UInt8) :
    let l := schedule c i a true (trace c i a us xs)
    let r := schedule c j b true (trace c j b vs ys)
    ∃ u v, u <+: us ∧ v <+: vs ∧
      replayPair c i j a b xs ys (l ++ r) = some (u, v) ∧
      replayPair c i j a b xs ys (r ++ l) = some (u, v) := by
  intro l r
  have rev : separable c j i b a = true := by
    simp [separable] at sep ⊢
    grind
  obtain ⟨u, left, pu⟩ := replay_generated c i a us xs
  obtain ⟨v, right, pv⟩ := replay_generated c j b vs ys
  refine ⟨u, v, pu, pv, ?_⟩
  simp [l, r, replayPair, sep, List.filter_append, own, other c i j a b sep,
    other c j i b a rev, left, right]

/-- Recovered samples regenerate the input exactly, including silent steps. -/
theorem replayPair_sound {xs ys u v : List UInt8} {tr : Trace}
    (ok : replayPair c i j a b xs ys tr = some (u, v)) :
    let l := schedule c i a true (trace c i a u xs)
    let r := schedule c j b true (trace c j b v ys)
    separable c i j a b = true ∧ (l ++ r = tr ∨ r ++ l = tr) := by
  simp only [replayPair] at ok
  split at ok
  · rename_i h
    cases hl : replay c i a xs (tr.filter (selects i a)) <;>
      cases hr : replay c j b ys (tr.filter (selects j b)) <;> simp [hl, hr] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp only [replay_sound c i a hl, replay_sound c j b hr]
    exact h
  · contradiction

/-- The captured labels themselves admit a DMA execution. Both serial orders
lead to the same register banks, leaving memory and all queues unchanged. -/
theorem replayPair_execute {p : Platform} (valid : c.valid = true)
    {xs ys u v : List UInt8} {tr : Trace}
    (ok : replayPair c i j a b xs ys tr = some (u, v))
    (s : DMA.State p (c.registerBank true).spec) (first : s.bus a = []) (second : s.bus b = []) :
    let t := finish c b ys [v] (finish c a xs [u] s)
    Steps (DMA.machine p (c.registerBank true).spec) s tr t ∧
    t.memory = s.memory ∧ t.bus = s.bus ∧
    (∀ k, k ≠ a → k ≠ b → t.devices k = s.devices k) ∧
    t.devices a = (xs.take (u.countP c.ready)).foldl (applyByte c) (s.devices a) ∧
    t.devices b = (ys.take (v.countP c.ready)).foldl (applyByte c) (s.devices b) := by
  obtain ⟨sep, order⟩ := replayPair_sound c i j a b ok
  simp [separable] at sep
  have runs := execute_pair c xs ys [u] [v] s valid i j sep.1 first second
  simp only [flatten, List.flatten_cons, List.flatten_nil, List.append_nil] at runs
  exact ⟨order.elim (fun eq => eq ▸ runs.1) (fun eq => eq ▸ runs.2.1), runs.2.2⟩

end Solver.EndToEnd.PostedBudget
