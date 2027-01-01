import Solver.Flow
import Solver.Core.View

/-!
# Flow sound projection into `Solver.Core.View`

A Flow certificate (`checkInvE`) proves block invariance on the extracted CFG.
This module connects it to the authoritative machine semantics once: any local
projection of `MachineState` that either stutters or advances by one certified
CFG block step lifts the local invariant to every reachable machine state via
`Solver.Core.View.frameLift_sound`.
-/

namespace Klean.Flow

open Solver.Core

/-- Local state: the block and the held resource identities before its actions. -/
structure Loc where
  block : Nat
  held : List String
  deriving Repr, DecidableEq

/-- One certified block transition: the source invariant holds, an edge exists,
and the block's projected action effect produces the destination held state. -/
inductive FlowStep (cfg : Cfg) (inv : Inv) : Loc → Label → Loc → Prop where
  | next {b b' : Nat} {held dstHeld : List String} {l : Label}
      (hinv : invAt inv b = some held)
      (hedge : (b, b') ∈ cfg.edges)
      (heff : blockEffect held (actionsAt cfg b) = some dstHeld) :
      FlowStep cfg inv ⟨b, held⟩ l ⟨b', dstHeld⟩

/-- Certified local state: inside the graph, at its invariant held state,
guard-safe, and an exit block yields the postcondition. -/
def Certified (cfg : Cfg) (inv : Inv) (hE : List String) (l : Loc) : Prop :=
  l.block < cfg.n ∧
  invAt inv l.block = some l.held ∧
  excludesList l.held (actionsAt cfg l.block) = true ∧
  (isExit cfg l.block = true →
    blockEffect l.held (actionsAt cfg l.block) = some hE)

theorem certified_entry (cfg : Cfg) (inv : Inv) (h0 hE : List String)
    (hcheck : checkInvE cfg inv h0 hE = true)
    (hn : cfg.entry < cfg.n) : Certified cfg inv hE ⟨cfg.entry, h0⟩ := by
  have hrep := checkInvE_entry cfg inv h0 hE hcheck
  obtain ⟨hok, _, _, _⟩ := checkInvE_mem cfg inv h0 hE hcheck cfg.entry hn
  have hok' := hok
  simp only [boolOk, hrep] at hok'
  rw [Bool.and_eq_true] at hok'
  exact ⟨hn, hrep, hok'.1,
    fun hx => checkInvE_exit cfg inv h0 hE hcheck cfg.entry hn hrep hx⟩

theorem invAt_bounds (inv : Inv) (b : Nat) {h : List String}
    (hb : invAt inv b = some h) : b < inv.size := by
  unfold invAt at hb
  split at hb
  case h_1 v hv =>
    exact (Array.getElem?_eq_some_iff.mp hv).1
  case h_2 => simp at hb

theorem certified_entry_shape (cfg : Cfg) (inv : Inv) (h0 hE : List String)
    (hsize : inv.size = cfg.n)
    (hcheck : checkInvE cfg inv h0 hE = true) :
    Certified cfg inv hE ⟨cfg.entry, h0⟩ := by
  have hmem : cfg.entry < cfg.n := by
    rw [← hsize]
    exact invAt_bounds inv cfg.entry (checkInvE_entry cfg inv h0 hE hcheck)
  exact certified_entry cfg inv h0 hE hcheck hmem

theorem certified_next (cfg : Cfg) (inv : Inv) (h0 hE : List String)
    (hcheck : checkInvE cfg inv h0 hE = true)
    {a b : Loc} {l : Label} (h : Certified cfg inv hE a)
    (step : FlowStep cfg inv a l b) : Certified cfg inv hE b := by
  cases step with
  | @next src dst held dstHeld _ hinv hedge heff =>
    obtain ⟨hn, hinv0, _, _⟩ := h
    obtain ⟨_, _, _, hshape⟩ := checkInvE_mem cfg inv h0 hE hcheck src hn
    obtain ⟨_, h', he', hinv'⟩ :=
      checkInvE_step cfg inv h0 hE hcheck src dst hn hinv0 hedge
    have h'eq : dstHeld = h' := Option.some.inj (by rw [← heff, he'])
    subst h'eq
    have hbn : dst < cfg.n := shape_bounds cfg hshape hedge
    obtain ⟨hok', _, _, _⟩ := checkInvE_mem cfg inv h0 hE hcheck dst hbn
    obtain ⟨hexcl', _⟩ := blockOk_effect cfg inv dst dstHeld hinv' hok'
    refine ⟨hbn, hinv', hexcl', ?_⟩
    intro hx
    exact checkInvE_exit cfg inv h0 hE hcheck dst hbn hinv' hx

/-- `Solver.Core.View` induced by a projected machine trace. -/
def flowView {P : Platform} (M : MachineSemantics P)
    (cfg : Cfg) (inv : Inv)
    {proj : MachineState P → Loc}
    (hframe : ∀ s l s', M.step s l s' →
      proj s' = proj s ∨ FlowStep cfg inv (proj s) l (proj s')) :
    View M :=
  View.frameLift M proj (FlowStep cfg inv) hframe

/-- Generic Flow projection soundness: a checked CFG invariant and a stuttering
or one-block local frame lift to every reachable full machine state. -/
theorem flow_projection_sound {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} (cfg : Cfg) (inv : Inv) (h0 hE : List String)
    (hsize : inv.size = cfg.n)
    (hcheck : checkInvE cfg inv h0 hE = true)
    {proj : MachineState P → Loc}
    (hstart : proj init = ⟨cfg.entry, h0⟩)
    (hframe : ∀ s l s', M.step s l s' →
      proj s' = proj s ∨ FlowStep cfg inv (proj s) l (proj s')) :
    ∀ s, Reachable M init s → Certified cfg inv hE (proj s) := by
  intro s hr
  refine View.frameLift_sound (M := M) (LocalState := Loc) proj (FlowStep cfg inv)
    hframe ?_ ?_ s hr
  · rw [hstart]
    exact certified_entry_shape cfg inv h0 hE hsize hcheck
  · intro a l b ha hstep
    exact certified_next cfg inv h0 hE hcheck ha hstep

/-- Machine-level safety consequence of a checked Flow projection. -/
theorem flow_projection_safety {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} (cfg : Cfg) (inv : Inv) (h0 hE : List String)
    (hsize : inv.size = cfg.n)
    (hcheck : checkInvE cfg inv h0 hE = true)
    {proj : MachineState P → Loc}
    (hstart : proj init = ⟨cfg.entry, h0⟩)
    (hframe : ∀ s l s', M.step s l s' →
      proj s' = proj s ∨ FlowStep cfg inv (proj s) l (proj s'))
    {Safe : MachineState P → Prop}
    (hsafe : ∀ s, Certified cfg inv hE (proj s) → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  intro s hr
  exact hsafe s (flow_projection_sound cfg inv h0 hE hsize hcheck hstart hframe s hr)

end Klean.Flow
