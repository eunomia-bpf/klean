import Solver.EndToEnd.Boot
import Solver.Machine.MMU

/-!
Entry code fetched through address translation, split into stages.

`Solver.EndToEnd.Boot` reads code at physical addresses. Here the certificate
addresses are linear and each fetch goes through a state-dependent translation,
so translation may be changed by the code itself provided the checked bytes
stay visible. Each stage has its own image, translation, instruction set and
certificate; the exit contract of one stage establishes the start of the next.
The certificate checker is the one used for physical entry code.

Termination is not claimed.
-/
namespace Solver.EndToEnd.Stages
open Solver.Core Solver.Machine Solver.Machine.Image Solver.EndToEnd.Boot

variable {P : Platform}

/-- Instruction-fetch translation of the booting processor, per byte. -/
abbrev Translation (P : Platform) := MachineState P → Nat → Option Nat

/-- Every sealed byte of the image is readable at its linear address. -/
def Visible (tr : Translation P) (img : Image) (keep : Nat → Bool) (s : MachineState P) : Prop :=
  ∀ a b, sealedByte img keep a = some b →
    ∃ p, tr s a = some p ∧ s.memory (UInt64.ofNat p) = b

/-- `n` consecutive linear bytes; `none` if any byte has no translation. -/
def fetchVia (tr : Translation P) (s : MachineState P) : Nat → Nat → Option (List UInt8)
  | _, 0 => some []
  | a, n + 1 => do
    let p ← tr s a
    let rest ← fetchVia tr s (a + 1) n
    return s.memory (UInt64.ofNat p) :: rest

theorem Visible.fetch_eq {tr : Translation P} {img : Image} {keep : Nat → Bool}
    {s : MachineState P} (h : Visible tr img keep s) {a n : Nat} {bytes : List UInt8}
    (w : window img keep a n = some bytes) : fetchVia tr s a n = some bytes := by
  induction n generalizing a bytes with
  | zero => exact w
  | succ n ih =>
    simp only [window, Option.bind_eq_bind, Option.bind_eq_some_iff] at w
    obtain ⟨b, hb, rest, hr, eq⟩ := w
    cases eq
    obtain ⟨p, hp, hm⟩ := h a b hb
    simp [fetchVia, hp, ih hr, hm]

/-- Translation disabled: linear and physical addresses coincide. -/
def identity : Translation P := fun _ a => some a

theorem visible_identity {img : Image} {keep : Nat → Bool} {s : MachineState P} :
    Visible identity img keep s ↔ Sealed img keep s.memory := by
  simp [Visible, Sealed, identity]

theorem fetchVia_identity (s : MachineState P) (a n : Nat) :
    fetchVia identity s a n = some (fetch s.memory a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [fetchVia, fetch, identity, ih]

/-- Granular translation from a page lookup, such as a TLB-backed walk. A missed
    lookup gives no translation. `size` is the granule in bytes. -/
def paged (size : Nat) (lookup : MachineState P → CpuVA → Option PhysAddr) : Translation P :=
  fun s a => (lookup s ⟨UInt64.ofNat (a / size)⟩).map fun f => f.toNat * size + a % size

/-- Each byte of the linked view `linked` translates to the same offset of a
    segment of `loaded` holding the same file contents. -/
def Mapped (tr : Translation P) (linked loaded : Image) (s : MachineState P) : Prop :=
  ∀ g ∈ linked.segments, ∀ a, g.covers a = true →
    ∃ h ∈ loaded.segments, h.data = g.data ∧ h.size = g.size ∧
      tr s a = some (h.base + (a - g.base))

/-- A file loaded at its load addresses is visible at its link addresses
    wherever translation maps one onto the other. -/
theorem visible_of_mapped {tr : Translation P} {linked loaded : Image} {keep : Nat → Bool}
    {s : MachineState P} (memory : Loaded loaded s.memory) (mapped : Mapped tr linked loaded s) :
    Visible tr linked keep s := by
  intro a b eq
  unfold sealedByte at eq
  split at eq
  case isFalse => contradiction
  obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp eq
  unfold find at found
  have cov := List.find?_some found
  obtain ⟨h, mem, data, size, at_⟩ :=
    mapped g (List.mem_of_find?_eq_some found) a cov
  refine ⟨_, at_, ?_⟩
  have inside : h.covers (h.base + (a - g.base)) = true := by
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov ⊢
    omega
  rw [memory h mem _ inside]
  simp only [Segment.byte, data, Nat.add_sub_cancel_left]

variable {I : Isa P} (D : Domain I)

/-- The certificate check from an explicit start address, for stages which are
    entered by a transfer rather than at the image entry point. -/
def checkFrom (img : Image) (keep : Nat → Bool) (start : Nat) (reset : D.A) (c : Cert D) : Bool :=
  covered D ⟨c.nodes, []⟩ (start, reset) && c.nodes.all (checkNode D img keep c)

theorem checkFrom_entry (img : Image) (keep : Nat → Bool) (reset : D.A) (c : Cert D) :
    checkFrom D img keep img.entry reset c = check D img keep reset c := rfl

/-- The state satisfies an exit contract and the stage's code is still visible. -/
def AtExit (tr : Translation P) (img : Image) (keep : Nat → Bool) (c : Cert D)
    (s : MachineState P) : Prop :=
  Visible tr img keep s ∧ ∃ n ∈ c.exits, I.pc s = n.1 ∧ D.holds n.2 s

/-- Runtime obligations of one stage. Both apply only to steps taken from inside
    the stage, so later code may rewrite or unmap it. -/
structure Runs (M : MachineSemantics P) (init : MachineState P) (tr : Translation P)
    (img : Image) (keep : Nat → Bool) (c : Cert D) : Prop where
  /-- A step retires the instruction visible at the program counter, or is
      interference keeping the program counter and the abstract states. -/
  executes : ∀ s l t, Reachable M init s → InEntry D c s → M.step s l t →
    (I.pc t = I.pc s ∧ ∀ a, D.holds a s → D.holds a t) ∨
    ∀ bytes i len, fetchVia tr s (I.pc s) I.span = some bytes →
      I.decode bytes = some (i, len) → I.retire i (I.pc s) len s l t
  /-- Neither stores, DMA nor translation changes hide or alter the checked code. -/
  retains : ∀ s l t, Reachable M init s → InEntry D c s →
    Visible tr img keep s → M.step s l t → Visible tr img keep t

/-- Physical entry code with permanently protected bytes is the identity stage. -/
theorem Runs.physical {M : MachineSemantics P} {init : MachineState P} {img : Image}
    {keep : Nat → Bool} {c : Cert D} (protects : Protects M init img keep)
    (runs : Executes D M init c) : Runs D M init identity img keep c where
  executes s l t hr here step := by
    rcases runs s l t hr here step with same | retire
    · exact Or.inl same
    refine Or.inr fun bytes i len fetched decoded => ?_
    rw [fetchVia_identity] at fetched
    cases fetched
    exact retire i len decoded
  retains s l t hr _ seen step := by
    rw [visible_identity] at seen ⊢
    intro a b eq
    rw [protects s l t hr step a b eq]
    exact seen a b eq

private theorem covered_split {c : Cert D} {p : Nat × D.A} (h : covered D c p = true)
    {s : MachineState P} (at_ : I.pc s = p.1) (holds : D.holds p.2 s) :
    (∃ n ∈ c.exits, I.pc s = n.1 ∧ D.holds n.2 s) ∨ InEntry D c s := by
  obtain ⟨q, mem, ok⟩ := List.any_eq_true.mp h
  obtain ⟨same, le⟩ := Bool.and_eq_true_iff.mp ok
  have pc : I.pc s = q.1 := at_.trans (beq_iff_eq.mp same).symm
  have held := D.le_sound _ _ _ le holds
  rcases List.mem_append.mp mem with e | n
  · exact Or.inl ⟨q, e, pc, held⟩
  · exact Or.inr ⟨q, n, pc, held⟩

/-- Every reachable state is still inside the stage with its code visible, or
    lies on an execution which left through a declared exit. -/
theorem reach_split {M : MachineSemantics P} {init : MachineState P} {tr : Translation P}
    {img : Image} {keep : Nat → Bool} {start : Nat} {reset : D.A} {c : Cert D}
    (ok : checkFrom D img keep start reset c = true)
    (runs : Runs D M init tr img keep c)
    (seen : Visible tr img keep init)
    (at_ : I.pc init = start) (state : D.holds reset init) :
    ∀ s, Reachable M init s → (InEntry D c s ∧ Visible tr img keep s) ∨
      ∃ h, Reachable M init h ∧ AtExit D tr img keep c h ∧ Reachable M h s := by
  obtain ⟨first, nodes⟩ := Bool.and_eq_true_iff.mp ok
  have initial : InEntry D c init := by
    rcases covered_split D (c := ⟨c.nodes, []⟩) first at_ state with ⟨_, mem, _⟩ | h
    · cases mem
    · exact h
  have both : ∀ s, Reachable M init s → Reachable M init s ∧
      ((InEntry D c s ∧ Visible tr img keep s) ∨
        ∃ h, Reachable M init h ∧ AtExit D tr img keep c h ∧ Reachable M h s) := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, Or.inl ⟨initial, seen⟩⟩
    rintro s l t ⟨hr, inv⟩ step
    have ht := hr.step step
    refine ⟨ht, ?_⟩
    rcases inv with ⟨here, visible⟩ | ⟨h, reached, exit, rest⟩
    case inr =>
      exact Or.inr ⟨h, reached, exit, rest.step step⟩
    have visible' := runs.retains s l t hr here visible step
    rcases runs.executes s l t hr here step with ⟨same, holds⟩ | retire
    · obtain ⟨n, mem, pc, held⟩ := here
      exact Or.inl ⟨⟨n, mem, same.trans pc, holds _ held⟩, visible'⟩
    obtain ⟨n, mem, pc, held⟩ := here
    have node := List.all_eq_true.mp nodes n mem
    unfold checkNode at node
    split at node
    · contradiction
    rename_i bytes win
    split at node
    · contradiction
    rename_i i len dec
    split at node
    · contradiction
    rename_i out next
    have edge := retire bytes i len (by rw [pc]; exact visible.fetch_eq win) dec
    rw [pc] at edge
    obtain ⟨p, hp, tpc, theld⟩ := D.next_sound _ _ _ _ _ _ _ _ next pc held edge
    rcases covered_split D (List.all_eq_true.mp node p hp) tpc theld with exit | again
    · exact Or.inr ⟨t, ht, ⟨visible', exit⟩, .refl _⟩
    · exact Or.inl ⟨again, visible'⟩
  exact fun s hr => (both s hr).2

/-- Safety of a stage followed by whatever `body` proves from its exits. Since
    `body` is again a safety statement over the same machine, it may be another
    application of this theorem: stages compose to any depth. -/
theorem stage_safety {M : MachineSemantics P} {init : MachineState P} {tr : Translation P}
    {img : Image} {keep : Nat → Bool} {start : Nat} {reset : D.A} {c : Cert D}
    {Safe : MachineState P → Prop}
    (ok : checkFrom D img keep start reset c = true)
    (runs : Runs D M init tr img keep c)
    (seen : Visible tr img keep init)
    (at_ : I.pc init = start) (state : D.holds reset init)
    (early : ∀ s, InEntry D c s → Safe s)
    (body : ∀ h, Reachable M init h → AtExit D tr img keep c h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  intro s hr
  rcases reach_split D ok runs seen at_ state s hr with h | ⟨h, reached, exit, rest⟩
  · exact early s h.1
  · exact body h reached exit s rest

/-- Two stages, possibly with different instruction sets (a mode switch),
    images and translations (enabling paging or relocating). The second stage's
    obligations are needed only from exit states of the first. -/
theorem handover {J : Isa P} (E : Domain J)
    {M : MachineSemantics P} {init : MachineState P}
    {tr₁ tr₂ : Translation P} {img₁ img₂ : Image} {keep₁ keep₂ : Nat → Bool}
    {start₁ start₂ : Nat} {reset₁ : D.A} {reset₂ : E.A} {c₁ : Cert D} {c₂ : Cert E}
    {Safe : MachineState P → Prop}
    (ok₁ : checkFrom D img₁ keep₁ start₁ reset₁ c₁ = true)
    (ok₂ : checkFrom E img₂ keep₂ start₂ reset₂ c₂ = true)
    (runs₁ : Runs D M init tr₁ img₁ keep₁ c₁)
    (seen : Visible tr₁ img₁ keep₁ init)
    (at_ : I.pc init = start₁) (state : D.holds reset₁ init)
    (transfer : ∀ h, Reachable M init h → AtExit D tr₁ img₁ keep₁ c₁ h →
      Runs E M h tr₂ img₂ keep₂ c₂ ∧ Visible tr₂ img₂ keep₂ h ∧
        J.pc h = start₂ ∧ E.holds reset₂ h)
    (early₁ : ∀ s, InEntry D c₁ s → Safe s)
    (early₂ : ∀ s, InEntry E c₂ s → Safe s)
    (body : ∀ h, Reachable M init h → AtExit E tr₂ img₂ keep₂ c₂ h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  refine stage_safety D ok₁ runs₁ seen at_ state early₁ fun h reached exit => ?_
  obtain ⟨runs₂, seen₂, at₂, state₂⟩ := transfer h reached exit
  refine stage_safety E ok₂ runs₂ seen₂ at₂ state₂ early₂ fun k later exit₂ => ?_
  obtain ⟨t₁, first⟩ := reached
  obtain ⟨t₂, second⟩ := later
  exact body k ⟨t₁ ++ t₂, first.trans second⟩ exit₂

end Solver.EndToEnd.Stages
