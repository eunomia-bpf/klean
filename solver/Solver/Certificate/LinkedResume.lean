import Solver.Binary.Resume
import Solver.Certificate.LinkedImage

/-! Check both halves of a continuation in the same rebased executable image. -/
namespace Solver.Certificate.LinkedResume
open Solver.Core Solver.Machine.Image
open Solver.Machine.Relocation (patch)
open Solver.Binary

structure Plan where
  save : Save.Layout
  fields : Save.Fields
  record : Restore.Record
  adjustment : Restore.Adjustment

def propose (pc : Nat) (xs : Control.Body) (dest : Nat) (ys : Control.Body) : Option Plan := do
  let (l, fs) ← Save.propose pc xs
  let ⟨r, some x⟩ ← Restore.recognize dest ys | none
  return ⟨l, fs, r, x⟩

def Plan.valid (p : Plan) (pc : Nat) (xs : Control.Body) (dest : Nat) (ys : Control.Body) : Prop :=
  Save.Valid pc xs p.save p.fields ∧
  Restore.check dest ys ⟨p.record, some p.adjustment⟩ = true ∧
  Resume.Compatible p.save p.fields p.record p.adjustment

instance (p : Plan) (pc xs dest ys) : Decidable (p.valid pc xs dest ys) := by
  unfold Plan.valid
  infer_instance

def check (pc : Nat) (xs : Control.Body) (dest : Nat) (ys : Control.Body) : Bool :=
  (propose pc xs dest ys).any fun p => decide (p.valid pc xs dest ys)

/-- Each fragment has its own execution guarantee. The joint guarantee
also covers an arbitrary intervening trace that preserves the record. -/
def Verified (entry target bias : Nat) (xs ys : Control.Body) : Prop :=
  let pc := entry + bias
  let dest := target + bias
  let code := layout pc xs ++ layout dest ys
  ∃ p : Plan, propose pc xs dest ys = some p ∧ p.valid pc xs dest ys ∧
    Restore.Runs dest ys ⟨p.record, some p.adjustment⟩ ∧
    ∀ file l, LinkedImage.layout file bias = some l → LinkedImage.valid l (fun _ => 0) = true →
      (∀ s ∈ code, LinkedImage.project l s.pc s.bytes.length = some s.bytes) →
      ∀ values before,
        let m := load (patch l.img (l.fixes values)) before
        Bound code m ∧ Save.Runs pc xs p.save p.fields m ∧
          Resume.Runs pc xs p.save p.fields dest ys p.record p.adjustment m

theorem verified {entry target bias : Nat} {xs ys : Control.Body}
    (ok : check (entry + bias) xs (target + bias) ys = true) :
    Verified entry target bias xs ys := by
  unfold check at ok
  cases h : propose (entry + bias) xs (target + bias) ys with
  | none => rw [h] at ok; contradiction
  | some p =>
    rw [h, Option.any_some, decide_eq_true_eq] at ok
    have last := Restore.runs ok.2.1
    refine ⟨p, h, ok, last, ?_⟩
    intro file l _ valid span values before m
    rw [LinkedImage.valid_values l _ values] at valid
    obtain ⟨image, clear⟩ := Bool.and_eq_true_iff.mp valid
    have bound : Bound (layout (entry + bias) xs ++ layout (target + bias) ys) m :=
      fun s hs => LinkedLeaf.fetch_loaded image clear (span s hs) before
    have first := Save.runs ok.1 (m := m) fun s hs => bound s (List.mem_append_left _ hs)
    exact ⟨bound, first, Resume.runs first last (fun s hs => bound s (List.mem_append_right _ hs))
      ok.2.2⟩

/-- Stop at the first transfer. Candidate lengths and operands are
untrusted and both complete instruction sequences are checked again. -/
def discover (l : LinkedImage.Layout) (width : Nat → Nat) (start extent : Nat) :
    Option (Control.Body ⊕ Control.Body) := do
  let mut pc := start
  let mut chunks := #[]
  for _ in [:extent] do
    let n := width pc
    guard (0 < n && n ≤ 15 && pc + n ≤ start + extent)
    let bs ← LinkedImage.project l pc n
    let .user u ← decode bs | none
    chunks := chunks.push bs
    match u.op with
    | .ret =>
      guard (Save.propose start chunks.toList).isSome
      return .inl chunks.toList
    | .jmp (.indirect (.mem _)) =>
      let ⟨_, some _⟩ ← Restore.recognize start chunks.toList | none
      return .inr chunks.toList
    | .mov .q (.mem _) (.reg ..) | .mov .q (.reg ..) (.mem _) | .lea .q ..
    | .bin .xor .d .. | .bin .cmp .d .. | .bin .adc .d .. => pure ()
    | _ => return ← none
    pc := pc + n
  none

end Solver.Certificate.LinkedResume
