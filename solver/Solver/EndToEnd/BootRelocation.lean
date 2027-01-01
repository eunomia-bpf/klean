import Solver.EndToEnd.Boot
import Solver.Machine.Relocation

/-!
Entry safety for a relocated image. Either the entry certificate is checked on
the relocated bytes, or, when the certified bytes avoid every relocated field,
it is checked once on the linked file and holds for every admissible table.

That the loader or the self-relocation code produces the relocated image is a
premise on the initial memory.
-/
namespace Solver.EndToEnd.Boot
open Solver.Core Solver.Machine.Image Solver.Machine.Relocation

variable {P : Platform} {I : Isa P} (D : Domain I)

/-- Entry safety when the certificate reads relocated instruction bytes. -/
theorem elf_relocated_safety {M : MachineSemantics P} {init : MachineState P}
    {file : ByteArray} {physical : Bool} {img out : Image} {rs : List Record} {fs : List Fix}
    {before : PhysicalMemory} {keep : Nat → Bool} {reset : D.A} {c : Cert D}
    {Safe : MachineState P → Prop}
    (parsed : parse file physical = some img)
    (relocated : relocate img rs = some (fs, out))
    (ok : check D out keep reset c = true)
    (memory : init.memory = load out before)
    (protects : Protects M init out keep)
    (runs : Executes D M init c)
    (start : I.pc init = out.entry) (state : D.holds reset init)
    (early : ∀ s, InEntry D c s → Safe s)
    (body : ∀ h, Reachable M init h → AtExit D out keep c h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  have layout : Solver.Machine.Image.check out = true := by
    obtain ⟨_, _, rfl⟩ := relocate_sound relocated
    exact patch_check (parse_check parsed) fs
  exact boot_safety D ok (memory ▸ (load_loaded layout before).sealed keep)
    protects runs start state early body

private theorem window_congr {a b : Image} {keep : Nat → Bool}
    (h : ∀ x, sealedByte a keep x = sealedByte b keep x) (start n : Nat) :
    window a keep start n = window b keep start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [window, h, ih]

/-- A certificate whose bytes avoid every relocated field has the same verdict
    before and after relocation. -/
theorem check_relocated {img out : Image} {rs : List Record} {fs : List Fix}
    (relocated : relocate img rs = some (fs, out)) {keep : Nat → Bool}
    (clear : ∀ a, keep a = true → touched fs a = none) (reset : D.A) (c : Cert D) :
    check D out keep reset c = check D img keep reset c := by
  obtain ⟨_, ok, rfl⟩ := relocate_sound relocated
  have same := window_congr (sealedByte_untouched ok clear)
  have node : checkNode D (patch img fs) keep c = checkNode D img keep c := by
    funext n
    simp only [checkNode, same]
  simp only [check, node]
  rfl

/-- Check once on the linked file, then conclude for any relocation of it. -/
theorem elf_position_independent_safety {M : MachineSemantics P} {init : MachineState P}
    {file : ByteArray} {physical : Bool} {img out : Image} {rs : List Record} {fs : List Fix}
    {before : PhysicalMemory} {keep : Nat → Bool} {reset : D.A} {c : Cert D}
    {Safe : MachineState P → Prop}
    (parsed : parse file physical = some img)
    (ok : check D img keep reset c = true)
    (relocated : relocate img rs = some (fs, out))
    (clear : ∀ a, keep a = true → touched fs a = none)
    (memory : init.memory = load out before)
    (protects : Protects M init out keep)
    (runs : Executes D M init c)
    (start : I.pc init = img.entry) (state : D.holds reset init)
    (early : ∀ s, InEntry D c s → Safe s)
    (body : ∀ h, Reachable M init h → AtExit D out keep c h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  have entry : out.entry = img.entry := by
    obtain ⟨_, _, rfl⟩ := relocate_sound relocated
    rfl
  exact elf_relocated_safety D parsed relocated
    ((check_relocated D relocated clear reset c).trans ok) memory protects runs
    (start.trans entry.symm) state early body

end Solver.EndToEnd.Boot
