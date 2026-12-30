import Klean.Proofs.Bounds
import Klean.Testing.RingSrc
import Klean.Testing.RingProg
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers

/-!
Trusted statements for the bounds helper module `bounds.c`:

* `clamp_nonneg_spec` / `clamp_nonneg_safe`
* `slot_ok_spec` / `slot_ok_safe`

Each theorem is proved from the WP body judgement through ProofCert's transport.
-/
namespace Klean.Bounds

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.BoundsSrc

set_option maxRecDepth 100000

theorem wf : VerifierWF.Wf Klean.Testing.BoundsSrc.firstUnused p := by decide +kernel

theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.Bounds.p
  unfold Klean.Testing.BoundsSrc.types
  show (SafeCompCert.Testing.FinalNonVacuity.getOK (makeProgram [] defs pub mainId) Klean.Testing.Bounds.mk_ok).progDefs = defs
  rfl

theorem p_main : p.progMain = mainId := by
  unfold p Klean.Testing.Bounds.p
  unfold Klean.Testing.BoundsSrc.types
  show (SafeCompCert.Testing.FinalNonVacuity.getOK (makeProgram [] defs pub mainId) Klean.Testing.Bounds.mk_ok).progMain = mainId
  rfl

theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.Bounds.p
  unfold Klean.Testing.BoundsSrc.types
  show (SafeCompCert.Testing.FinalNonVacuity.getOK (makeProgram [] defs pub mainId) Klean.Testing.Bounds.mk_ok).progPublic = pub
  rfl

theorem find_clamp : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "clamp_nonneg") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_slot : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "slot_ok") = some 58 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem findFunct_clamp : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_clamp_nonneg) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs, PTree.get_set_same, PTree.get_set_ne]

theorem findFunct_slot : Genv.findFunctPtr (globalenvC p).genvGenv 58 =
    some (CFundef.Internal fn_slot_ok) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs, PTree.get_set_same, PTree.get_set_ne]

theorem hfd_clamp : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "clamp_nonneg") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_clamp_nonneg := by
  intro b fd' hb hf
  rw [find_clamp] at hb
  cases hb
  rw [findFunct_clamp] at hf
  cases hf
  rfl

theorem hfd_slot : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "slot_ok") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_slot_ok := by
  intro b fd' hb hf
  rw [find_slot] at hb
  cases hb
  rw [findFunct_slot] at hf
  cases hf
  rfl

/-- `slot_ok` finds `141` at runtime (checked in the kernel). -/
theorem clamp_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_clamp_nonneg)
      (clampSpec.full (globalenvC p) (CFundef.Internal fn_clamp_nonneg)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS, hge := LocalStore.genvOk_of_check check_p,
                        E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (clamp_body S hS (LocalStore.genvOk_of_check check_p))

theorem slot_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_slot_ok)
      (slotSpec.full (globalenvC p) (CFundef.Internal fn_slot_ok)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS, hge := LocalStore.genvOk_of_check check_p,
                        E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (slot_body S hS (LocalStore.genvOk_of_check check_p))

/-- Functional correctness of `clamp_nonneg`. -/
theorem clamp_nonneg_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "clamp_nonneg" clampSpec.Pre clampSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd_clamp (clamp_specOK S hS)

/-- Undefined-behaviour freedom of `clamp_nonneg`. -/
theorem clamp_nonneg_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "clamp_nonneg" clampSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd_clamp (clamp_specOK S hS)

/-- Functional correctness of `slot_ok`. -/
theorem slot_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "slot_ok" slotSpec.Pre slotSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd_slot (slot_specOK S hS)

/-- Undefined-behaviour freedom of `slot_ok`. -/
theorem slot_ok_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "slot_ok" slotSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd_slot (slot_specOK S hS)


/-! ## Ring helper (`ring.c`) -/

namespace Ring

abbrev rp : CsyntaxProgram := Klean.Testing.Ring.p

theorem wf : VerifierWF.Wf Klean.Testing.RingSrc.firstUnused rp := by decide +kernel
theorem check_rp : LocalStore.checkProgram rp = true := by decide +kernel

theorem p_defs : rp.progDefs = Klean.Testing.RingSrc.defs := by
  unfold rp Klean.Testing.Ring.p Klean.Testing.RingSrc.types
  rfl
theorem p_pub : rp.progPublic = Klean.Testing.RingSrc.pub := by
  unfold rp Klean.Testing.Ring.p Klean.Testing.RingSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC rp).genvGenv (NameIdent.ofString "mask_slot") =
    some 58 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC rp).genvGenv 58 =
    some (CFundef.Internal Klean.Testing.RingSrc.fn_mask_slot) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, Klean.Testing.RingSrc.defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC rp).genvGenv
    (NameIdent.ofString "mask_slot") = some b →
    Genv.findFunctPtr (globalenvC rp).genvGenv b = some fd' →
    fd' = CFundef.Internal Klean.Testing.RingSrc.fn_mask_slot := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

theorem mask_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S rp (CFundef.Internal Klean.Testing.RingSrc.fn_mask_slot)
      (Klean.Bounds.maskSpec.full (globalenvC rp) (CFundef.Internal Klean.Testing.RingSrc.fn_mask_slot)) :=
  specOK_of_wp (c := { S := S, p := rp, hS := hS,
                       hge := LocalStore.genvOk_of_check check_rp,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (Klean.Bounds.mask_body S hS (LocalStore.genvOk_of_check check_rp))

theorem mask_slot_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S rp "mask_slot" Klean.Bounds.maskSpec.Pre Klean.Bounds.maskSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_rp hS hfd (mask_specOK S hS)

theorem mask_slot_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S rp "mask_slot" Klean.Bounds.maskSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_rp hS hfd (mask_specOK S hS)

end Ring

end Klean.Bounds
