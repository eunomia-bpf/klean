import Klean.Proofs.RingbufSpace
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers

/-! Trusted statements for the kernel extract `bpf_ringbuf_has_space`. -/
namespace Klean.RingbufSpace

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufSpaceSrc

theorem wf : VerifierWF.Wf Klean.Testing.RingbufSpaceSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = Klean.Testing.RingbufSpaceSrc.defs := by
  unfold p Klean.Testing.RingbufSpace.p Klean.Testing.RingbufSpaceSrc.types
  rfl

theorem p_pub : p.progPublic = Klean.Testing.RingbufSpaceSrc.pub := by
  unfold p Klean.Testing.RingbufSpace.p Klean.Testing.RingbufSpaceSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_ringbuf_has_space") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_bpf_ringbuf_has_space) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv,
    Klean.Testing.RingbufSpaceSrc.defs, PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_ringbuf_has_space") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_ringbuf_has_space := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

theorem has_space_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_ringbuf_has_space)
      (spaceSpec.full (globalenvC p) (CFundef.Internal fn_bpf_ringbuf_has_space)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (has_space_body S hS (LocalStore.genvOk_of_check check_p))

theorem has_space_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_ringbuf_has_space" spaceSpec.Pre spaceSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (has_space_specOK S hS)

theorem has_space_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_ringbuf_has_space" spaceSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (has_space_specOK S hS)

end Klean.RingbufSpace
