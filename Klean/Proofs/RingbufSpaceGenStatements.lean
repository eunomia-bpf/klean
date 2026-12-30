import Klean.Proofs.RingbufSpaceGen
import Klean.Proofs.RingbufSpaceStatements
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers

/-! Trusted statements for the generalised kernel `bpf_ringbuf_has_space` proof. -/
namespace Klean.RingbufSpaceGen

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufSpaceSrc

theorem spaceG_specOK (np cp pp : I64) (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S Klean.RingbufSpace.p (CFundef.Internal fn_bpf_ringbuf_has_space)
      ((spaceSpecG np cp pp).full (globalenvC Klean.RingbufSpace.p)
        (CFundef.Internal fn_bpf_ringbuf_has_space)) :=
  specOK_of_wp (c := { S := S, p := Klean.RingbufSpace.p, hS := hS,
                       hge := LocalStore.genvOk_of_check Klean.RingbufSpace.check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (spaceG_body np cp pp S hS (LocalStore.genvOk_of_check Klean.RingbufSpace.check_p))

/-- For arbitrary `mask`, `overwrite_mode` and positions satisfying the span
conditions, `bpf_ringbuf_has_space` returns 1. -/
theorem spaceG_spec (np cp pp : I64) (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S Klean.RingbufSpace.p "bpf_ringbuf_has_space"
      (spaceSpecG np cp pp).Pre (spaceSpecG np cp pp).Post :=
  AnyClient.fun_spec_holds_of_specOK Klean.RingbufSpace.wf Klean.RingbufSpace.check_p hS
    Klean.RingbufSpace.hfd (spaceG_specOK np cp pp S hS)

/-- Generalised form is undefined-behaviour free. -/
theorem spaceG_safe (np cp pp : I64) (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S Klean.RingbufSpace.p "bpf_ringbuf_has_space"
      (spaceSpecG np cp pp).Pre :=
  AnyClient.fun_safe_of_specOK Klean.RingbufSpace.wf Klean.RingbufSpace.check_p hS
    Klean.RingbufSpace.hfd (spaceG_specOK np cp pp S hS)

end Klean.RingbufSpaceGen
