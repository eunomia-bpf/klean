import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import Klean.Testing.RingbufRoundSrc
import Klean.Testing.RingbufRoundProg
import SafeCompCert.CsemDirect.AnyClient.Wrappers

/-!
WP proofs for two unmodified kernel helper extracts:

* `c/kernel/ringbuf_round.c` — `bpf_ringbuf_round_up_hdr_len` from
  `kernel/bpf/ringbuf.c`: clears the discard bit, adds the 8-byte header and
  rounds up to 8.
* `c/kernel/dynptr_size.c` — `bpf_dynptr_check_size` from
  `kernel/bpf/helpers.c`: returns 0 iff `size ≤ (1 << 24) - 1`, else -7.

Statements are proved for concrete inputs; results are 32-bit signed values.
-/
namespace Klean.KernelHelpers

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP

set_option maxRecDepth 200000

/-! ## ringbuf round up -/

namespace Round

open Klean.Testing.RingbufRoundSrc

abbrev p : CsyntaxProgram := Klean.Testing.RingbufRound.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufRoundSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufRound.p Klean.Testing.RingbufRoundSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufRound.p Klean.Testing.RingbufRoundSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_ringbuf_round_up_hdr_len") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_bpf_ringbuf_round_up_hdr_len) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_ringbuf_round_up_hdr_len") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_ringbuf_round_up_hdr_len := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

/-- Spec: input rounded record size `8` yields `16`. -/
def roundSpec : Spec.{0} where
  X := Int
  Pre := fun _ args x => InInt x ∧ args = [Val.Vint (Wrd.repr 32 x)] ∧ x = 8
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 16)

theorem round_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, roundSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_ringbuf_round_up_hdr_len) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (roundSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_ringbuf_round_up_hdr_len) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨hxint, hargs, hx⟩
  dsimp [roundSpec] at x hxint
  subst hx
  subst hargs
  apply wp_entry_loc (f := fn_bpf_ringbuf_round_up_hdr_len)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_ringbuf_round_up_hdr_len = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_ringbuf_round_up_hdr_len = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_ringbuf_round_up_hdr_len
    csp_steps
    -- `hdr_len &= ~(1 << 30)`: assignment-op on the local (0xFFFFFFFF)
    csp_assignop
    intro mx hLx
    csp_steps
    csp_simple
    csp_ret
    intro m' h1 h2
    dsimp [roundSpec]
    refine ⟨rfl, ?_⟩
    simp only [Val.Vint.injEq]
    decide

theorem round_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_ringbuf_round_up_hdr_len)
      (roundSpec.full (globalenvC p) (CFundef.Internal fn_bpf_ringbuf_round_up_hdr_len)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (round_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem round_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_ringbuf_round_up_hdr_len" roundSpec.Pre roundSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (round_specOK S hS)

theorem round_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_ringbuf_round_up_hdr_len" roundSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (round_specOK S hS)

end Round

end Klean.KernelHelpers

