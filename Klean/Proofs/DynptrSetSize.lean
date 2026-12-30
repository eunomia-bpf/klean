import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.DynptrSetSizeSrc
import Klean.Testing.DynptrSetSizeProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/dynptr_set_size.c`
(`bpf_dynptr_set_size` from `kernel/bpf/helpers.c`, non-file path): keeps the
metadata bits `size & ~DYNPTR_SIZE_MASK` and installs the new payload size.

Spec (concrete `size = 0x10000010`, `new_size = 32`): returns `0x10000020`.
-/
namespace Klean.DynptrSetSize

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.DynptrSetSizeSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.DynptrSetSize.p

theorem wf : VerifierWF.Wf Klean.Testing.DynptrSetSizeSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.DynptrSetSize.p Klean.Testing.DynptrSetSizeSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.DynptrSetSize.p Klean.Testing.DynptrSetSizeSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_set_size_bits") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_bpf_dynptr_set_size_bits) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_set_size_bits") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_dynptr_set_size_bits := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

/-- Spec: `size = 0x10000010`, `new_size = 32`; metadata `0x10000000` is
kept and the payload becomes `32`, so the result is `0x10000020`. -/
def setSizeSpec : Spec.{0} where
  X := Int
  Pre := fun _ args _ =>
    args = [Val.Vint (Wrd.repr 32 268435472), Val.Vlong (Wrd.repr 64 32)]
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 268435488)

theorem setSize_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, setSizeSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_dynptr_set_size_bits) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (setSizeSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_dynptr_set_size_bits) args .Kstop m) := by
  intro m args x hpre hflat n
  have hargs : args = [Val.Vint (Wrd.repr 32 268435472), Val.Vlong (Wrd.repr 64 32)] := hpre
  subst hargs
  apply wp_entry_loc (f := fn_bpf_dynptr_set_size_bits)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_dynptr_set_size_bits = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_dynptr_set_size_bits = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_dynptr_set_size_bits
    csp_steps
    csp_set
    intro m1 hL1
    csp_steps
    csp_simple
    csp_ret
    intro m' h1 h2
    exact ⟨rfl, rfl⟩

theorem setSize_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_dynptr_set_size_bits)
      (setSizeSpec.full (globalenvC p) (CFundef.Internal fn_bpf_dynptr_set_size_bits)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (setSize_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem setSize_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_dynptr_set_size_bits" setSizeSpec.Pre setSizeSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (setSize_specOK S hS)

theorem setSize_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_dynptr_set_size_bits" setSizeSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (setSize_specOK S hS)

end Klean.DynptrSetSize
