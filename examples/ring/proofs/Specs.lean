import VerifyBundle.Ring.RingProg
import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.NameIdent

namespace RingCount

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open VerifyBundle.Ring.RingSrc

set_option maxRecDepth 100000

abbrev p := VerifyBundle.Ring.Ring.p

/-- The subtraction wraps at 32 bits, including when the writer has wrapped
past zero. The mask selects the low bits of the distance. -/
def countSpec : Spec.{0} where
  X := I32 × I32 × I32
  Pre := fun _ args x => args = [.Vint x.1, .Vint x.2.1, .Vint x.2.2]
  Post := fun x _ _ t v _ =>
    t = E0 ∧ v = .Vint ((x.1 - x.2.1) &&& x.2.2)

/-- For a power-of-two capacity the result is the wrapped distance modulo
capacity, hence it is always a valid slot index. -/
theorem count_modulo (head tail mask : I32) (k : Nat) (hm : mask.toNat = 2^k - 1)
    (args : List Val) (m m' : Mem) (t : Trace) (v : Val)
    (post : countSpec.Post (head, tail, mask) args m t v m') :
    ∃ count : I32, v = .Vint count ∧
      count.toNat = (head - tail).toNat % 2^k ∧ count.toNat < 2^k := by
  refine ⟨(head - tail) &&& mask, post.2, ?_⟩
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨rfl, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

theorem count_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, countSpec.Pre m args x →
      Flat (globalenvC p) (.Internal fn_ring_count) m args → ∀ n,
      Wp (c := { S, p, hS, hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (countSpec.Post x args m) n E0
        (.Callstate (.Internal fn_ring_count) args .Kstop m) := by
  intro m args x hargs hflat n
  change args = [Val.Vint x.1, Val.Vint x.2.1, Val.Vint x.2.2] at hargs
  subst args
  apply wp_entry_loc (f := fn_ring_count)
  · show entryCheck (globalenvC p).genvCenv fn_ring_count = true
    decide
  · show frameCheck (globalenvC p).genvCenv fn_ring_count = true
    decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ring_count
    csp_steps
    csp_simple
    csp_ret
    intro m' _ _
    exact ⟨rfl, rfl⟩

/-- The C harness has the standard no-argument entry signature. -/
theorem main_entry : fn_main.fnParams = [] ∧ fn_main.fnReturn = typeInt32s := ⟨rfl, rfl⟩

theorem wf : VerifierWF.Wf firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem lookup : ∀ b fd, Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ring_count") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
    fd = CFundef.Internal fn_ring_count := by
  have hd : p.progDefs = defs := by rfl
  have hp : p.progPublic = pub := by rfl
  have hs : Genv.findSymbol (globalenvC p).genvGenv
      (NameIdent.ofString "ring_count") = some 57 := by
    unfold globalenvC CProgram.toProgram
    simp only [hd, hp, Genv.findSymbol, Genv.globalenv]
    decide +kernel
  have hf : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
      some (CFundef.Internal fn_ring_count) := by
    unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
    simp only [hd, hp, Genv.globalenv]
    simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs, PTree.get_set_same, PTree.get_set_ne]
  intro b fd hb hfd
  rw [hs] at hb
  cases hb
  rw [hf] at hfd
  exact (Option.some.inj hfd).symm

theorem count_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (.Internal fn_ring_count)
      (countSpec.full (globalenvC p) (.Internal fn_ring_count)) :=
  specOK_of_wp (c := { S, p, hS, hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (count_body S hS (LocalStore.genvOk_of_check check_p))

theorem ring_count_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "ring_count" countSpec.Pre countSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS lookup (count_ok S hS)

theorem ring_count_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "ring_count" countSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS lookup (count_ok S hS)

end RingCount
