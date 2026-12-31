import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import Klean.Tactics.BitArith
import Klean.Multi.AddSrc
import Klean.Multi.AddProg
import Klean.Multi.HexSrc
import Klean.Multi.HexProg

/-!
End-to-end proofs on the unmodified multi-file C example `examples/multi`
(`src/add.c`, `src/hex.c`, header `include/multi_arith.h`); the extracted
programs come from `klean extract` driven by `compile_commands.json` flags.
-/
namespace Klean.Multi

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Tactics

/-! ## `add.c`: `add_u32(a, b) = a + b` -/

namespace Add
open Klean.Multi.AddSrc

abbrev pa : CsyntaxProgram := Klean.Multi.Add.p
theorem check_p : LocalStore.checkProgram pa = true := by decide +kernel
theorem pa_defs : pa.progDefs = defs := by
  unfold pa Klean.Multi.Add.p Klean.Multi.AddSrc.types; rfl
theorem pa_pub : pa.progPublic = pub := by
  unfold pa Klean.Multi.Add.p Klean.Multi.AddSrc.types; rfl
theorem find_sym : Genv.findSymbol (globalenvC pa).genvGenv
    (NameIdent.ofString "add_u32") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [pa_defs, pa_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel
theorem find_fd : Genv.findFunctPtr (globalenvC pa).genvGenv 57 =
    some (CFundef.Internal fn_add_u32) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [pa_defs, pa_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]
theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC pa).genvGenv
    (NameIdent.ofString "add_u32") = some b →
    Genv.findFunctPtr (globalenvC pa).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_add_u32 := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

/-- Universal spec: `add_u32(a, b)` returns `a + b` for arbitrary `u32`. -/
def addSpec : Spec.{0} where
  X := Wrd 32 × Wrd 32
  Pre := fun _ args x => args = [Val.Vint x.1, Val.Vint x.2]
  Post := fun x _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.add x.1 x.2)

theorem add_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC pa)) :
    ∀ m args x, addSpec.Pre m args x → Flat (globalenvC pa)
      (CFundef.Internal fn_add_u32) m args → ∀ n,
      Wp (c := { S := S, p := pa, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (addSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_add_u32) args .Kstop m) := by
  intro m args x hpre hflat n
  subst hpre
  apply wp_entry_loc (f := fn_add_u32)
  · show entryCheck (globalenvC pa).genvCenv fn_add_u32 = true; decide
  · show frameCheck (globalenvC pa).genvCenv fn_add_u32 = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_add_u32
    csp_steps
    csp_simple
    csp_ret
    intro m' h1 h2
    exact ⟨rfl, rfl⟩

theorem add_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S pa (CFundef.Internal fn_add_u32)
      (addSpec.full (globalenvC pa) (CFundef.Internal fn_add_u32)) :=
  specOK_of_wp (c := { S := S, p := pa, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (add_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem add_spec (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hwf : VerifierWF.Wf Klean.Multi.AddSrc.firstUnused pa) :
    CSem_fun_spec_holds S pa "add_u32" addSpec.Pre addSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK hwf check_p hS hfd (add_specOK S hS)

theorem add_safe (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hwf : VerifierWF.Wf Klean.Multi.AddSrc.firstUnused pa) :
    CSem_fun_safe S pa "add_u32" addSpec.Pre :=
  AnyClient.fun_safe_of_specOK hwf check_p hS hfd (add_specOK S hS)

end Add

/-! ## cross-file caller: `hex.c` has `add_one` as an external -/

namespace Hex
open Klean.Multi.HexSrc

abbrev ph : CsyntaxProgram := Klean.Multi.Hex.p
theorem ph_defs : ph.progDefs = defs := by
  unfold ph Klean.Multi.Hex.p Klean.Multi.HexSrc.types; rfl
theorem ph_pub : ph.progPublic = pub := by
  unfold ph Klean.Multi.Hex.p Klean.Multi.HexSrc.types; rfl

/-- `hex.c` calls `add_one`, defined in `add.c`: the extracted unit contains it
as an external symbol, resolved by linking the two translation units. -/
theorem add_one_external :
    ph.progDefs.any (fun (id, d) => id = 5385234207562 &&
      match d with | .Gfun (.External _ _ _ _) => true | _ => false) = true := by
  rw [ph_defs]; decide +kernel

theorem find_sym : Genv.findSymbol (globalenvC ph).genvGenv
    (NameIdent.ofString "hex_nibble") = some 58 := by
  unfold globalenvC CProgram.toProgram
  simp only [ph_defs, ph_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

end Hex

end Klean.Multi
