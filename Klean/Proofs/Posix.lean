import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.LibcSpecMay
import Klean.Testing.PosixProg
import Klean.Testing.PosixSrc
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.PosixSrc
namespace Klean.Posix

set_option maxRecDepth 100000

abbrev p : CsyntaxProgram := Klean.Testing.Posix.p

def strlenExtSpec : Spec.{0} where
  X := Nat
  Pre := fun m args n => ∃ b ofs, args = [Val.Vptr b ofs] ∧ LibcStrlen.StrRun m b (Ptrofs.unsigned ofs) n
  Post := fun n _ m₀ t v m' => t = E0 ∧ v = Val.Vlong (Wrd.repr 64 (n : Int)) ∧ m' = m₀

def strlenCallSpec : Spec.{0} where
  X := Nat
  Pre := fun m args n => ∃ b ofs, args = [Val.Vptr b ofs] ∧ LibcStrlen.StrRun m b (Ptrofs.unsigned ofs) n
  Post := fun n _ _ t v _ => t = E0 ∧ v = Val.Vlong (Wrd.repr 64 (n : Int))

theorem libcMini_strlen_dom (ge : Senv) (b : Block) (ofs : Ptrofs) (m : Mem) (n : Nat)
    (hrun : LibcStrlen.StrRun m b (Ptrofs.unsigned ofs) n) :
    externalCall LocalStore.libcMini (ExternalFunction.EF_external "strlen" LibcStrlen.strlenSig)
      ge [Val.Vptr b ofs] m E0 (Val.Vlong (Wrd.repr 64 (n : Int))) m := by
  change LibcStrlen.StrlenSem ge [Val.Vptr b ofs] m E0 (Val.Vlong (Wrd.repr 64 (n : Int))) m
  exact LibcStrlen.StrlenSem.intro b ofs m n hrun

theorem libcMini_strlen_res (ge : Senv) (b : Block) (ofs : Ptrofs) (m : Mem) (n : Nat)
    (t : Trace) (v : Val) (m' : Mem)
    (hrun : LibcStrlen.StrRun m b (Ptrofs.unsigned ofs) n)
    (h : externalCall LocalStore.libcMini (ExternalFunction.EF_external "strlen" LibcStrlen.strlenSig)
      ge [Val.Vptr b ofs] m t v m') :
    t = E0 ∧ v = Val.Vlong (Wrd.repr 64 (n : Int)) ∧ m' = m := by
  have h' : LibcStrlen.StrlenSem ge [Val.Vptr b ofs] m t v m' := by
    change LibcStrlen.StrlenSem ge [Val.Vptr b ofs] m t v m' at h
    exact h
  cases h' with
  | intro b' ofs' m'' n' hrun' =>
      have hn' : n' = n := LibcStrlen.strRun_unique hrun' hrun
      subst hn'
      exact ⟨rfl, rfl, rfl⟩

theorem strlen_ext_specOK :
    Transport.SpecOK LocalStore.libcMini p
      (CFundef.External (ExternalFunction.EF_external "strlen" LibcStrlen.strlenSig) [T10] T3 ccDefault)
      (strlenExtSpec.full (globalenvC p)
        (CFundef.External (ExternalFunction.EF_external "strlen" LibcStrlen.strlenSig) [T10] T3 ccDefault)) := by
  apply specOK_external
  · intro m args x hpre
    rcases hpre with ⟨b, ofs, rfl, hrun⟩
    dsimp [strlenExtSpec] at x
    exact ⟨E0, Val.Vlong (Wrd.repr 64 (x : Int)), m, libcMini_strlen_dom _ b ofs m x hrun⟩
  · intro m args x t v m' hpre hcall
    rcases hpre with ⟨b, ofs, rfl, hrun⟩
    dsimp [strlenExtSpec] at x
    exact libcMini_strlen_res _ b ofs m x t v m' hrun hcall

theorem p_strlen_sym : Genv.findSymbol (globalenvC p).genvGenv 93656037212 = some 58 := by
  decide +kernel

theorem p_strlen_funct : Genv.findFunctPtr (globalenvC p).genvGenv 58 =
    some (CFundef.External (ExternalFunction.EF_external "strlen" LibcStrlen.strlenSig) [T10] T3 ccDefault) := by
  have h1 : (Klean.Testing.Posix.p).progDefs = Klean.Testing.PosixSrc.defs := by
    unfold Klean.Testing.Posix.p Klean.Testing.PosixSrc.types
    rfl
  have h2 : (Klean.Testing.Posix.p).progPublic = Klean.Testing.PosixSrc.pub := by
    unfold Klean.Testing.Posix.p Klean.Testing.PosixSrc.types
    rfl
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [h1, h2, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, Klean.Testing.PosixSrc.defs,
    PTree.get_set_same, PTree.get_set_ne, LibcStrlen.strlenSig]

theorem strRun_transfer {m m₂ : Mem} {b : Block} {o : Int} {n : Nat}
    (hwf : Mem.Wf m) (hfr : Mem.UnchangedOn (fun b' _ => b' < m.nextblock) m m₂)
    (hrun : LibcStrlen.StrRun m b o n) :
    LibcStrlen.StrRun m₂ b o n := by
  have h1 := LibcStrlen.perm_of_loadbytes1 hrun.2
  have hvb : Mem.validBlock m b = true := LibMem.validBlock_of_perm hwf h1
  constructor
  · intro i hi
    obtain ⟨c, hc, hl⟩ := hrun.1 i hi
    refine ⟨c, hc, ?_⟩
    exact Mem.loadbytes_unchangedOn hfr hvb (fun j _ _ => by simpa [Mem.validBlock] using hvb) hl
  · exact Mem.loadbytes_unchangedOn hfr hvb (fun j _ _ => by simpa [Mem.validBlock] using hvb) hrun.2

theorem strlen_body (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, strlenCallSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_str_len) m args → ∀ n,
      Wp (c := { S := LocalStore.libcMini, p := p, hS := LocalStore.libcMini_hides,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (strlenCallSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_str_len) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, rfl, hrun⟩
  apply wp_entry_loc (f := fn_str_len)
  · show entryCheck (globalenvC p).genvCenv fn_str_len = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_str_len = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_str_len
    csp_steps
    have hlv92 : (decls fn_str_len)[idx fn_str_len 92].2 = T10 := by rfl
    have hj92 : idx fn_str_len 92 < (decls fn_str_len).length := by decide
    have hx92 : (decls fn_str_len)[idx fn_str_len 92].1 = 92 := by rfl
    have hsym92 : (globalenvC p).genvGenv.findSymbol 93656037212 = some 58 := p_strlen_sym
    have hnone : e.get 93656037212 = none := by
      apply Loc.get_none hL
      decide
    have hrf : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 93656037212 T15) T15) (Val.Vptr 58 Ptrofs.zero) := by
      apply ev_ref
      · exact lv_global hnone hsym92
      · rfl
      · rfl
      · rfl
    have harg : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 92 T10) T10) (Val.Vptr b ofs) := by
      refine ev_frame (e := e) (f := fn_str_len) (m := m₂) (nb := m.nextblock)
        (vs := entryVals fn_str_len [Val.Vptr b ofs]) hL.frame ?_ hj92 hlv92
        (chunk := MemoryChunk.Mptr) (by rfl) (by rfl) ?_
      · exact hL.get hj92 hx92 hlv92
      · rfl
    have hargs : Cstrategy.EvalSimpleList (globalenvC p) e m₂
        (Exprlist.Econs (Expr.Evalof (Expr.Evar 92 T10) T10) Exprlist.Enil) [T10] [Val.Vptr b ofs] := by
      apply evl_cons
      · exact harg
      · rfl
      · exact evl_nil
    have hfr : Mem.UnchangedOn (fun b' _ => b' < m.nextblock) m m₂ :=
      ⟨hL.fr.nextblock, fun b o k p hP hv => hL.fr.perm b o k p ⟨hP, fun hW => by simp at hW⟩ hv,
        fun b o hP hv hp => hL.fr.contents b o ⟨hP, fun hW => by simp at hW⟩ hv hp⟩
    refine' wp_call_ok rfl rfl hrf hargs p_strlen_funct (by rfl) strlen_ext_specOK ?_
    refine ⟨x, ?_, ?_⟩
    · exact ⟨b, ofs, rfl, strRun_transfer hflat.1 hfr hrun⟩
    · intro t₁ v' m' hpost hu
      rcases hpost with ⟨rfl, hv, hm'⟩
      subst hv
      subst hm'
      apply wp_ret_loc hL (k := .Kstop) (t := E0 ++ E0) (by rfl) (by rfl)
      intro m'' h1 h2
      exact ⟨rfl, rfl⟩

theorem strlen_specOK :
    Transport.SpecOK LocalStore.libcMini p (CFundef.Internal fn_str_len)
      (strlenCallSpec.full (globalenvC p) (CFundef.Internal fn_str_len)) :=
  specOK_of_wp (c := { S := LocalStore.libcMini, p := p, hS := LocalStore.libcMini_hides,
                       hge := LocalStore.genvOk_of_check (by decide +kernel),
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (strlen_body (LocalStore.genvOk_of_check (by decide +kernel)))

/-! ## Trusted statements for `str_len`. -/

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem posix_wf : VerifierWF.Wf Klean.Testing.PosixSrc.firstUnused p := by
  decide +kernel

theorem posix_check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem posix_find_strlen : Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString "strlen") = some 58 := by
  decide +kernel

theorem posix_find_strlen_fd :
    Genv.findFunctPtr (globalenvC p).genvGenv 58 =
      some (CFundef.External (ExternalFunction.EF_external "strlen" LibcStrlen.strlenSig) [T10] T3 ccDefault) :=
  p_strlen_funct

theorem posix_find_str_len : Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString "str_len") = some 59 := by
  decide +kernel

theorem posix_find_str_len_fd :
    Genv.findFunctPtr (globalenvC p).genvGenv 59 =
      some (CFundef.Internal fn_str_len) := by
  have h1 : (Klean.Testing.Posix.p).progDefs = Klean.Testing.PosixSrc.defs := by
    unfold Klean.Testing.Posix.p Klean.Testing.PosixSrc.types
    rfl
  have h2 : (Klean.Testing.Posix.p).progPublic = Klean.Testing.PosixSrc.pub := by
    unfold Klean.Testing.Posix.p Klean.Testing.PosixSrc.types
    rfl
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [h1, h2, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, Klean.Testing.PosixSrc.defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd_str_len : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "str_len") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_str_len := by
  intro b fd' hb hf
  rw [posix_find_str_len] at hb
  cases hb
  rw [posix_find_str_len_fd] at hf
  cases hf
  rfl

/-- `str_len` returns the length of the NUL-terminated string (under `libcMini`). -/
theorem strlen_pre_nonvacuous :
    ∃ (args : List Val) (x : Nat), strlenCallSpec.Pre LibcStrlen.memA args x := by
  refine ⟨[Val.Vptr 1 0], 1, 1, 0, rfl, ?_⟩
  exact ((LibcStrlen.scan_zero_iff _ _ _ _ _).mp LibcStrlen.memA_scan).1

theorem str_len_spec :
    CSem_fun_spec_holds LocalStore.libcMini p "str_len" strlenCallSpec.Pre strlenCallSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK posix_wf posix_check_p LocalStore.libcMini_hides hfd_str_len strlen_specOK

/-- `str_len` is free of undefined behaviour (under `libcMini`). -/
theorem str_len_safe :
    CSem_fun_safe LocalStore.libcMini p "str_len" strlenCallSpec.Pre :=
  AnyClient.fun_safe_of_specOK posix_wf posix_check_p LocalStore.libcMini_hides hfd_str_len strlen_specOK

end Klean.Posix
