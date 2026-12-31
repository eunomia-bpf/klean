import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Tactics.BitArith
import Klean.Tactics.StructField
import Klean.Testing.DynptrSetSizeSrc
import Klean.Testing.DynptrSetSizeProg
import Klean.Testing.RingbufTotalSrc
import Klean.Testing.RingbufTotalProg
import Klean.Testing.RingbufHdrWriteSrc
import Klean.Testing.RingbufHdrWriteProg
import Klean.Testing.DynptrSetSrc
import Klean.Testing.DynptrSetProg

/-!
Universal-input WP proofs using `Klean.Tactics`.  These replace concrete-value
single-point specs by specs quantified over arbitrary 32/64-bit inputs while
the C bodies remain the extracted unmodified kernel helpers.
-/
namespace Klean.Universal

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Tactics

/-! ## `bpf_dynptr_set_size_bits` -/

namespace SetSize
open Klean.Testing.DynptrSetSizeSrc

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

theorem cast_l2i (m : Mem) (v : Wrd 64) :
    semCast (Val.Vlong v) T3 T2 m =
      some (Val.Vint (Wrd.repr 32 (Wrd.unsigned v))) := by
  unfold semCast classifyCast
  simp only [typeconv, T2, T3, CType.removeAttributes, CType.changeAttributes, noattr,
    Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

theorem not_mask (m : Mem) (a : Wrd 32) :
    semUnaryOperation .Onotint (Val.Vint a) T2 m = some (Val.Vint (Wrd.not a)) := by
  unfold semUnaryOperation semNotint
  have hc : classifyNotint T2 = NotintCase.i Signedness.Unsigned := rfl
  simp only [hc]

/-- Universal spec: for arbitrary `size` and `new_size`, keeps `size`'s top
bits and installs the low 32 bits of `new_size`. -/
def setSizeUSpec : Spec.{0} where
  X := Wrd 32 × Wrd 64
  Pre := fun _ args x =>
    ∃ sz ns, args = [Val.Vint sz, Val.Vlong ns] ∧ x = (sz, ns)
  Post := fun x _ _ t v _ => t = E0 ∧
    v = Val.Vint (Wrd.or (Wrd.repr 32 (Wrd.unsigned x.2))
      (Wrd.and x.1 (Wrd.not (Wrd.repr 32 16777215))))

theorem setSizeU_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, setSizeUSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_dynptr_set_size_bits) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (setSizeUSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_dynptr_set_size_bits) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨sz, ns, hargs, rfl⟩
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

theorem setSizeU_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_dynptr_set_size_bits)
      (setSizeUSpec.full (globalenvC p) (CFundef.Internal fn_bpf_dynptr_set_size_bits)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (setSizeU_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem setSizeU_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_dynptr_set_size_bits" setSizeUSpec.Pre setSizeUSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (setSizeU_specOK S hS)

theorem setSizeU_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_dynptr_set_size_bits" setSizeUSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (setSizeU_specOK S hS)

end SetSize

/-! ## `ringbuf_total_data_sz` -/

namespace Total
open Klean.Testing.RingbufTotalSrc

abbrev pT : CsyntaxProgram := Klean.Testing.RingbufTotal.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufTotalSrc.firstUnused pT := by decide +kernel
theorem check_p : LocalStore.checkProgram pT = true := by decide +kernel

theorem pT_defs : pT.progDefs = defs := by
  unfold pT Klean.Testing.RingbufTotal.p Klean.Testing.RingbufTotalSrc.types
  rfl
theorem pT_pub : pT.progPublic = pub := by
  unfold pT Klean.Testing.RingbufTotal.p Klean.Testing.RingbufTotalSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC pT).genvGenv
    (NameIdent.ofString "ringbuf_total_data_sz") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [pT_defs, pT_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC pT).genvGenv 57 =
    some (CFundef.Internal fn_ringbuf_total_data_sz) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [pT_defs, pT_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC pT).genvGenv
    (NameIdent.ofString "ringbuf_total_data_sz") = some b →
    Genv.findFunctPtr (globalenvC pT).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_ringbuf_total_data_sz := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1],
    coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 }

theorem p_ce : pT.progCompEnv = PTree.set 91624399013057984075 co1 PTree.empty := by
  unfold pT Klean.Testing.RingbufTotal.p Klean.Testing.RingbufTotalSrc.types
  rfl

theorem co_ok : (globalenvC pT).genvCenv.get 91624399013057984075 = some co1 := by
  show pT.progCompEnv.get _ = _
  rw [p_ce]
  simp only [PTree.get_set_same (by decide : 1 ≤ (91624399013057984075 : Positive))]

theorem field_mask_off : fieldOffset (globalenvC pT).genvCenv 22135446
    [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1] =
    .OK (0, Bitfield.Full) := by rfl


theorem add_u64_u32 (m : Mem) (a : Wrd 64) :
    semBinaryOperation (globalenvC pT).genvCenv BinaryOperation.Oadd
      (Val.Vlong a) T0 (Val.Vint (Wrd.repr 32 1)) T1 m =
      some (Val.Vlong (Wrd.add a (Wrd.repr 64 1))) := by
  unfold semBinaryOperation semAdd
  have hc : classifyAdd T0 T1 = AddCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith T0 T1 = BinarithCase.l Signedness.Unsigned := rfl
  have h1 : semCast (Val.Vlong a) T0 (binarithType (BinarithCase.l Signedness.Unsigned)) m = some (Val.Vlong a) := by
    unfold semCast classifyCast; simp only [T0, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]; rfl
  have h2 : semCast (Val.Vint (Wrd.repr 32 1)) T1 (binarithType (BinarithCase.l Signedness.Unsigned)) m =
      some (Val.Vlong (Wrd.repr 64 1)) := by
    unfold semCast classifyCast
    simp only [T0, T1, typeconv, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
    simp only [castIntLong, Wrd.repr, Wrd.unsigned]
    rfl
  simp only [hb, h1, h2]

theorem cast_ret (m : Mem) (a : Wrd 64) :
    semCast (Val.Vlong a) T0 T4 m = some (Val.Vint (Wrd.repr 32 (Wrd.unsigned a))) := by
  unfold semCast classifyCast
  simp only [T0, T4, typeconv, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

def totalUSpec : Spec.{0} where
  X := Wrd 64
  Pre := fun m args x =>
    ∃ b ofs, args = [Val.Vptr b ofs] ∧ b < m.nextblock ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (Val.Vlong x)
  Post := fun x _ _ t v _ => t = E0 ∧
    v = Val.Vint (Wrd.repr 32 (Wrd.unsigned (Wrd.add x (Wrd.repr 64 1))))

theorem totalU_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC pT)) :
    ∀ m args x, totalUSpec.Pre m args x → Flat (globalenvC pT)
      (CFundef.Internal fn_ringbuf_total_data_sz) m args → ∀ n,
      Wp (c := { S := S, p := pT, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (totalUSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_ringbuf_total_data_sz) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hmask⟩
  subst hargs
  apply wp_entry_loc (f := fn_ringbuf_total_data_sz)
  · show entryCheck (globalenvC pT).genvCenv fn_ringbuf_total_data_sz = true; decide
  · show frameCheck (globalenvC pT).genvCenv fn_ringbuf_total_data_sz = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ringbuf_total_data_sz
    have hu := Klean.Tactics.frame_mem_eq hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hm₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned ofs) = some (Val.Vlong x) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hmask
    have hget : e.get 4827 = some (m.nextblock + 0, T15) := by
      have h := hL.get (x := 4827) (ty := T15) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_ringbuf_total_data_sz 4827 = 0 := by rfl
      simpa [hidx] using h
    have hvs0 : (entryVals fn_ringbuf_total_data_sz [Val.Vptr b ofs])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have harg0 := ev_frame hL.frame hget (by decide) (by rfl) (by rfl) (by rfl) hvs0
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC pT) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC pT) e m₂
        (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) 22135446 T0) b
        (Ptrofs.add ofs (Ptrofs.repr 0)) .Full :=
      Klean.Tactics.lv_field_at hd0 rfl co_ok field_mask_off
    have hpz : Ptrofs.add ofs (Ptrofs.repr 0) = ofs := by
      rw [show Ptrofs.repr 0 = 0#64 from rfl]
      simp [Ptrofs.add, Wrd.add]
    have hmaskE : Cstrategy.EvalSimpleRvalue (globalenvC pT) e m₂
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) 22135446 T0) T0)
        (Val.Vlong x) :=
      (by
        have hl0' : Cstrategy.EvalSimpleLvalue (globalenvC pT) e m₂
            (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) 22135446 T0) b ofs .Full := by
          rw [← hpz]; exact hl0
        exact ev_load hl0' rfl rfl rfl (by simpa [Mem.loadv] using hm₂))
    have haddE : Cstrategy.EvalSimpleRvalue (globalenvC pT) e m₂
        (Expr.Ebinop BinaryOperation.Oadd
          (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) 22135446 T0) T0)
          (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T1) T4) (Val.Vlong (Wrd.add x (Wrd.repr 64 1))) :=
      ev_binop hmaskE (ev_val _ _) (add_u64_u32 m₂ x)
    csp_steps
    csp_simple
    csp_ret
    intro m' h1 h2
    exact ⟨rfl, rfl⟩


theorem totalU_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S pT (CFundef.Internal fn_ringbuf_total_data_sz)
      (totalUSpec.full (globalenvC pT) (CFundef.Internal fn_ringbuf_total_data_sz)) :=
  specOK_of_wp (c := { S := S, p := pT, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (totalU_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem totalU_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S pT "ringbuf_total_data_sz" totalUSpec.Pre totalUSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (totalU_specOK S hS)

theorem totalU_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S pT "ringbuf_total_data_sz" totalUSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (totalU_specOK S hS)


end Total

/-! ## `ringbuf_write_hdr` -/

namespace HdrWrite
open Klean.Testing.RingbufHdrWriteSrc

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP LocalStore
open Klean.Testing.RingbufHdrWriteSrc
abbrev p : CsyntaxProgram := Klean.Testing.RingbufHdrWrite.p
theorem ptrofs_add_zero (ofs : Ptrofs) : Ptrofs.add ofs (Ptrofs.repr 0) = ofs := by
  rw [show Ptrofs.repr 0 = 0#64 from rfl]
  simp [Ptrofs.add, Wrd.add]

theorem wf : VerifierWF.Wf Klean.Testing.RingbufHdrWriteSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel
def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0],
    coAttr := noattr, coSizeof := 8, coAlignof := 4, coRank := 0 }
theorem p_ce : p.progCompEnv = PTree.set 1764209875132809405347198539 co1 PTree.empty := by
  unfold p Klean.Testing.RingbufHdrWrite.p Klean.Testing.RingbufHdrWriteSrc.types
  rfl
theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufHdrWrite.p Klean.Testing.RingbufHdrWriteSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufHdrWrite.p Klean.Testing.RingbufHdrWriteSrc.types
  rfl
theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_write_hdr") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel
theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_ringbuf_write_hdr) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]
theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_write_hdr") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_ringbuf_write_hdr := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl
theorem co_ok : (globalenvC p).genvCenv.get 1764209875132809405347198539 = some co1 := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp only [PTree.get_set_same (by decide : 1 ≤ (1764209875132809405347198539 : Positive))]
theorem field_len_off : fieldOffset (globalenvC p).genvCenv 357269
    [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0] =
    .OK (0, Bitfield.Full) := by rfl
theorem field_goff_off : fieldOffset (globalenvC p).genvCenv 85083808793
    [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0] =
    .OK (4, Bitfield.Full) := by rfl

theorem u_mask (m : Mem) (a b : Wrd 32) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oor (Val.Vint a) T0
      (Val.Vint b) T0 m = some (Val.Vint (Wrd.or a b)) :=
  Klean.Tactics.or_u32 _ m a b

theorem shl31u (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oshl
      (Val.Vint (Wrd.repr 32 1)) T0 (Val.Vint (Wrd.repr 32 31)) T7 m =
      some (Val.Vint (Wrd.repr 32 2147483648)) := by
  unfold semBinaryOperation semShl semShift
  simp only [classifyShift, typeconv, T0, T7, T8, CType.removeAttributes,
    CType.changeAttributes, noattr]
  have hlt : (Wrd.repr 32 31).ltu (Wrd.iwordsize 32) = true := by decide
  simp only [hlt, ite_true]
  have hv : (Wrd.repr 32 1).shl (Wrd.repr 32 31) = Wrd.repr 32 2147483648 := by decide
  simp only [hv]

/-- Universal spec: for arbitrary `hdr`, `size`, `pg_off`, publishes
`size | (1 << 31)` and `pg_off` into the two header fields. -/
def hdrSpec : Spec.{0} where
  X := Wrd 32 × Wrd 32
  Pre := fun m args x =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2] ∧
      b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned ofs) = some (Val.Vint (Wrd.repr 32 0)) ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) =
        some (Val.Vint (Wrd.repr 32 0)) ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned ofs) .Writable = true ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4)))
        .Writable = true ∧
      Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4)) = Ptrofs.unsigned ofs + 4
  Post := fun x _ _ t v m' => t = E0 ∧
    v = Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)) ∧
    ∃ b ofs, Mem.load .Mint32 m' b (Ptrofs.unsigned ofs) =
        some (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) ∧
      Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) =
        some (Val.Vint x.2)

theorem cast_u32_id' (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) T0 T0 m = some (Val.Vint v) :=
  Klean.Tactics.cast_u32_id m v

theorem hdr_or (m : Mem) (a : Wrd 32) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oor
      (Val.Vint a) T0 (Val.Vint (Wrd.repr 32 2147483648)) T0 m =
      some (Val.Vint (Wrd.or a (Wrd.repr 32 2147483648))) :=
  Klean.Tactics.or_u32 _ m a (Wrd.repr 32 2147483648)

theorem hdr_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, hdrSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_ringbuf_write_hdr) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (hdrSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_ringbuf_write_hdr) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hlen0, hgoff0, hvalen, hvago, hofs4⟩
  subst hargs
  apply wp_entry_loc (f := fn_ringbuf_write_hdr)
  · show entryCheck (globalenvC p).genvCenv fn_ringbuf_write_hdr = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_ringbuf_write_hdr = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ringbuf_write_hdr
    have hu := Klean.Tactics.frame_mem_eq (p := p) (f := fn_ringbuf_write_hdr) (e := e) (m := m) (m₂ := m₂) hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hu_caller : Mem.UnchangedOn (fun b' _ => b' < m.nextblock) m m₂ := hu
    -- parameter values and the header pointer
    have hget_hdr : e.get 373585 = some (m.nextblock + 0, T15) := by
      have h := hL.get (x := 373585) (ty := T15) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_ringbuf_write_hdr 373585 = 0 := by rfl
      simpa [hidx] using h
    have hget_size : e.get 20591772 = some (m.nextblock + 1, T0) := by
      have h := hL.get (x := 20591772) (ty := T0) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_ringbuf_write_hdr 20591772 = 1 := by rfl
      simpa [hidx] using h
    have hget_goff : e.get 85083808793 = some (m.nextblock + 2, T0) := by
      have h := hL.get (x := 85083808793) (ty := T0) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_ringbuf_write_hdr 85083808793 = 2 := by rfl
      simpa [hidx] using h
    have hvs0 : (entryVals fn_ringbuf_write_hdr
        [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have hvs1 : (entryVals fn_ringbuf_write_hdr
        [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2])[1]? =
        some (some (Val.Vint x.1)) := by rfl
    have hvs2 : (entryVals fn_ringbuf_write_hdr
        [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2])[2]? =
        some (some (Val.Vint x.2)) := by rfl
    have harg_hdr : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 373585 T15) T15) (Val.Vptr b ofs) :=
      ev_frame hL.frame hget_hdr (by decide) (by rfl) (by rfl) (by rfl) hvs0
    have harg_size : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 20591772 T0) T0) (Val.Vint x.1) :=
      ev_frame hL.frame hget_size (by decide) (by rfl) (by rfl) (by rfl) hvs1
    have harg_goff : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 85083808793 T0) T0) (Val.Vint x.2) :=
      ev_frame hL.frame hget_goff (by decide) (by rfl) (by rfl) (by rfl) hvs2
    -- `new_len = size | (1 << 31)`
    have hsh31 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T0)
          (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T0) (Val.Vint (Wrd.repr 32 2147483648)) :=
      ev_binop (ev_val _ _) (ev_val _ _) (shl31u m₂)
    have hor : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oor (.Evalof (.Evar 20591772 T0) T0)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T0)
            (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T0) T0)
        (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) :=
      ev_binop harg_size hsh31 (hdr_or m₂ x.1)
    csp_steps
    csp_set
    intro m1 hL1
    -- store 1: hdr->len = new_len (offset 0)
    have hu1 : Mem.UnchangedOn (fun b' _ => b' < m.nextblock) m m1 := Klean.Tactics.frame_mem_eq (p := p) (f := fn_ringbuf_write_hdr) (e := e) (m := m) (m₂ := m1) hL1
    have hget_hdr1 : e.get 373585 = some (m.nextblock + 0, T15) := by
      have h := hL1.get (x := 373585) (ty := T15) (by decide) (by rfl) (by rfl)
      change e.get 373585 = some (m.nextblock + 0, T15) at h
      exact h
    have harg_hdr1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Evar 373585 T15) T15) (Val.Vptr b ofs) :=
      ev_frame hL1.frame hget_hdr1 (by decide) (by rfl) (by rfl) (by rfl) hvs0
    have hd1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg_hdr1
      · rfl
      · rfl
      · rfl
    have hlv_all : ∀ (fid : Ident) (ft : CType) (boat : Int)
        (hoff : fieldOffset (globalenvC p).genvCenv fid
          [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0] =
          .OK (boat, Bitfield.Full)),
        Cstrategy.EvalSimpleLvalue (globalenvC p) e m1
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) fid ft) b
          (Ptrofs.add ofs (Ptrofs.repr boat)) .Full := by
      intro fid ft boat hoff
      apply lv_field
      · exact hd1
      · rfl
      · exact co_ok
      · exact hoff
    have hnewE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Evar 5993995568023 T0) T0) (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) := by
      have hget_nl : e.get 5993995568023 = some (m.nextblock + 3, T0) := by
        have h := hL1.get (x := 5993995568023) (ty := T0) (by decide) (by rfl) (by rfl)
        change e.get 5993995568023 = some (m.nextblock + 3, T0) at h
        exact h
      have hvs_nl : (((entryVals fn_ringbuf_write_hdr
          [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2]).set
          (idx fn_ringbuf_write_hdr 5993995568023)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)))))))[idx fn_ringbuf_write_hdr 5993995568023]? =
          some (some (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)))) := by
        rw [show idx fn_ringbuf_write_hdr 5993995568023 = 3 from rfl]
        rw [List.getElem?_set_self]
        · rfl
        · have hl : (entryVals fn_ringbuf_write_hdr
              [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2]).length = 4 := by
            simp only [entryVals, fn_ringbuf_write_hdr]
            rfl
          rw [hl]; decide
      exact ev_frame hL1.frame hget_nl (by decide) (by rfl) (by rfl) (by rfl) hvs_nl
    -- store 1 through the field at offset 0
    have hlv1_0 := hlv_all 357269 T0 0 field_len_off
    rw [ptrofs_add_zero] at hlv1_0
    have hva1 : Mem.validAccess m1 .Mint32 b (Ptrofs.unsigned ofs) .Writable = true := by
      have h := hvalen
      simp only [Mem.validAccess] at h ⊢
      rw [Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      rw [LibMem.rangePerm_iff]
      intro o h1 h2
      have hmp := (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
      have h2' := hu1.perm b o .Cur .Writable (by exact hbnd) hbval
      rw [← h2']
      exact hmp
    obtain ⟨m2, hst2⟩ := LibMem.store_exists_of_validAccess hva1
      (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)))
    have hcast : semCast (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) T0 T0 m1 =
        some (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) := Klean.Tactics.cast_u32_id m1 _
    have hstorev : Mem.storev .Mint32 m1 (Val.Vptr b ofs)
        (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) = some m2 := by
      simpa [Mem.storev] using hst2
    have hasg : AssignLoc (globalenvC p) T0 m1 b ofs .Full
        (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) E0 m2 (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) := by
      apply AssignLoc.assign_loc_value
      · rfl
      · rfl
      · exact hstorev
    have hfind1 : Exec.findRedex .RV
        (Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
          (.Evalof (.Evar 5993995568023 T0) T0) T0) =
        some ((fun x => x), Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
          (.Evalof (.Evar 5993995568023 T0) T0) T0) := rfl
    apply wp_det det_val_do
    apply wp_det det_skip_seq
    apply wp_det det_seq
    apply wp_det det_do
    apply wp_assign_at (a := Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
          (.Evalof (.Evar 5993995568023 T0) T0) T0) (C := fun x => x)
      (l := .Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
      (r := .Evalof (.Evar 5993995568023 T0) T0) (ty := T0)
      (b := b) (ofs := ofs) (bf := .Full)
      (v := Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) (v1 := Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)))
      (m' := m2) (v' := Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)))
      (Q := hdrSpec.Post x [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2] m)
      (n := n) (t := E0)
      (k := (Cont.Kseq ((Statement.Sdo
        ((((((Expr.Evar 373585 T15).Evalof T15).Ederef T14).Evalof T14).Efield 85083808793 T0).Eassign
          ((Expr.Evar 85083808793 T0).Evalof T0) T0)).Ssequence
        (Statement.Sreturn (some ((Expr.Evar 5993995568023 T0).Evalof T0)))) Cont.Kstop).Kdo)
      (e := e) (f := fn_ringbuf_write_hdr)
    · exact hfind1
    · exact hlv1_0
    · exact hnewE
    · exact hcast
    · exact hasg
    · rfl
    · rfl
    · have hpos : 1 ≤ b := by
        have h := hvalen
        simp only [Mem.validAccess, Bool.and_eq_true] at h
        have hsize : 0 < MemoryChunk.Mint32.size := by decide
        exact hflat.1.block_pos_of_perm (Mem.rangePerm_first (by omega) h.1)
      have hlt : b < m.nextblock := of_decide_eq_true (by simpa [Mem.validBlock] using hbval)
      have hL2 : Loc (globalenvC p) fn_ringbuf_write_hdr e m
          (fun b' o' => (fun _ _ => False) b' o' ∨ b' = b ∧ Ptrofs.unsigned ofs ≤ o' ∧
            o' < Ptrofs.unsigned ofs + MemoryChunk.Mint32.size) m2 _ :=
        loc_store_caller hL1 hst2 hpos hlt
      csp_steps
      -- store 2: hdr->pg_off = pg_off (offset 4)
      have hget_hdr2 : e.get 373585 = some (m.nextblock + 0, T15) := by
        have h := hL2.get (x := 373585) (ty := T15) (by decide) (by rfl) (by rfl)
        change e.get 373585 = some (m.nextblock + 0, T15) at h
        exact h
      have harg_hdr2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 373585 T15) T15) (Val.Vptr b ofs) :=
        ev_frame hL2.frame hget_hdr2 (by decide) (by rfl) (by rfl) (by rfl) hvs0
      have hd2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) (Val.Vptr b ofs) := by
        apply ev_copy
        · apply lv_deref; exact harg_hdr2
        · rfl
        · rfl
        · rfl
      have hgoffE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 85083808793 T0) T0) (Val.Vint x.2) :=
        ev_frame hL2.frame (by
          have h := hL2.get (x := 85083808793) (ty := T0) (by decide) (by rfl) (by rfl)
          change e.get 85083808793 = some (m.nextblock + 2, T0) at h
          exact h) (by decide) (by rfl) (by rfl) (by rfl) hvs2
      have hlv2_4 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m2
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0) b
          (Ptrofs.add ofs (Ptrofs.repr 4)) .Full := by
        apply lv_field
        · exact hd2
        · rfl
        · exact co_ok
        · exact field_goff_off
      have hva2 : Mem.validAccess m2 .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4)))
          .Writable = true := by
        have h := hvago
        simp only [Mem.validAccess] at h ⊢
        rw [Bool.and_eq_true] at h ⊢
        refine ⟨?_, h.2⟩
        rw [LibMem.rangePerm_iff]
        intro o h1 h2
        have hmp := (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
        have h2' : Mem.perm m1 b o .Cur .Writable = Mem.perm m b o .Cur .Writable :=
          (hu1.perm b o .Cur .Writable (by exact hbnd) hbval).symm
        have h3' : Mem.perm m2 b o .Cur .Writable = Mem.perm m1 b o .Cur .Writable := by
          rw [Mem.perm_store hst2]
        rw [h3', h2']
        exact hmp
      obtain ⟨m3, hst3⟩ := LibMem.store_exists_of_validAccess hva2
        (Val.Vint x.2)
      have hcast3 : semCast (Val.Vint x.2) T0 T0 m2 =
          some (Val.Vint x.2) := Klean.Tactics.cast_u32_id m2 _
      have hstorev3 : Mem.storev .Mint32 m2 (Val.Vptr b (Ptrofs.add ofs (Ptrofs.repr 4)))
          (Val.Vint x.2) = some m3 := by
        simpa [Mem.storev] using hst3
      have hasg3 : AssignLoc (globalenvC p) T0 m2 b (Ptrofs.add ofs (Ptrofs.repr 4))
          .Full (Val.Vint x.2) E0 m3 (Val.Vint x.2) := by
        apply AssignLoc.assign_loc_value
        · rfl
        · rfl
        · exact hstorev3
      have hfind3 : Exec.findRedex .RV
          (Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0)
            (.Evalof (.Evar 85083808793 T0) T0) T0) =
          some ((fun x => x), Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0)
            (.Evalof (.Evar 85083808793 T0) T0) T0) := rfl
      apply wp_assign_at (a := Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0)
            (.Evalof (.Evar 85083808793 T0) T0) T0) (C := fun x => x)
        (l := .Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0)
        (r := .Evalof (.Evar 85083808793 T0) T0) (ty := T0)
        (b := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 4)) (bf := .Full)
        (v := Val.Vint x.2) (v1 := Val.Vint x.2)
        (m' := m3) (v' := Val.Vint x.2)
        (Q := hdrSpec.Post x [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2] m)
        (n := n) (t := E0) (k := (Cont.Kseq (Statement.Sreturn (some ((Expr.Evar 5993995568023 T0).Evalof T0))) Cont.Kstop).Kdo)
        (e := e) (f := fn_ringbuf_write_hdr)
      · exact hfind3
      · exact hlv2_4
      · exact hgoffE
      · exact hcast3
      · exact hasg3
      · rfl
      · rfl
      · csp_steps
        have hL3 := loc_store_caller hL2 hst3 hpos hlt
        have hget_nl : e.get 5993995568023 = some (m.nextblock + 3, T0) := by
          have h := hL2.get (x := 5993995568023) (ty := T0) (by decide) (by rfl) (by rfl)
          change e.get 5993995568023 = some (m.nextblock + 3, T0) at h
          exact h
        have hvs_nl : (((entryVals fn_ringbuf_write_hdr
            [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2]).set
            (idx fn_ringbuf_write_hdr 5993995568023)
            (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)))))))[idx fn_ringbuf_write_hdr 5993995568023]? =
            some (some (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)))) := by
          rw [show idx fn_ringbuf_write_hdr 5993995568023 = 3 from rfl]
          rw [List.getElem?_set_self]
          · rfl
          · have hl : (entryVals fn_ringbuf_write_hdr
                [Val.Vptr b ofs, Val.Vint x.1, Val.Vint x.2]).length = 4 := by
              simp only [entryVals, fn_ringbuf_write_hdr]
              rfl
            rw [hl]; decide
        have hnlE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m3
            (.Evalof (.Evar 5993995568023 T0) T0) (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) :=
          ev_frame hL3.frame hget_nl (by decide) (by rfl) (by rfl) (by rfl) hvs_nl
        apply wp_simple (r := .Evalof (.Evar 5993995568023 T0) T0)
          (v := Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648)))
        · rfl
        · intro _ _ h; cases h
        · exact hnlE
        csp_ret
        intro mf h1 h2
        refine ⟨rfl, rfl, b, ofs, ?_, ?_⟩
        · have hload : Mem.load .Mint32 m2 b (Ptrofs.unsigned ofs) =
              some (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) := by
            have h := Mem.load_store_same (chunk := .Mint32) (m := m1) (m' := m2)
              (b := b) (ofs := Ptrofs.unsigned ofs)
              (v := Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) hpos hst2
            simpa [Val.loadResult] using h
          have hload3 : Mem.load .Mint32 m3 b (Ptrofs.unsigned ofs) =
              some (Val.Vint (Wrd.or x.1 (Wrd.repr 32 2147483648))) :=
            Mem.load_store_other (storeChunk := .Mint32) (loadChunk := .Mint32)
              (m := m2) (m' := m3) hpos hst3 hload (by
                right; left
                rw [hofs4]
                have hsz : MemoryChunk.Mint32.size = 4 := rfl
                omega)
          have hb3 : Mem.validBlock m3 b = true := by
            rw [Mem.validBlock_store hst3, Mem.validBlock_store hst2]
            exact Mem.validBlock_unchangedOn hu1 hbval
          exact Mem.load_unchangedOn h2 hb3 (fun o _ _ => hbnd) hload3
        · have hload3 : Mem.load .Mint32 m3 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) =
              some (Val.Vint x.2) := by
            have h := Mem.load_store_same (chunk := .Mint32) (m := m2) (m' := m3)
              (b := b) (ofs := (Ptrofs.add ofs (Ptrofs.repr 4)).unsigned)
              (v := Val.Vint x.2) hpos hst3
            simpa [Val.loadResult] using h
          have hb3 : Mem.validBlock m3 b = true := by
            rw [Mem.validBlock_store hst3, Mem.validBlock_store hst2]
            exact Mem.validBlock_unchangedOn hu1 hbval
          exact Mem.load_unchangedOn h2 hb3 (fun o _ _ => hbnd) hload3



theorem hdr_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_ringbuf_write_hdr)
      (hdrSpec.full (globalenvC p) (CFundef.Internal fn_ringbuf_write_hdr)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (hdr_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem hdr_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "ringbuf_write_hdr" hdrSpec.Pre hdrSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (hdr_specOK S hS)

theorem hdr_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "ringbuf_write_hdr" hdrSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (hdr_specOK S hS)


end HdrWrite

/-! ## `bpf_dynptr_set_type` -/

namespace DynptrType
open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP LocalStore
open Klean.Testing.DynptrSetSrc
abbrev p : CsyntaxProgram := Klean.Testing.DynptrSet.p
theorem wf : VerifierWF.Wf Klean.Testing.DynptrSetSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel
def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2],
    coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 }
theorem p_ce : p.progCompEnv = PTree.set 1691052651032045018074904139 co1 PTree.empty := by
  unfold p Klean.Testing.DynptrSet.p Klean.Testing.DynptrSetSrc.types
  rfl
theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.DynptrSet.p Klean.Testing.DynptrSetSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.DynptrSet.p Klean.Testing.DynptrSetSrc.types
  rfl
theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_set_type") = some 58 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel
theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 58 =
    some (CFundef.Internal fn_bpf_dynptr_set_type) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]
theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_set_type") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_dynptr_set_type := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl
theorem co_ok : (globalenvC p).genvCenv.get 1691052651032045018074904139 = some co1 := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp only [PTree.get_set_same (by decide : 1 ≤ (1691052651032045018074904139 : Positive))]
theorem field_size_off : fieldOffset (globalenvC p).genvCenv 20591772
    [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2] =
    .OK (8, Bitfield.Full) := by rfl

theorem shl31 (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oshl
      (Val.Vint (Wrd.repr 32 1)) T2 (Val.Vint (Wrd.repr 32 31)) T7 m =
      some (Val.Vint (Wrd.repr 32 2147483648)) := by
  unfold semBinaryOperation semShl semShift
  simp only [classifyShift, typeconv, T2, T7, T4, CType.removeAttributes,
    CType.changeAttributes, noattr]
  have hlt : (Wrd.repr 32 31).ltu (Wrd.iwordsize 32) = true := by decide
  simp only [hlt, ite_true]
  have hv : (Wrd.repr 32 1).shl (Wrd.repr 32 31) = Wrd.repr 32 2147483648 := by decide
  simp only [hv]

theorem cast_l2i (m : Mem) (v : Wrd 64) :
    semCast (Val.Vlong v) T3 T2 m =
      some (Val.Vint (Wrd.repr 32 (Wrd.unsigned v))) :=
  Klean.Tactics.cast_u64_to_u32 m v

theorem not_mask (m : Mem) (a : Wrd 32) :
    semUnaryOperation .Onotint (Val.Vint a) T2 m = some (Val.Vint (Wrd.not a)) := by
  unfold semUnaryOperation semNotint
  have hc : classifyNotint T2 = NotintCase.i Signedness.Unsigned := rfl
  simp only [hc]

/-- Universal spec: for any `size` and `type`, installs `(type << 28) | (size & ~0xFFFFFF)`
into `ptr->size` (i.e. keeps low bits and sets the type field). -/
def typeUSpec : Spec.{0} where
  X := Wrd 32 × Wrd 32
  Pre := fun m args x =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vint x.2] ∧ b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint x.1) ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
        .Writable = true
  Post := fun x _ _ t v m' => t = E0 ∧ v = Val.Vundef ∧
    ∃ b ofs, Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
      some (Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28))))

theorem dynTypeU_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, typeUSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_dynptr_set_type) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (typeUSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_dynptr_set_type) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hsize, hwritable⟩
  subst hargs
  apply wp_entry_loc (f := fn_bpf_dynptr_set_type)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_dynptr_set_type = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_dynptr_set_type = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_dynptr_set_type
    have hu := Klean.Tactics.frame_mem_eq (p := p) (f := fn_bpf_dynptr_set_type) (e := e) (m := m) (m₂ := m₂) hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    csp_steps
    have hj0 : 0 < (WP.decls fn_bpf_dynptr_set_type).length := by decide
    have ht0 : (WP.decls fn_bpf_dynptr_set_type)[0].2 = T15 := by rfl
    have hget := hL.get (show idx fn_bpf_dynptr_set_type 374617 <
        (WP.decls fn_bpf_dynptr_set_type).length from by decide)
      (by rfl) (show (WP.decls fn_bpf_dynptr_set_type)[idx fn_bpf_dynptr_set_type 374617].2 = T15 from by rfl)
    have hidx : idx fn_bpf_dynptr_set_type 374617 = 0 := by rfl
    have hlv : e.get 374617 = some (m.nextblock + 0, T15) := by simpa [hidx] using hget
    have hvs : (entryVals fn_bpf_dynptr_set_type
        [Val.Vptr b ofs, Val.Vint x.2])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have harg0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂ (.Evalof (.Evar 374617 T15) T15) (Val.Vptr b ofs) :=
      ev_frame (e := e) (f := fn_bpf_dynptr_set_type) (m := m₂) (nb := m.nextblock) (vs := entryVals fn_bpf_dynptr_set_type [Val.Vptr b ofs, Val.Vint x.2]) (x := 374617) (ty := T15) (j := 0) (chunk := MemoryChunk.Mptr) hL.frame hlv (by decide) ht0 (by rfl) (by rfl) (by simpa using hvs)
    -- second parameter `type`
    have hget1 := hL.get (show idx fn_bpf_dynptr_set_type 20551837 <
        (WP.decls fn_bpf_dynptr_set_type).length from by decide)
      (by rfl) (show (WP.decls fn_bpf_dynptr_set_type)[idx fn_bpf_dynptr_set_type 20551837].2 = T2 from by rfl)
    have hidx1 : idx fn_bpf_dynptr_set_type 20551837 = 1 := by rfl
    have hlv1 : e.get 20551837 = some (m.nextblock + 1, T2) := by simpa [hidx1] using hget1
    have hvst : (entryVals fn_bpf_dynptr_set_type
        [Val.Vptr b ofs, Val.Vint x.2])[1]? =
        some (some (Val.Vint x.2)) := by rfl
    have harg1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 20551837 T2) T2) (Val.Vint x.2) :=
      ev_frame (e := e) (f := fn_bpf_dynptr_set_type) (m := m₂) (nb := m.nextblock)
        (vs := entryVals fn_bpf_dynptr_set_type [Val.Vptr b ofs, Val.Vint x.2])
        hL.frame hlv1 (by decide) (show (WP.decls fn_bpf_dynptr_set_type)[1].2 = T2 from by rfl)
        (chunk := MemoryChunk.Mint32) (by rfl) (by rfl) hvst
    have hs₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint x.1) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hsize
    have hva : Mem.validAccess m₂ .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
        .Writable = true := by
      have h := hwritable
      simp only [Mem.validAccess] at h ⊢
      rw [Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      rw [LibMem.rangePerm_iff]
      intro o h1 h2
      have hp := hu.perm b o .Cur .Writable (by exact hbnd) hbval
      rw [← hp]
      exact (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
    have hptrE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
          20591772 T2) T2) (Val.Vint x.1) := by
      have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
          (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14) (Val.Vptr b ofs) := by
        apply ev_copy
        · apply lv_deref; exact harg0
        · rfl
        · rfl
        · rfl
      have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
            20591772 T2) b (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
        apply lv_field
        · exact hd0
        · rfl
        · exact co_ok
        · exact field_size_off
      exact ev_load hl0 rfl rfl rfl (by simpa [Mem.loadv] using hs₂)
    have hsh : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oshl (Expr.Evalof (Expr.Evar 20551837 T2) T2)
          (Expr.Eval (Val.Vint (Wrd.repr 32 28)) T7) T2)
        (Val.Vint (Wrd.shl x.2 (Wrd.repr 32 28))) :=
      ev_binop harg1 (ev_val _ _) (Klean.Tactics.shl_u32 _ m₂ x.2 (Wrd.repr 32 28) (by decide))
    have hor : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Evalof (Expr.Evar 20551837 T2) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 28)) T7) T2) T2)
        (Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28)))) :=
      ev_binop hptrE hsh (Klean.Tactics.or_u32 _ m₂ x.1 _)
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
        (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
          20591772 T2) b (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
      apply lv_field
      · exact hd0
      · rfl
      · exact co_ok
      · exact field_size_off
    have hex := LibMem.store_exists_of_validAccess hva (Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28))))
    obtain ⟨m', hst⟩ := hex
    refine wp_assign_at (a := Expr.Eassign
        (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
          20591772 T2)
        (Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Evalof (Expr.Evar 20551837 T2) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 28)) T7) T2) T2) T2)
      (C := fun x => x) (l := Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
          20591772 T2) (ty := T2) (b := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 8))
      (bf := Bitfield.Full) (v := Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28))))
      (v1 := Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28)))) (m' := m')
      (v' := Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28))))
      (r := Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Evalof (Expr.Evar 20551837 T2) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 28)) T7) T2) T2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · exact hl0
    · exact hor
    · rfl
    · exact AssignLoc.assign_loc_value (Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28)))) MemoryChunk.Mint32 m' (by rfl) (by rfl) hst
    · rfl
    · rfl
    · have hpos : 1 ≤ b := by
        have h := hwritable
        simp only [Mem.validAccess, Bool.and_eq_true] at h
        have hsize' : 0 < MemoryChunk.Mint32.size := by decide
        exact hflat.1.block_pos_of_perm (Mem.rangePerm_first (by omega) h.1)
      have hlt : b < m.nextblock := of_decide_eq_true (by simpa [Mem.validBlock] using hbval)
      have hloc := loc_store_caller hL hst hpos hlt
      csp_steps
      apply wp_skip_ret_loc hloc
      intro mf h1 h2
      have hload : Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
          some (Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28)))) := by
        have h := Mem.load_store_same (chunk := .Mint32) (m := m₂) (m' := m')
          (b := b) (ofs := Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
          (v := Val.Vint (Wrd.or x.1 (Wrd.shl x.2 (Wrd.repr 32 28)))) hpos hst
        simpa [Val.loadResult] using h
      have hb' : Mem.validBlock m' b = true := by
        rw [Mem.validBlock_store hst]; exact Mem.validBlock_unchangedOn hu hbval
      refine ⟨rfl, rfl, b, ofs, ?_⟩
      exact Mem.load_unchangedOn h2 hb' (fun o _ _ => hbnd) hload


theorem dynTypeU_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_dynptr_set_type)
      (typeUSpec.full (globalenvC p) (CFundef.Internal fn_bpf_dynptr_set_type)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (dynTypeU_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem dynTypeU_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_dynptr_set_type" typeUSpec.Pre typeUSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (dynTypeU_specOK S hS)

theorem dynTypeU_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_dynptr_set_type" typeUSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (dynTypeU_specOK S hS)

end DynptrType

end Klean.Universal
