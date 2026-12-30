import SafeCompCert.CsemTCBPreCover
import SafeCompCert.NameIdent
import Klean.Proofs.Bounds
import Klean.Proofs.BoundsStatements
import Klean.Proofs.KernelHelpers
import Klean.Proofs.DynptrSize
import Klean.Testing.BoundsSrc
import Klean.Testing.RingbufRoundSrc
import Klean.Testing.DynptrSizeSrc

/-!
ProofCert `PreCovers` witnesses: the concrete-value specifications do not read
memory, so their domain is `Unit` and the abstraction is constant.
-/
namespace Klean.PreCovers

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.NameIdent

theorem noVundef_vint (v : I32) : (Val.Vint v : Val) ≠ .Vundef := by
  intro h; cases h

/-- Any `Vint` argument is a C-creatable value. -/
theorem valIn_vint {m : Mem} (v : I32) : ValIn m (.Vint v) := trivial

/-! ### slot_ok -/

theorem slot_covers :
    PreCovers Klean.Bounds.p "slot_ok" Klean.Bounds.slotSpec.Pre
      (fun _ : Unit => True) (fun _ => ()) where
  covers := fun _m0 _hwf _ _ => by
    refine ⟨_m0, [Val.Vint (Wrd.repr 32 0), Val.Vint (Wrd.repr 32 0)], (0, 0),
      AllocStore.refl, ?_, ?_, ?_, rfl⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨noVundef_vint _, valIn_vint _⟩
    · refine ⟨58, CFundef.Internal Klean.Testing.BoundsSrc.fn_slot_ok,
        [Klean.Testing.BoundsSrc.T7, Klean.Testing.BoundsSrc.T7],
        Klean.Testing.BoundsSrc.T7, ccDefault, ?_, ?_, rfl, ?_⟩
      · exact Klean.Bounds.find_slot
      · exact Klean.Bounds.findFunct_slot
      · refine ⟨rfl, ?_⟩
        intro vt hvt
        simp [List.zip] at hvt
        rcases hvt with ⟨rfl, rfl⟩
        exact ValCasted.int .I32 Signedness.Signed noattr (Wrd.repr 32 0) (by decide)
    · exact ⟨by constructor <;> decide, by constructor <;> decide, rfl⟩
  exact := fun _ _ _ _ => trivial
  determined := fun _ _ _ _ _ _ => rfl

/-! ### mask_slot -/

theorem mask_covers :
    PreCovers Klean.Testing.Ring.p "mask_slot" Klean.Bounds.maskSpec.Pre
      (fun _ : Unit => True) (fun _ => ()) where
  covers := fun m0 _hwf _ _ => by
    refine ⟨m0, [Val.Vint (Wrd.repr 32 7), Val.Vint (Wrd.repr 32 15)], (7, 15),
      AllocStore.refl, ?_, ?_, ?_, rfl⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨noVundef_vint _, valIn_vint _⟩
    · refine ⟨58, CFundef.Internal Klean.Testing.RingSrc.fn_mask_slot,
        [Klean.Testing.RingSrc.T2, Klean.Testing.RingSrc.T2],
        Klean.Testing.RingSrc.T2, ccDefault, ?_, ?_, rfl, ?_⟩
      · exact Klean.Bounds.Ring.find_sym
      · exact Klean.Bounds.Ring.find_fd
      · refine ⟨rfl, ?_⟩
        intro vt hvt
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
          List.not_mem_nil, or_false] at hvt
        rcases hvt with rfl | rfl
        · exact ValCasted.int .I32 Signedness.Unsigned noattr (Wrd.repr 32 7) (by decide)
        · exact ValCasted.int .I32 Signedness.Unsigned noattr (Wrd.repr 32 15) (by decide)
    · exact ⟨by constructor <;> decide, by constructor <;> decide, rfl⟩
  exact := fun _ _ _ _ => trivial
  determined := fun _ _ _ _ _ _ => rfl

/-! ### bpf_ringbuf_round_up_hdr_len -/

theorem round_covers :
    PreCovers Klean.Testing.RingbufRound.p "bpf_ringbuf_round_up_hdr_len"
      Klean.KernelHelpers.Round.roundSpec.Pre
      (fun _ : Unit => True) (fun _ => ()) where
  covers := fun m0 _hwf _ _ => by
    refine ⟨m0, [Val.Vint (Wrd.repr 32 8)], (8 : Int), AllocStore.refl, ?_, ?_, ?_, rfl⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact ⟨noVundef_vint _, valIn_vint _⟩
    · refine ⟨57, CFundef.Internal Klean.Testing.RingbufRoundSrc.fn_bpf_ringbuf_round_up_hdr_len,
        [Klean.Testing.RingbufRoundSrc.T2], Klean.Testing.RingbufRoundSrc.T2, ccDefault,
        ?_, ?_, rfl, ?_⟩
      · exact Klean.KernelHelpers.Round.find_sym
      · exact Klean.KernelHelpers.Round.find_fd
      · refine ⟨rfl, ?_⟩
        intro vt hvt
        simp [List.zip] at hvt
        rcases hvt with ⟨rfl, rfl⟩
        exact ValCasted.int .I32 Signedness.Unsigned noattr (Wrd.repr 32 8) (by decide)
    · exact ⟨by constructor <;> decide, rfl, rfl⟩
  exact := fun _ _ _ _ => trivial
  determined := fun _ _ _ _ _ _ => rfl

/-! ### bpf_dynptr_check_size -/

theorem dynptr_covers :
    PreCovers Klean.Testing.DynptrSize.p "bpf_dynptr_check_size"
      Klean.DynptrSize.smallSpec.Pre
      (fun _ : Unit => True) (fun _ => ()) where
  covers := fun m0 _hwf _ _ => by
    refine ⟨m0, [Val.Vlong (Wrd.repr 64 16)], (16 : Int), AllocStore.refl, ?_, ?_, ?_, rfl⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      refine ⟨?_, trivial⟩
      intro h; cases h
    · refine ⟨57, CFundef.Internal Klean.Testing.DynptrSizeSrc.fn_bpf_dynptr_check_size,
        [Klean.Testing.DynptrSizeSrc.T5], Klean.Testing.DynptrSizeSrc.T7, ccDefault,
        ?_, ?_, rfl, ?_⟩
      · exact Klean.DynptrSize.find_sym
      · exact Klean.DynptrSize.find_fd
      · refine ⟨rfl, ?_⟩
        intro vt hvt
        simp [List.zip] at hvt
        rcases hvt with ⟨rfl, rfl⟩
        exact ValCasted.long Signedness.Signed noattr (Wrd.repr 64 16)
    · exact ⟨by constructor <;> decide, rfl, rfl⟩
  exact := fun _ _ _ _ => trivial
  determined := fun _ _ _ _ _ _ => rfl

/-! ### clamp_nonneg (shortest form) -/

theorem clamp_covers :
    PreCovers Klean.Bounds.p "clamp_nonneg" Klean.Bounds.clampSpec.Pre
      (fun _ : Unit => True) (fun _ => ()) where
  covers := fun m0 _hwf _ _ => by
    refine ⟨m0, [Val.Vint (Wrd.repr 32 0)], (0 : Int), AllocStore.refl, ?_, ?_, ?_, rfl⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact ⟨noVundef_vint _, valIn_vint _⟩
    · refine ⟨57, CFundef.Internal Klean.Testing.BoundsSrc.fn_clamp_nonneg,
        [Klean.Testing.BoundsSrc.T7], Klean.Testing.BoundsSrc.T7, ccDefault, ?_, ?_, rfl, ?_⟩
      · exact Klean.Bounds.find_clamp
      · exact Klean.Bounds.findFunct_clamp
      · refine ⟨rfl, ?_⟩
        intro vt hvt
        simp [List.zip] at hvt
        rcases hvt with ⟨rfl, rfl⟩
        exact ValCasted.int .I32 Signedness.Signed noattr (Wrd.repr 32 0) (by decide)
    · exact ⟨by constructor <;> decide, rfl⟩
  exact := fun _ _ _ _ => trivial
  determined := fun _ _ _ _ _ _ => rfl

end Klean.PreCovers
