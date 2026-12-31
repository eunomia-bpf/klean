import SafeCompCert.CsemDirect.WP.Tactics

/-!
Reusable arithmetic lemmas for the CompCert `Csyntax` expression semantics:
casts between the common integer types and the binary operations on arbitrary
32/64-bit values (universally quantified, so proofs do not fix inputs).
-/
namespace Klean.Tactics

open CompCert SafeCompCert SafeCompCert.CsemDirect

abbrev u32 : CType := CType.Tint Intsize.I32 Signedness.Unsigned noattr
abbrev s32 : CType := CType.Tint Intsize.I32 Signedness.Signed noattr
abbrev u64 : CType := CType.Tlong Signedness.Unsigned noattr
abbrev v4 : CType := CType.Tvoid

theorem cast_u32_id (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) u32 u32 m = some (Val.Vint v) := by
  unfold semCast classifyCast
  simp only [u32, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

theorem cast_s32_id (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) s32 s32 m = some (Val.Vint v) := by
  unfold semCast classifyCast
  simp only [s32, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

theorem cast_u32_to_s32 (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) u32 s32 m = some (Val.Vint v) := by
  unfold semCast classifyCast
  simp only [u32, s32, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

theorem cast_s32_to_u32 (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) s32 u32 m = some (Val.Vint v) := by
  unfold semCast classifyCast
  simp only [s32, u32, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

theorem cast_u64_id (m : Mem) (v : Wrd 64) :
    semCast (Val.Vlong v) u64 u64 m = some (Val.Vlong v) := by
  unfold semCast classifyCast
  simp only [u64, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  rfl

theorem cast_u64_to_u32 (m : Mem) (v : Wrd 64) :
    semCast (Val.Vlong v) u64 u32 m =
      some (Val.Vint (Wrd.repr 32 (Wrd.unsigned v))) := by
  unfold semCast classifyCast
  simp only [u64, u32, typeconv, CType.removeAttributes, CType.changeAttributes, noattr,
    Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

theorem cast_ptrs (m : Mem) (b : Block) (ofs : Ptrofs) (tfrom tto : CType)
    (h : classifyCast tfrom tto = CastCase.pointer) :
    semCast (Val.Vptr b ofs) tfrom tto m = some (Val.Vptr b ofs) := by
  simp [semCast, h]


theorem add_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Oadd (Val.Vint a) u32 (Val.Vint b) u32 m =
      some (Val.Vint (Wrd.add a b)) := by
  unfold semBinaryOperation semAdd
  have hc : classifyAdd u32 u32 = AddCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith u32 u32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id]

theorem sub_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Osub (Val.Vint a) u32 (Val.Vint b) u32 m =
      some (Val.Vint (Wrd.sub a b)) := by
  unfold semBinaryOperation semSub
  have hc : classifySub u32 u32 = SubCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith u32 u32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id]

theorem and_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Oand (Val.Vint a) u32 (Val.Vint b) u32 m =
      some (Val.Vint (Wrd.and a b)) := by
  unfold semBinaryOperation semAnd
  unfold semBinarith
  have hb : classifyBinarith u32 u32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id]

theorem or_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Oor (Val.Vint a) u32 (Val.Vint b) u32 m =
      some (Val.Vint (Wrd.or a b)) := by
  unfold semBinaryOperation semOr
  unfold semBinarith
  have hb : classifyBinarith u32 u32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id]

theorem xor_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Oxor (Val.Vint a) u32 (Val.Vint b) u32 m =
      some (Val.Vint (Wrd.xor a b)) := by
  unfold semBinaryOperation semXor
  unfold semBinarith
  have hb : classifyBinarith u32 u32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id]

theorem add_u64 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 64) :
    semBinaryOperation cenv BinaryOperation.Oadd (Val.Vlong a) u64 (Val.Vlong b) u64 m =
      some (Val.Vlong (Wrd.add a b)) := by
  unfold semBinaryOperation semAdd
  have hc : classifyAdd u64 u64 = AddCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith u64 u64 = BinarithCase.l Signedness.Unsigned := rfl
  have hc1 : semCast (Val.Vlong a) u64 (binarithType (BinarithCase.l Signedness.Unsigned)) m =
      some (Val.Vlong a) := cast_u64_id m a
  have hc2 : semCast (Val.Vlong b) u64 (binarithType (BinarithCase.l Signedness.Unsigned)) m =
      some (Val.Vlong b) := cast_u64_id m b
  simp only [hb, hc1, hc2]

theorem cmp_eq_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Oeq (Val.Vint a) u32 (Val.Vint b) u32 m =
      some (Val.ofBool (Wrd.cmpu Comparison.Ceq a b)) := by
  unfold semBinaryOperation semCmp
  have hc : classifyCmp u32 u32 = CmpCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith u32 u32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id]

theorem cmp_ne_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.One (Val.Vint a) u32 (Val.Vint b) u32 m =
      some (Val.ofBool (Wrd.cmpu Comparison.Cne a b)) := by
  unfold semBinaryOperation semCmp
  have hc : classifyCmp u32 u32 = CmpCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith u32 u32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id]

theorem cmp_gt_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Ogt (Val.Vint a) u32 (Val.Vint b) u32 m =
      some (Val.ofBool (Wrd.cmpu Comparison.Cgt a b)) := by
  unfold semBinaryOperation semCmp
  have hc : classifyCmp u32 u32 = CmpCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith u32 u32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id]

theorem cmp_ge_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Oge (Val.Vint a) u32 (Val.Vint b) s32 m =
      some (Val.ofBool (Wrd.cmpu Comparison.Cge a b)) := by
  unfold semBinaryOperation semCmp
  have hc : classifyCmp u32 s32 = CmpCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith u32 s32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id, cast_s32_to_u32]

theorem cmp_le_u32 (cenv : CompositeEnv) (m : Mem) (a b : Wrd 32) :
    semBinaryOperation cenv BinaryOperation.Ole (Val.Vint a) u32 (Val.Vint b) s32 m =
      some (Val.ofBool (Wrd.cmpu Comparison.Cle a b)) := by
  unfold semBinaryOperation semCmp
  have hc : classifyCmp u32 s32 = CmpCase.default := rfl
  simp only [hc]
  unfold semBinarith
  have hb : classifyBinarith u32 s32 = BinarithCase.i Signedness.Unsigned := rfl
  simp only [hb, binarithType, cast_u32_id, cast_s32_to_u32]

theorem notint_u32 (m : Mem) (a : Wrd 32) :
    semUnaryOperation .Onotint (Val.Vint a) u32 m = some (Val.Vint (Wrd.not a)) := by
  unfold semUnaryOperation semNotint
  have hc : classifyNotint u32 = NotintCase.i Signedness.Unsigned := rfl
  simp only [hc]


/-- `a << s` for `u32` with a valid shift amount (`s < 32`). -/
theorem shl_u32 (cenv : CompositeEnv) (m : Mem) (a s : Wrd 32) (hs : s.toNat < 32) :
    semBinaryOperation cenv BinaryOperation.Oshl (Val.Vint a) u32 (Val.Vint s) s32 m =
      some (Val.Vint (Wrd.shl a s)) := by
  unfold semBinaryOperation semShl semShift
  have hc : classifyShift u32 s32 = ShiftCase.ii Signedness.Unsigned := rfl
  simp only [hc]
  have h32 : Wrd.iwordsize 32 = Wrd.repr 32 32 := by decide
  have hlt : Wrd.ltu s (Wrd.iwordsize 32) = true := by
    rw [h32]
    unfold Wrd.ltu Wrd.unsigned Wrd.repr
    simp only [BitVec.toNat_ofInt]
    show decide ((s.toNat : Int) < ((32 % (2^32 : Int)) |> Int.toNat)) = true
    rw [show (32 : Int) % (2^32 : Int) = 32 from by decide]
    exact decide_eq_true (by exact_mod_cast hs)
  simp only [hlt, ite_true]

end Klean.Tactics
