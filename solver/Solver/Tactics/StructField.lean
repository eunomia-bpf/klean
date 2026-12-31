import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LibMem.Perm
import CompCert.Common.MemoryProof
import CompCert.Common.MemoryStoreProof

/-!
Reusable struct-field and store lemmas for `CsemDirect` WP proofs:

* `lv_field_at` / `ev_field` build the field l-value and loaded value from a
  pointer expression, the struct composite and its field offset.
* `store_perm_eq` / `store_validBlock` / `load_after_store_unchanged` move
  permissions, valid-block facts and loads across stores.
* `validAccess_store` re-establishes `Mem.validAccess` before a store from the
  pre-store access fact and a frame fact.
-/
namespace Klean.Tactics

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP LocalStore

/-- Field l-value of a struct pointer expression at a known composite/offset. -/
theorem lv_field_at {ge : CGenv} {e : CEnv} {m : Mem} {r : Expr} {fl : Ident}
    {ty : CType} {b : Block} {ofs : Ptrofs} {id : Ident} {co : Composite} {a : Attr}
    {delta : Int}
    (hr : Cstrategy.EvalSimpleRvalue ge e m r (Val.Vptr b ofs))
    (hty : r.typeof = .Tstruct id a)
    (hco : ge.genvCenv.get id = some co)
    (hoff : fieldOffset ge.genvCenv fl co.coMembers = .OK (delta, Bitfield.Full)) :
    Cstrategy.EvalSimpleLvalue ge e m (Expr.Efield r fl ty) b
      (Ptrofs.add ofs (Ptrofs.repr delta)) .Full :=
  lv_field (bf := Bitfield.Full) hr hty hco hoff

/-- Value loaded from a struct field. -/
theorem ev_field_at {ge : CGenv} {e : CEnv} {m : Mem} {r : Expr} {fl : Ident}
    {ty : CType} {b : Block} {ofs : Ptrofs} {id : Ident} {co : Composite} {a : Attr}
    {delta : Int}
    (hr : Cstrategy.EvalSimpleRvalue ge e m r (Val.Vptr b ofs))
    (hty : r.typeof = .Tstruct id a)
    (hco : ge.genvCenv.get id = some co)
    (hoff : fieldOffset ge.genvCenv fl co.coMembers = .OK (delta, Bitfield.Full))
    (hacc : accessMode ty = .By_value MemoryChunk.Mint32)
    (hvol : typeIsVolatile ty = false)
    (hld : Mem.loadv MemoryChunk.Mint32 m
      (Val.Vptr b (Ptrofs.add ofs (Ptrofs.repr delta))) = some v) :
    Cstrategy.EvalSimpleRvalue ge e m
      (Expr.Evalof (Expr.Efield r fl ty) ty) v := by
  exact ev_load (lv_field_at hr hty hco hoff) rfl hacc hvol hld

/-- Permissions are unchanged by a store. -/
theorem store_perm_eq {chunk : MemoryChunk} {m m' : Mem} {b b' : Block} {o o' : Int}
    {v : Val} {k : PermKind} {p : Permission}
    (hs : Mem.store chunk m b o v = some m') :
    Mem.perm m' b' o' k p = Mem.perm m b' o' k p :=
  Mem.perm_store hs

/-- `validBlock` after a store: the stored block and previously valid blocks. -/
theorem store_validBlock {chunk : MemoryChunk} {m m' : Mem} {b b' : Block} {o : Int}
    {v : Val} {hb : Mem.validBlock m b = true}
    (hs : Mem.store chunk m b o v = some m') :
    Mem.validBlock m' b = true ∧ Mem.validBlock m' b' = Mem.validBlock m b' := by
  refine ⟨?_, by rw [Mem.validBlock_store hs]⟩
  rw [Mem.validBlock_store hs]
  have hlt : b < m.nextblock := by
    simpa [Mem.validBlock] using hb
  simp [Mem.validBlock, hlt]

/-- A valid access before a store on another range stays valid if it was valid,
and permissions are carried over from the pre-store state. -/
theorem validAccess_after_store {chunk : MemoryChunk} {m m' : Mem} {b : Block}
    {o : Int} {v : Val} (hs : Mem.store chunk m b o v = some m')
    {ch : MemoryChunk} {b' : Block} {o' : Int} {p : Permission}
    (h : Mem.validAccess m ch b' o' p = true) :
    Mem.validAccess m' ch b' o' p = true := by
  simp only [Mem.validAccess] at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨?_, h.2⟩
  rw [LibMem.rangePerm_iff]
  intro x h1 h2
  have hxp := (LibMem.rangePerm_iff m b' .Cur p _ _).1 h.1 x h1 h2
  have hperm : Mem.perm m' b' x .Cur p = Mem.perm m b' x .Cur p :=
    Mem.perm_store (k := .Cur) hs
  rw [hperm]
  exact hxp

/-- Loading a range disjoint from a store reads the old value. -/
theorem load_after_store_other {sc : MemoryChunk} {m m' : Mem} {b : Block}
    {o : Int} {v : Val} {lc : MemoryChunk} {b' : Block} {o' : Int} {v' : Val}
    (hpos : 1 ≤ b) (hs : Mem.store sc m b o v = some m')
    (hl : Mem.load lc m b' o' = some v')
    (hsep : b' ≠ b ∨ o' + lc.size ≤ o ∨ o + sc.size ≤ o') :
    Mem.load lc m' b' o' = some v' :=
  Mem.load_store_other hpos hs hl hsep

/-- `Mem.UnchangedOn` with a stronger predicate restricts to a weaker one. -/
theorem unchanged_mono {P Q : Mem.LocPred} {m m' : Mem}
    (h : Mem.UnchangedOn P m m') (hPQ : ∀ b o, Q b o → Mem.validBlock m b = true → P b o) :
    Mem.UnchangedOn Q m m' :=
  Mem.unchangedOn_mono h hPQ

/-- Transitivity of `Mem.UnchangedOn`. -/
theorem unchanged_trans {P : Mem.LocPred} {m₁ m₂ m₃ : Mem}
    (h1 : Mem.UnchangedOn P m₁ m₂) (h2 : Mem.UnchangedOn P m₂ m₃) :
    Mem.UnchangedOn P m₁ m₃ :=
  Mem.unchangedOn_trans h1 h2

/-- The caller-state `Loc` frame: memory with blocks below `m.nextblock`. -/
theorem frame_mem_eq {p : CsyntaxProgram} {f : Function} {e : CEnv} {m m₂ : Mem}
    {vs : List (Option Val)}
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

end Klean.Tactics
