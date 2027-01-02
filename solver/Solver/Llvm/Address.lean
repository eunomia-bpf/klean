import Solver.Llvm.Semantics

/-!
# Address arithmetic of the executable semantics

`getelementptr` is split into a displacement, which depends only on the type
layout and the index values, and one admission check against the memory. The
laws hold for every nesting of arrays and structures, so pointer obligations
in invariants need no replay of the index walk.

Admission follows the evaluator: an offset equal to the block length is
rejected, so one-past-the-end pointers are not covered. Blocks unknown to the
memory are admitted without a bound.
-/
namespace Klean.Llvm.Address

/-- Signed displacement and resulting element type of one index. The first
index strides over the source element type. -/
def advance (elem : Ty) (r : Rt) (i : Nat) (cur : Ty) (s : GepStep) : Option (Int × Ty) :=
  (idxVal r s).bind fun v =>
    if i == 0 then some (v * allocSize elem, elem)
    else match cur with
      | .agg fields =>
        if v ≥ 0 then (fields[v.toNat]?).map fun f => ((fieldOffset cur v.toNat : Int), f)
        else none
      | .arr _ e => some (v * allocSize e, e)
      | _ => none

/-- Total signed displacement of an index list. -/
def path (elem : Ty) (r : Rt) : Nat → Ty → List GepStep → Option Int
  | _, _, [] => some 0
  | i, cur, s :: rest =>
    (advance elem r i cur s).bind fun x => (path elem r (i + 1) x.2 rest).map (x.1 + ·)

/-- The check applied to a computed address: the evaluator's walk with no
index left. -/
def accept (m : Mem) (start q : Word) : Option Word :=
  gepOf.loop m .void { mem := m } (ofsOf start) 0 .void q []

theorem ofsOf_lt (p : Word) : ofsOf p < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)

/- The width stays a variable so that no proof evaluates the power. -/
private theorem modulus (w : Nat) : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by
  rw [Int.natCast_pow]; rfl

theorem mask_lt (w : Nat) (v : Int) : mask w v < 2 ^ w := by
  have pos := Nat.two_pow_pos w
  unfold mask
  rw [modulus]
  generalize 2 ^ w = n at pos ⊢
  have ne : (n : Int) ≠ 0 := by omega
  exact (Int.toNat_lt (Int.emod_nonneg v ne)).mpr (Int.emod_lt_of_pos v (by omega))

theorem mask_of_lt {w n : Nat} (h : n < 2 ^ w) : mask w n = n := by
  unfold mask
  rw [modulus]
  exact congrArg Int.toNat (Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr h))

private theorem mask_add (w : Nat) (a d : Int) : mask w ((mask w a : Int) + d) = mask w (a + d) := by
  have ne : ((2 : Int) ^ w) ≠ 0 := by
    have := Nat.two_pow_pos w
    rw [modulus]; omega
  unfold mask
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ ne), Int.emod_add_emod]

private theorem split_ptr (k b o : Nat) (h : o < k) : (b * k + o) / k = b ∧ (b * k + o) % k = o := by
  have pos : 0 < k := by omega
  rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  exact ⟨rfl, rfl⟩

theorem blockOf_ptrOf (b : Nat) {o : Nat} (h : o < 2 ^ 64) : blockOf (ptrOf b o) = b :=
  (split_ptr _ b o h).1

theorem ofsOf_ptrOf (b : Nat) {o : Nat} (h : o < 2 ^ 64) : ofsOf (ptrOf b o) = o :=
  (split_ptr _ b o h).2

theorem ptrOf_eta (p : Word) : ptrOf (blockOf p) (ofsOf p) = p :=
  Nat.div_add_mod' p (2 ^ 64)

/- The walk is proved for an abstract offset function, which keeps the
64-bit modulus out of the induction. -/
private theorem walk (m : Mem) (elem : Ty) (r : Rt) (start : Word) (at_ : Int → Word)
    (shift : ∀ a d, ptrOf (blockOf (at_ a)) (mask 64 ((ofsOf (at_ a) : Int) + d)) = at_ (a + d))
    (ss : List GepStep) : ∀ (i : Nat) (cur : Ty) (a : Int),
    gepOf.loop m elem r (ofsOf start) i cur (at_ a) ss =
      (path elem r i cur ss).bind fun d => accept m start (at_ (a + d)) := by
  induction ss with
  | nil =>
    intro i cur a
    have zero : at_ (a + 0) = at_ a := congrArg at_ (Int.add_zero a)
    refine Eq.trans ?_ (congrArg (accept m start) zero).symm
    generalize at_ a = p
    simp only [accept, gepOf.loop]
  | cons s rest ih =>
    intro i cur a
    simp only [gepOf.loop, path, advance]
    cases idxVal r s with
    | none => rfl
    | some v =>
      have next : ∀ (delta : Int) (ty : Ty),
          gepOf.loop m elem r (ofsOf start) (i + 1) ty
              (ptrOf (blockOf (at_ a)) (mask 64 ((ofsOf (at_ a) : Int) + delta))) rest =
            ((path elem r (i + 1) ty rest).map (delta + ·)).bind fun d =>
              accept m start (at_ (a + d)) := by
        intro delta ty
        rw [shift, ih]
        cases path elem r (i + 1) ty rest with
        | none => rfl
        | some d => exact congrArg (fun x => accept m start (at_ x)) (Int.add_assoc a delta d)
      by_cases first : (i == 0) = true
      · simpa [first] using next _ _
      · cases cur with
        | arr _ e => simpa [first] using next _ _
        | agg fields =>
          by_cases nonneg : v ≥ 0
          · cases field : fields[v.toNat]? with
            | none => simp [first, nonneg, field, guard]
            | some f => simpa [first, nonneg, field, guard] using next _ _
          · simp [first, nonneg, guard, failure]
        | _ => simp [first, failure]

private theorem shift (base : Word) (a d : Int) :
    let at_ := fun x : Int => ptrOf (blockOf base) (mask 64 (ofsOf base + x))
    ptrOf (blockOf (at_ a)) (mask 64 ((ofsOf (at_ a) : Int) + d)) = at_ (a + d) := by
  intro at_
  simp only [at_]
  rw [blockOf_ptrOf _ (mask_lt _ _), ofsOf_ptrOf _ (mask_lt _ _), mask_add, Int.add_assoc]

/-- The evaluator is the displacement followed by the admission check. -/
theorem gepOf_eq (m : Mem) (elem : Ty) (base : Word) (r : Rt) (steps : List GepStep) :
    gepOf m elem base r steps = (path elem r 0 elem steps).bind fun d =>
      accept m base (ptrOf (blockOf base) (mask 64 (ofsOf base + d))) := by
  have whole : ptrOf (blockOf base) (mask 64 (ofsOf base + 0)) = base := by
    rw [Int.add_zero, mask_of_lt (ofsOf_lt base), ptrOf_eta]
  have h := walk m elem r base (fun x => ptrOf (blockOf base) (mask 64 (ofsOf base + x)))
    (shift base) steps 0 elem 0
  simp only [Int.zero_add] at h
  rw [whole] at h
  exact h

theorem accept_eq {m : Mem} {start p q : Word} (h : accept m start p = some q) : q = p := by
  simp only [accept, gepOf.loop] at h
  repeat' split at h
  all_goals simp_all

variable {m : Mem} {elem : Ty} {base q : Word} {r : Rt} {steps : List GepStep}

/-- A successful result has the displaced offset, wrapped at 64 bits. -/
theorem result (h : gepOf m elem base r steps = some q) :
    ∃ d, path elem r 0 elem steps = some d ∧
      q = ptrOf (blockOf base) (mask 64 (ofsOf base + d)) ∧ accept m base q = some q := by
  rw [gepOf_eq] at h
  obtain ⟨d, hd, ok⟩ := Option.bind_eq_some_iff.mp h
  have eq := accept_eq ok
  exact ⟨d, hd, eq, by rw [← eq] at ok; exact ok⟩

/-- Address arithmetic never changes the block, whatever the indices are. -/
theorem provenance (h : gepOf m elem base r steps = some q) : blockOf q = blockOf base := by
  obtain ⟨d, _, rfl, _⟩ := result h
  exact blockOf_ptrOf _ (mask_lt _ _)

/-- Results derived from different blocks are different pointers. -/
theorem distinct_blocks {m' : Mem} {elem' : Ty} {base' q' : Word} {r' : Rt}
    {steps' : List GepStep} (h : gepOf m elem base r steps = some q)
    (h' : gepOf m' elem' base' r' steps' = some q') (ne : blockOf base ≠ blockOf base') :
    blockOf q ≠ blockOf q' := by
  rwa [provenance h, provenance h']

/-- A result in an allocated block lies inside it. -/
theorem in_bounds {blk : Data} (h : gepOf m elem base r steps = some q)
    (live : blockOf base ≠ 0) (found : m.block? (blockOf base) = some blk) :
    ofsOf q < blk.bytes.length := by
  have same := provenance h
  obtain ⟨_, _, _, ok⟩ := result h
  simp only [accept, gepOf.loop, same, beq_iff_eq, live, ↓reduceIte, found] at ok
  split at ok
  · assumption
  · contradiction

/-- Introduction rule: an in-range displacement succeeds without wrapping. -/
theorem defined {blk : Data} {d : Int} {n : Nat}
    (walked : path elem r 0 elem steps = some d)
    (live : blockOf base ≠ 0) (found : m.block? (blockOf base) = some blk)
    (offset : (ofsOf base : Int) + d = n) (inside : n < blk.bytes.length) (small : n < 2 ^ 64) :
    gepOf m elem base r steps = some (ptrOf (blockOf base) n) := by
  have eq : mask 64 (n : Int) = n := mask_of_lt small
  rw [gepOf_eq, walked, Option.bind_some, offset, eq]
  have block := blockOf_ptrOf (blockOf base) small
  have ofs := ofsOf_ptrOf (blockOf base) small
  generalize ptrOf (blockOf base) n = p at block ofs ⊢
  simp only [accept, gepOf.loop, block, ofs, beq_iff_eq, live, ↓reduceIte, found, inside]

/-- A literal and a register holding the literal's bits index identically. -/
theorem literal_register {r : Rt} {ty : Ty} {w : Nat} {k : Int} {n : String}
    (holds : r.get n = some (.word (mask ty.bits k))) :
    idxVal r ⟨ty, .int w k⟩ = idxVal r ⟨ty, .reg n⟩ := by
  simp [idxVal, literalIndex, evalVal, evalScalar, holds, Scalar.concrete]

/-- The all-ones byte is minus one; a wider type keeps the positive value. -/
theorem literal_width : literalIndex 8 255 = -1 ∧ literalIndex 8 (-1) = -1 ∧
    literalIndex 64 255 = 255 := by decide

/-- One index is an array access with the element type as stride. -/
theorem path_element (elem : Ty) (r : Rt) (s : GepStep) :
    path elem r 0 elem [s] = (idxVal r s).map fun v => v * (allocSize elem : Int) := by
  cases h : idxVal r s <;> simp [path, advance, h]

/-- One register index inside a constant field path. A byte-array source
element of length `stride` scales the first index, and a second index adds the
constant displacement. The extractor emits this form. -/
theorem path_strided (stride : Nat) (r : Rt) (s t : GepStep) {offset : Int}
    (constant : idxVal r t = some offset) :
    path (.arr stride (.i 8)) r 0 (.arr stride (.i 8)) [s, t] =
      (idxVal r s).map fun v => v * (stride : Int) + offset := by
  have byte : allocSize (.i 8) = 1 := by decide
  have size : allocSize (.arr stride (.i 8)) = stride := by
    simp [allocSize, typeSize, typeAlign, layout, layoutAux, tyDepth, alignTo, intAlign]
  cases h : idxVal r s <;> simp [path, advance, h, constant, byte, size]

private theorem strides {i j : Int} (size : Nat) (ne : i ≠ j) :
    i * size + size ≤ j * size ∨ j * size + size ≤ i * size := by
  have step : ∀ a b : Int, a < b → a * size + size ≤ b * size := fun a b lt => by
    have := Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) (Int.natCast_nonneg size)
    rwa [Int.add_mul, Int.one_mul] at this
  rcases Int.lt_or_gt_of_ne ne with lt | gt
  · exact .inl (step _ _ lt)
  · exact .inr (step _ _ gt)

private theorem le_alignTo (x a : Nat) : x ≤ alignTo x a := by
  unfold alignTo
  split
  · exact Nat.le_refl _
  next ne =>
    have split := Nat.div_add_mod (x + a - 1) a
    have rest := Nat.mod_lt (x + a - 1) (Nat.pos_of_ne_zero ne)
    rw [Nat.mul_comm] at split
    omega

/-- An access never extends past the element's allocation slot. -/
theorem typeSize_le_allocSize (t : Ty) : typeSize t ≤ allocSize t :=
  le_alignTo _ _

/-- Every integer up to `i128` has the x86-64 allocation size: 1, 2, 4 or
8 bytes up to `i64`, then 16. The access width stays the store size. -/
theorem integer_allocSize : ∀ w, w < 129 → 0 < w →
    allocSize (.i w) = (if w ≤ 8 then 1 else if w ≤ 16 then 2 else if w ≤ 32 then 4
      else if w ≤ 64 then 8 else 16) ∧ typeSize (.i w) = (w + 7) / 8 := by
  decide

/-- Different indices into one array address disjoint elements, provided
neither address wraps. The indices may be symbolic and negative. -/
theorem elements_apart {s t : GepStep} {p : Word} {i j : Int}
    (left : gepOf m elem base r [s] = some p) (right : gepOf m elem base r [t] = some q)
    (hi : idxVal r s = some i) (hj : idxVal r t = some j) (ne : i ≠ j)
    (wi : 0 ≤ ofsOf base + i * allocSize elem ∧ ofsOf base + i * allocSize elem < 2 ^ 64)
    (wj : 0 ≤ ofsOf base + j * allocSize elem ∧ ofsOf base + j * allocSize elem < 2 ^ 64) :
    ofsOf p + allocSize elem ≤ ofsOf q ∨ ofsOf q + allocSize elem ≤ ofsOf p := by
  have offset : ∀ (s : GepStep) (i : Int) (p : Word), gepOf m elem base r [s] = some p →
      idxVal r s = some i →
      0 ≤ ofsOf base + i * allocSize elem ∧ ofsOf base + i * allocSize elem < 2 ^ 64 →
      (ofsOf p : Int) = ofsOf base + i * allocSize elem := by
    intro s i p h idx fits
    obtain ⟨d, walked, rfl, _⟩ := result h
    rw [path_element, idx] at walked
    cases walked
    rw [ofsOf_ptrOf _ (mask_lt _ _)]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le fits.1
    have small : n < 2 ^ 64 := by
      have lt := fits.2
      rw [hn, modulus] at lt
      exact Int.ofNat_lt.mp lt
    change ((mask 64 (ofsOf base + i * allocSize elem) : Nat) : Int) = _
    rw [hn, mask_of_lt small]
  have a := offset s i p left hi wi
  have b := offset t j q right hj wj
  have := strides (allocSize elem) ne
  omega

private theorem le_fieldOffsetList (t : Ty) : ∀ (fs : List Ty) (i off : Nat),
    off ≤ fieldOffsetList t i fs off := by
  intro fs
  induction fs with
  | nil => intro i off; exact Nat.le_refl _
  | cons f rest ih =>
    intro i off
    have start := le_alignTo off (layout f).2
    simp only [fieldOffsetList]
    split
    · exact start
    · exact Nat.le_trans (by omega) (ih _ _)

private theorem fields_ordered (t : Ty) : ∀ (fs : List Ty) (i j off : Nat) (f : Ty),
    i < j → j < fs.length → fs[i]? = some f →
    fieldOffsetList t i fs off + allocSize f ≤ fieldOffsetList t j fs off := by
  intro fs
  induction fs with
  | nil => intro i j off f _ h; simp at h
  | cons g rest ih =>
    intro i j off f lt len field
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        cases field
        exact le_fieldOffsetList t rest j _
      | succ i =>
        simpa [fieldOffsetList] using ih i j _ f (by omega) (by simpa using len)
          (by simpa using field)

/-- An earlier structure field ends before a later one starts, for every
structure layout including padding. -/
theorem fields_apart {fields : List Ty} {i j : Nat} {f : Ty} (lt : i < j)
    (len : j < fields.length) (field : fields[i]? = some f) :
    fieldOffset (.agg fields) i + allocSize f ≤ fieldOffset (.agg fields) j :=
  fields_ordered _ fields i j 0 f lt len field

/-- Replay rule for the instruction, with defined operands. -/
theorem apply_gep {res : Option String} {b : Val} {p : Word} {xs : List Scalar}
    (hb : evalScalar r 64 b = some (.word p))
    (hs : steps.mapM (fun s => evalScalar r s.ty.bits s.value) = some xs)
    (defined : xs.contains .poison = false)
    (walked : gepOf r.mem elem p r steps = some q) :
    applyInstr r res (.gep elem b steps) = some (r.bindResult res (.word q)) := by
  have concrete : (Scalar.word p == Scalar.poison) = false := rfl
  simp [applyInstr, hb, hs, defined, concrete, walked, Scalar.concrete]

end Klean.Llvm.Address
