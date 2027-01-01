/-
  Solver.Machine.Relocation — Relocation of a linked image by a declarative
  table: resolved values, range and alignment checks, insertion into instruction
  or data fields, and the relocated image.

  A relocation type is data (`Kind`), so each instruction set supplies its own
  table. Nothing here depends on a particular program or operating system.
-/
import Solver.Machine.Image

namespace Solver.Machine.Relocation
open Solver.Core Solver.Machine.Image

/-- `len` value bits starting at `src` go to field bits starting at `dst`. -/
structure Slice where
  src : Nat
  dst : Nat
  len : Nat

def Slice.covers (s : Slice) (i : Nat) : Bool :=
  decide (s.dst ≤ i) && decide (i < s.dst + s.len)

/-- Admitted range of the shifted value for a field of `bits` value bits. -/
inductive Range | signed | unsigned | either | truncate
  deriving DecidableEq

structure Kind where
  /-- Bytes read and written at the site. -/
  width : Nat
  /-- Low value bits dropped before insertion. -/
  shift : Nat := 0
  /-- Granularity to which target and site are rounded down. -/
  page : Nat := 1
  relative : Bool := false
  /-- Require the dropped bits to be zero. -/
  aligned : Bool := false
  /-- The old field contents are part of the addend. -/
  inplace : Bool := false
  bits : Nat
  range : Range
  slices : List Slice

structure Record where
  site : Nat
  kind : Kind
  symbol : Int
  addend : Int := 0

def roundDown (page : Nat) (x : Int) : Int := x - x % (page : Int)

def value (r : Record) (old : Nat) : Int :=
  roundDown r.kind.page (r.symbol + r.addend + if r.kind.inplace then (old : Int) else 0) -
    if r.kind.relative then roundDown r.kind.page r.site else 0

def Range.admits : Range → Nat → Int → Bool
  | .signed, n, q => decide (-(2 ^ (n - 1) : Int) ≤ q ∧ q < 2 ^ (n - 1))
  | .unsigned, n, q => decide (0 ≤ q ∧ q < (2 ^ n : Int))
  | .either, n, q => decide (-(2 ^ (n - 1) : Int) ≤ q ∧ q < 2 ^ n)
  | .truncate, _, _ => true

def Kind.fits (k : Kind) (v : Int) : Bool :=
  decide (k.page ≠ 0) && (!k.aligned || decide (v % (2 ^ k.shift : Int) = 0)) &&
    k.range.admits k.bits (v / 2 ^ k.shift)

/-- The shifted value as a `bits`-wide two's-complement number. -/
def Kind.encoded (k : Kind) (v : Int) : Nat := (v / 2 ^ k.shift % 2 ^ k.bits).toNat

def Kind.bit (k : Kind) (old : Nat) (v : Int) (i : Nat) : Bool :=
  match k.slices.find? (·.covers i) with
  | some s => (k.encoded v).testBit (s.src + (i - s.dst))
  | none => old.testBit i

def Kind.word (k : Kind) (old : Nat) (v : Int) : Nat :=
  (BitVec.ofBoolListLE ((List.range (8 * k.width)).map (k.bit old v))).toNat

theorem Kind.testBit_word (k : Kind) (old : Nat) (v : Int) (i : Nat)
    (h : i < 8 * k.width) : (k.word old v).testBit i = k.bit old v i := by
  rw [Kind.word, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  simp [h]

/-- Bits outside every slice, such as opcode and register fields, survive. -/
theorem Kind.word_preserves (k : Kind) (old : Nat) (v : Int) {i : Nat}
    (h : i < 8 * k.width) (outside : ∀ s ∈ k.slices, s.covers i = false) :
    (k.word old v).testBit i = old.testBit i := by
  have none : k.slices.find? (·.covers i) = none :=
    List.find?_eq_none.mpr fun s mem => by simp [outside s mem]
  rw [k.testBit_word old v i h, Kind.bit, none]

def Kind.bytes (k : Kind) (old : Nat) (v : Int) : List UInt8 :=
  (List.range k.width).map fun n => UInt8.ofNat (k.word old v / 256 ^ n)

def number : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * number rest

/-! ### Position independence -/

private theorem roundDown_add {page : Nat} {δ : Int} (h : (page : Int) ∣ δ) (x : Int) :
    roundDown page (x + δ) = roundDown page x + δ := by
  obtain ⟨c, rfl⟩ := h
  simp only [roundDown, Int.add_mul_emod_self_left]
  omega

/-- Moving the site and the target together leaves a relative value unchanged. -/
theorem value_slide_relative (r : Record) (old δ : Nat) (rel : r.kind.relative = true)
    (paged : r.kind.page ∣ δ) :
    value { r with site := r.site + δ, symbol := r.symbol + δ } old = value r old := by
  have d : (r.kind.page : Int) ∣ (δ : Int) := Int.ofNat_dvd.mpr paged
  have e : ∀ x : Int, r.symbol + δ + r.addend + x = r.symbol + r.addend + x + δ := by
    intro x; omega
  simp only [value, rel, ite_true, e, Int.natCast_add, roundDown_add d]
  omega

/-- An absolute value moves with its target. -/
theorem value_slide_absolute (r : Record) (old : Nat) (δ : Int)
    (abs : r.kind.relative = false) (paged : (r.kind.page : Int) ∣ δ) :
    value { r with symbol := r.symbol + δ } old = value r old + δ := by
  have e : ∀ x : Int, r.symbol + δ + r.addend + x = r.symbol + r.addend + x + δ := by
    intro x; omega
  simp only [value, abs, Bool.false_eq_true, ite_false, e, roundDown_add paged]
  omega

/-! ### Patching the image -/

/-- A resolved field. -/
structure Fix where
  site : Nat
  bytes : List UInt8

def Fix.disjoint (f g : Fix) : Bool :=
  decide (f.site + f.bytes.length ≤ g.site) || decide (g.site + g.bytes.length ≤ f.site)

def apart : List Fix → Bool
  | [] => true
  | f :: rest => rest.all f.disjoint && apart rest

/-- The field lies in the file bytes of one segment. -/
def within (img : Image) (f : Fix) : Bool :=
  img.segments.any fun g =>
    decide (g.base ≤ f.site) && decide (f.site + f.bytes.length ≤ g.base + g.data.size)

def admissible (img : Image) (fs : List Fix) : Bool :=
  check img && fs.all (within img) && apart fs

def Fix.at (f : Fix) (a : Nat) : Option UInt8 :=
  if f.site ≤ a then f.bytes[a - f.site]? else none

/-- The byte written at `a`, if any field covers it. -/
def touched (fs : List Fix) (a : Nat) : Option UInt8 := fs.findSome? (·.at a)

private def poke (d : Array UInt8) (off : Nat) : List UInt8 → Array UInt8
  | [] => d
  | b :: rest => poke (d.setIfInBounds off b) (off + 1) rest

private theorem size_poke (bs : List UInt8) (d : Array UInt8) (off : Nat) :
    (poke d off bs).size = d.size := by
  induction bs generalizing d off with
  | nil => rfl
  | cons b rest ih => simp [poke, ih]

private theorem get_poke (bs : List UInt8) (d : Array UInt8) (off i : Nat) (h : i < d.size) :
    (poke d off bs)[i]? = (if off ≤ i then bs[i - off]? else none).or d[i]? := by
  induction bs generalizing d off with
  | nil => simp [poke]
  | cons b rest ih =>
    rw [poke, ih _ _ (by simpa using h), Array.getElem?_setIfInBounds]
    rcases Nat.lt_trichotomy off i with lt | rfl | gt
    · have e : i - off = (i - (off + 1)) + 1 := by omega
      simp only [show off + 1 ≤ i by omega, show off ≤ i by omega, show off ≠ i by omega,
        ite_true, ite_false, e, List.getElem?_cons_succ]
    · simp [h, show ¬ off + 1 ≤ off by omega]
    · simp only [show ¬ off + 1 ≤ i by omega, show ¬ off ≤ i by omega, show off ≠ i by omega,
        ite_false]

private def write (base : Nat) (d : Array UInt8) (f : Fix) : Array UInt8 :=
  if base ≤ f.site then poke d (f.site - base) f.bytes else d

private theorem size_write (base : Nat) (fs : List Fix) (d : Array UInt8) :
    (fs.foldl (write base) d).size = d.size := by
  induction fs generalizing d with
  | nil => rfl
  | cons f rest ih =>
    rw [List.foldl_cons, ih]
    unfold write
    split <;> simp [size_poke]

private theorem at_bounds {f : Fix} {a : Nat} {b : UInt8} (h : f.at a = some b) :
    f.site ≤ a ∧ a < f.site + f.bytes.length := by
  unfold Fix.at at h
  split at h
  · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    omega
  · contradiction

private theorem at_disjoint {f g : Fix} {a : Nat} {b : UInt8} (d : f.disjoint g = true)
    (h : f.at a = some b) : g.at a = none := by
  cases eq : g.at a with
  | none => rfl
  | some c =>
    have x := at_bounds h
    have y := at_bounds eq
    simp only [Fix.disjoint, Bool.or_eq_true, decide_eq_true_eq] at d
    omega

private theorem get_write (base i : Nat) (fs : List Fix) (d : Array UInt8) (h : i < d.size)
    (sep : apart fs = true) (inside : ∀ f ∈ fs, ∀ b, f.at (base + i) = some b → base ≤ f.site) :
    (fs.foldl (write base) d)[i]? = (touched fs (base + i)).or d[i]? := by
  induction fs generalizing d with
  | nil => simp [touched]
  | cons f rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp sep
    have step : (write base d f)[i]? = (f.at (base + i)).or d[i]? := by
      unfold write
      split
      next le =>
        rw [get_poke _ _ _ _ h]
        unfold Fix.at
        by_cases c : f.site - base ≤ i
        · rw [ite_eq_left c, ite_eq_left (by omega),
            show base + i - f.site = i - (f.site - base) by omega]
        · rw [ite_eq_right c, ite_eq_right (by omega)]
      next nle =>
        cases eq : f.at (base + i) with
        | none => rfl
        | some b => exact (nle (inside f (List.mem_cons_self ..) b eq)).elim
    have size : (write base d f).size = d.size := size_write base [f] d
    rw [List.foldl_cons, ih _ (size ▸ h) tail
      (fun g m => inside g (List.mem_cons_of_mem _ m)), step]
    cases eq : f.at (base + i) with
    | none => simp [touched, eq]
    | some b =>
      have others : touched rest (base + i) = none :=
        List.findSome?_eq_none_iff.mpr fun g m =>
          at_disjoint (List.all_eq_true.mp head g m) eq
      simp only [touched] at others
      simp [touched, eq, others]

private theorem byteArray_getElem?_eq (b : ByteArray) (i : Nat) : b[i]? = b.data[i]? := by
  by_cases h : i < b.size
  · have h' : i < b.data.size := h
    simp [h, h']
    rfl
  · have h' : ¬ i < b.data.size := h
    simp [h, h']

def patchSegment (fs : List Fix) (g : Segment) : Segment :=
  { g with data := ⟨fs.foldl (write g.base) g.data.data⟩ }

def patch (img : Image) (fs : List Fix) : Image :=
  ⟨img.entry, img.segments.map (patchSegment fs)⟩

private theorem separated_unique {segs : List Segment} (ok : separated segs = true)
    {g h : Segment} (mg : g ∈ segs) (mh : h ∈ segs) {a : Nat}
    (cg : g.covers a = true) (ch : h.covers a = true) : g = h := by
  induction segs with
  | nil => contradiction
  | cons x rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
    have no : ∀ y ∈ rest, ∀ z : Segment, z = x → z.covers a = true → y.covers a = true →
        False := by
      intro y my z ez cz cy
      subst ez
      have d := List.all_eq_true.mp head y my
      simp only [Image.disjoint, Bool.or_eq_true, decide_eq_true_eq] at d
      simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cz cy
      omega
    rcases List.mem_cons.mp mg with eg | mg' <;> rcases List.mem_cons.mp mh with eh | mh'
    · rw [eg, eh]
    · exact (no h mh' g eg cg ch).elim
    · exact (no g mg' h eh ch cg).elim
    · exact ih tail mg' mh'

private theorem segment_byte {img : Image} {fs : List Fix} (ok : admissible img fs = true)
    {g : Segment} (mem : g ∈ img.segments) {a : Nat} (cov : g.covers a = true) :
    (patchSegment fs g).byte a = (touched fs a).getD (g.byte a) := by
  simp only [admissible, Bool.and_eq_true] at ok
  obtain ⟨⟨image, inside⟩, sep⟩ := ok
  obtain ⟨bounds, layout⟩ := Bool.and_eq_true_iff.mp image
  have base : g.base ≤ a := by
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov
    exact cov.1
  have owner : ∀ f ∈ fs, ∀ b, f.at a = some b →
      g.base ≤ f.site ∧ a < g.base + g.data.size := by
    intro f mf b eq
    obtain ⟨h, mh, w⟩ := List.any_eq_true.mp (List.all_eq_true.mp inside f mf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at w
    have x := at_bounds eq
    have fit := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds h mh)).1
    rw [decide_eq_true_eq] at fit
    have ch : h.covers a = true := by
      simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq]
      omega
    have same := separated_unique layout mem mh cov ch
    subst same
    omega
  have back : g.base + (a - g.base) = a := by omega
  by_cases small : a - g.base < g.data.data.size
  · have eq := get_write g.base (a - g.base) fs g.data.data small sep
      (fun f mf b hit => (owner f mf b (back ▸ hit)).1)
    rw [back] at eq
    simp only [Segment.byte, patchSegment, byteArray_getElem?_eq]
    rw [eq]
    cases touched fs a <;> simp
  · have none : touched fs a = none :=
      List.findSome?_eq_none_iff.mpr fun f mf => by
        cases eq : f.at a with
        | none => rfl
        | some b =>
          have := (owner f mf b eq).2
          have : g.data.size = g.data.data.size := rfl
          omega
    have size := size_write g.base fs g.data.data
    have out : ¬ a - g.base < (fs.foldl (write g.base) g.data.data).size := by omega
    simp only [Segment.byte, patchSegment, none, Option.getD_none, byteArray_getElem?_eq]
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

private theorem find_patch (img : Image) (fs : List Fix) (a : Nat) :
    find (patch img fs) a = (find img a).map (patchSegment fs) := by
  simp only [find, patch, List.find?_map]
  rfl

theorem sealedByte_patch {img : Image} {fs : List Fix} (ok : admissible img fs = true)
    (keep : Nat → Bool) (a : Nat) :
    sealedByte (patch img fs) keep a =
      if keep a then (find img a).map (fun g => (touched fs a).getD (g.byte a)) else none := by
  unfold sealedByte
  split
  · rw [find_patch]
    cases eq : find img a with
    | none => rfl
    | some g =>
      unfold find at eq
      have cov := List.find?_some eq
      exact congrArg some (segment_byte ok (List.mem_of_find?_eq_some eq) cov)
  · rfl

/-- Patching keeps the layout well formed. -/
theorem patch_check {img : Image} (ok : check img = true) (fs : List Fix) :
    check (patch img fs) = true := by
  obtain ⟨bounds, layout⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · refine List.all_eq_true.mpr fun g mem => ?_
    obtain ⟨h, mh, rfl⟩ := List.mem_map.mp mem
    have size : (patchSegment fs h).data.size = h.data.size :=
      size_write h.base fs h.data.data
    rw [size]
    exact List.all_eq_true.mp bounds h mh
  · have all : ∀ segs : List Segment, separated (segs.map (patchSegment fs)) = separated segs := by
      intro segs
      induction segs with
      | nil => rfl
      | cons g rest ih =>
        simp only [List.map_cons, separated, ih, List.all_map]
        rfl
    exact (all _).trans layout

private theorem touched_at {fs : List Fix} (sep : apart fs = true) {f : Fix} (mem : f ∈ fs)
    {a : Nat} {b : UInt8} (hit : f.at a = some b) : touched fs a = some b := by
  induction fs with
  | nil => contradiction
  | cons g rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp sep
    rcases List.mem_cons.mp mem with rfl | later
    · simp [touched, hit]
    have other : g.at a = none := by
      cases eq : g.at a with
      | none => rfl
      | some c =>
        rw [at_disjoint (List.all_eq_true.mp head f later) eq] at hit
        contradiction
    have := ih tail later
    simp only [touched] at this
    simp [touched, other, this]

/-- Every resolved field reads back from the patched image. -/
theorem window_patch {img : Image} {fs : List Fix} (ok : admissible img fs = true)
    {f : Fix} (mem : f ∈ fs) :
    window (patch img fs) (fun _ => true) f.site f.bytes.length = some f.bytes := by
  have parts := ok
  simp only [admissible, Bool.and_eq_true] at parts
  obtain ⟨⟨image, inside⟩, sep⟩ := parts
  obtain ⟨h, mh, w⟩ := List.any_eq_true.mp (List.all_eq_true.mp inside f mem)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at w
  obtain ⟨bounds, layout⟩ := Bool.and_eq_true_iff.mp image
  have fit := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds h mh)).1
  rw [decide_eq_true_eq] at fit
  have each : ∀ k (lt : k < f.bytes.length),
      sealedByte (patch img fs) (fun _ => true) (f.site + k) = some f.bytes[k] := by
    intro k lt
    have hit : f.at (f.site + k) = some f.bytes[k] := by
      simp [Fix.at, lt]
    have cov : h.covers (f.site + k) = true := by
      simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [sealedByte_patch ok]
    cases found : find img (f.site + k) with
    | none =>
      unfold find at found
      exact absurd cov (List.find?_eq_none.mp found h mh)
    | some g => simp [touched_at sep mem hit]
  have read : ∀ (bs : List UInt8) (a : Nat),
      (∀ k (lt : k < bs.length), sealedByte (patch img fs) (fun _ => true) (a + k) = some bs[k]) →
      window (patch img fs) (fun _ => true) a bs.length = some bs := by
    intro bs
    induction bs with
    | nil => intros; rfl
    | cons b rest ih =>
      intro a get
      have first := get 0 (by simp)
      have later := ih (a + 1) fun k lt => by
        have := get (k + 1) (by simpa using lt)
        rwa [show a + 1 + k = a + (k + 1) by omega]
      simp only [Nat.add_zero, List.getElem_cons_zero] at first
      simp [window, first, later]
  exact read f.bytes f.site each

/-- Bytes that no field covers are those of the linked image. -/
theorem sealedByte_untouched {img : Image} {fs : List Fix} (ok : admissible img fs = true)
    {keep : Nat → Bool} (clear : ∀ a, keep a = true → touched fs a = none) (a : Nat) :
    sealedByte (patch img fs) keep a = sealedByte img keep a := by
  rw [sealedByte_patch ok]
  unfold sealedByte
  split
  · rename_i kept
    simp [clear a kept]
  · rfl

/-- No byte of any field belongs to `keep`. -/
def avoids (keep : Nat → Bool) (fs : List Fix) : Bool :=
  fs.all fun f => (List.range f.bytes.length).all fun k => !keep (f.site + k)

theorem avoids_sound {keep : Nat → Bool} {fs : List Fix} (h : avoids keep fs = true)
    (a : Nat) (kept : keep a = true) : touched fs a = none := by
  refine List.findSome?_eq_none_iff.mpr fun f mf => ?_
  cases eq : f.at a with
  | none => rfl
  | some b =>
    have x := at_bounds eq
    have no := List.all_eq_true.mp (List.all_eq_true.mp h f mf) (a - f.site)
      (List.mem_range.mpr (by omega))
    rw [show f.site + (a - f.site) = a by omega, kept] at no
    contradiction

/-! ### Applying a relocation table -/

def resolve (img : Image) (r : Record) : Option Fix :=
  (window img (fun _ => true) r.site r.kind.width).bind fun old =>
    if r.kind.fits (value r (number old)) then
      some ⟨r.site, r.kind.bytes (number old) (value r (number old))⟩
    else none

/-- Resolve every record against the linked bytes and patch the image. Any range,
    alignment, overlap or placement failure rejects the whole table. -/
def relocate (img : Image) (rs : List Record) : Option (List Fix × Image) :=
  (rs.mapM (resolve img)).bind fun fs =>
    if admissible img fs then some (fs, patch img fs) else none

theorem relocate_sound {img out : Image} {rs : List Record} {fs : List Fix}
    (h : relocate img rs = some (fs, out)) :
    rs.mapM (resolve img) = some fs ∧ admissible img fs = true ∧ out = patch img fs := by
  obtain ⟨gs, mapped, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i ok
    cases h
    exact ⟨mapped, ok, rfl⟩
  · contradiction

private theorem mapM_mem {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, x, mem => by cases mem
  | a :: rest, ys, h, x, mem => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, bs, hbs, eq⟩ := h
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨b, List.mem_cons_self .., hb⟩
    obtain ⟨y, my, fy⟩ := mapM_mem f rest bs hbs x later
    exact ⟨y, List.mem_cons_of_mem _ my, fy⟩

/-- Each record is in range and its field holds the encoding of its value in the
    relocated image. -/
theorem relocate_record {img out : Image} {rs : List Record} {fs : List Fix}
    (h : relocate img rs = some (fs, out)) {r : Record} (mem : r ∈ rs) :
    ∃ old, window img (fun _ => true) r.site r.kind.width = some old ∧
      r.kind.fits (value r (number old)) = true ∧
      window out (fun _ => true) r.site r.kind.width =
        some (r.kind.bytes (number old) (value r (number old))) := by
  obtain ⟨mapped, ok, rfl⟩ := relocate_sound h
  obtain ⟨f, mf, res⟩ := mapM_mem _ _ _ mapped r mem
  obtain ⟨old, read, res⟩ := Option.bind_eq_some_iff.mp res
  split at res
  · rename_i fits
    cases res
    have back := window_patch ok mf
    have len : (r.kind.bytes (number old) (value r (number old))).length = r.kind.width := by
      simp [Kind.bytes]
    rw [len] at back
    exact ⟨old, read, fits, back⟩
  · contradiction

end Solver.Machine.Relocation
