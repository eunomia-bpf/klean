import Solver.Llvm.Syntax

/-!
# Block-and-offset byte memory for the LLVM SSA evaluator

A small, zero-dependency memory: a finite map from block numbers to byte
arrays, allocated monotonically.  Multi-byte integers are little-endian and
masked to their declared width; out-of-bounds accesses return `none`.
-/
namespace Klean.Llvm

structure Data where
  bytes : List UInt8 := []
  /-- One bit per byte: `true` once the byte has been written.  Fresh
  allocations start uninitialised so loads from them are detected. -/
  init : List Bool := []
  poison : List Bool := []
  deriving Repr, Inhabited, BEq

structure Mem where
  next : Nat
  blocks : List (Nat × Data)
  deriving Repr, Inhabited, BEq

def Mem.empty : Mem := ⟨1, []⟩

/-- Allocate a fresh block of `size` bytes (all uninitialised). -/
def Mem.alloc (m : Mem) (size : Nat) : Mem × Nat :=
  let b := m.next
  let d : Data := ⟨List.replicate size 0, List.replicate size false, List.replicate size false⟩
  let m' : Mem := { m with next := m.next + 1, blocks := (b, d) :: m.blocks }
  (m', b)

def Mem.block? (m : Mem) (b : Nat) : Option Data :=
  (m.blocks.find? (fun x => x.1 == b)).map Prod.snd

/-- Total block lookup: a missing block reads as an empty byte list. -/
def Mem.bytesOf (m : Mem) (b : Nat) : List UInt8 :=
  match m.block? b with | none => [] | some blk => blk.bytes

/-- Bytes known to have been written. -/
def Mem.initOf (m : Mem) (b : Nat) : List Bool :=
  match m.block? b with | none => [] | some blk => blk.init

/-- Read a byte; `none` if the block is missing, the offset is out of
bounds, or the byte is still uninitialised. -/
def Mem.readByte (m : Mem) (b ofs : Nat) : Option UInt8 :=
  match m.block? b with
  | none => none
  | some blk =>
      if blk.init[ofs]? == some true then blk.bytes[ofs]? else none

/-- Write a byte (marking it initialised); `none` if out of bounds. -/
def Mem.writeByte (m : Mem) (b ofs : Nat) (v : UInt8) (poison := false) : Option Mem :=
  match m.block? b with
  | none => none
  | some blk =>
      match blk.bytes[ofs]? with
      | none => none
      | some _ =>
          let bytes := blk.bytes.set ofs v
          let init := blk.init.set ofs true
          some { m with blocks := m.blocks.map (fun x =>
            if x.1 == b then (b, { bytes, init, poison := blk.poison.set ofs poison }) else x) }

/-- Little-endian load of `w` bytes; `fuel` bounds the loop.
Uninitialised or out-of-bounds bytes give `none`. -/
def Mem.loadLE (m : Mem) (b ofs w : Nat) : Option Nat :=
  let rec go (fuel i acc : Nat) : Option Nat :=
    match fuel with
    | 0 => if i = w then some acc else none
    | fuel' + 1 =>
        if i = w then some acc
        else
          match m.readByte b (ofs + i) with
          | none => none
          | some byte => go fuel' (i + 1) (acc + byte.toNat * 2 ^ (8 * i))
  go (w + 1) 0 0

/-- Little-endian store of the low `w` bytes of `v`. -/
def Mem.storeLE (m : Mem) (b ofs w : Nat) (v : Nat) (poison := false) : Option Mem :=
  let rec go (fuel i : Nat) (acc : Mem) : Option Mem :=
    match fuel with
    | 0 => if i = w then some acc else none
    | fuel' + 1 =>
        if i = w then some acc
        else
          let byte : UInt8 := UInt8.ofNat ((v / 2 ^ (8 * i)) % 256)
          match acc.writeByte b (ofs + i) byte poison with
          | none => none
          | some acc' => go fuel' (i + 1) acc'
  go (w + 1) 0 m

/-- A scalar load overlapping even one poisoned byte is poisoned. -/
def Mem.hasPoison (m : Mem) (b ofs w : Nat) : Bool :=
  match m.block? b with
  | some blk => ((blk.poison.drop ofs).take w).any id
  | none => false

/-- Make every byte of block `b` unwritten again, as in a fresh allocation.
The size is unchanged, and a missing block stays missing. -/
def Mem.forget (m : Mem) (b : Nat) : Mem :=
  { m with blocks := m.blocks.map (fun x =>
    if x.1 == b then (x.1, { x.2 with
      init := List.replicate x.2.init.length false,
      poison := List.replicate x.2.poison.length false }) else x) }

/-- Nesting depth of a type's aggregate/array structure (termination measure). -/
def tyDepth (t : Ty) : Nat :=
  match t with
  | .void => 0
  | .i _ => 0
  | .ptr => 0
  | .arr _ elem => tyDepth elem + 1
  | .agg fields => tyDepthList fields + 1
where
  tyDepthList : List Ty → Nat
  | [] => 0
  | f :: rest => Nat.max (tyDepth f) (tyDepthList rest)

/-- Round `x` up to a multiple of `a` (identity for `a = 0`). -/
def alignTo (x a : Nat) : Nat :=
  if a = 0 then x else ((x + a - 1) / a) * a

/-- ABI alignment of an integer stored in `bytes` bytes under the x86-64 data
layout: the next power of two, at most 16. -/
def intAlign (bytes : Nat) : Nat :=
  if bytes ≤ 1 then 1 else if bytes ≤ 2 then 2 else if bytes ≤ 4 then 4
  else if bytes ≤ 8 then 8 else 16

/-- Byte size and alignment of a type under the x86-64 System V layout
(pointers 8 bytes, structures padded to their largest member alignment).
Total: recursion is bounded by the type's nesting depth. -/
def layoutAux (fuel : Nat) (t : Ty) : Nat × Nat :=
  match fuel with
  | 0 => (0, 1)
  | fuel' + 1 =>
    match t with
    | .void => (0, 1)
    | .i 0 => (0, 1)
    | .i w => ((w + 7) / 8, intAlign ((w + 7) / 8))
    | .ptr => (8, 8)
    | .arr len elem =>
        let (s, a) := layoutAux fuel' elem
        (len * alignTo s a, a)
    | .agg [] => (0, 1)
    | .agg fields =>
        let (sz, a) := layoutFields fuel' fields 0 1
        (alignTo sz a, a)
where
  layoutFields (fuel' : Nat) (fs : List Ty) (off maxA : Nat) : Nat × Nat :=
    match fs with
    | [] => (off, maxA)
    | f :: rest =>
        let (s, a) := layoutAux fuel' f
        layoutFields fuel' rest (alignTo off a + alignTo s a) (Nat.max maxA a)

def layout (t : Ty) : Nat × Nat := layoutAux (tyDepth t + 1) t

def typeSize (t : Ty) : Nat := (layout t).1
def typeAlign (t : Ty) : Nat := (layout t).2
/-- Distance between adjacent objects of this type. `typeSize` is the number of
bytes a load or store accesses, which is smaller for `i24`, `i40`, `i48`, `i56`. -/
def allocSize (t : Ty) : Nat := alignTo (typeSize t) (typeAlign t)

/-- Byte offset of field `idx` inside a struct type (0 for non-aggregates). -/
def fieldOffsetList (t : Ty) (i : Nat) (fs : List Ty) (off : Nat) : Nat :=
  match fs with
  | [] => off
  | f :: rest =>
      let (s, a) := layout f
      let start := alignTo off a
      if i == 0 then start else fieldOffsetList t (i - 1) rest (start + alignTo s a)

def fieldOffset (t : Ty) (idx : Nat) : Nat :=
  match t with
  | .agg fields => fieldOffsetList t idx fields 0
  | _ => 0

/-- Element type of an array (or the type itself). -/
def elemTy (t : Ty) : Ty :=
  match t with | .arr _ e => e | _ => t

/-! ## Byte ranges

A cell keeps the value together with its initialisation and poison bits, so a
copy moves all three. -/

abbrev Cell := UInt8 × Bool × Bool

def Mem.cell (m : Mem) (b i : Nat) : Option Cell := do
  let d ← m.block? b
  return (← d.bytes[i]?, ← d.init[i]?, ← d.poison[i]?)

private def overwrite {α : Type} (l : List α) (ofs : Nat) (new : List α) : List α :=
  l.take ofs ++ new ++ l.drop (ofs + new.length)

private theorem overwrite_get {α : Type} (l new : List α) (ofs i : Nat)
    (fits : ofs + new.length ≤ l.length) :
    (overwrite l ofs new)[i]? =
      if ofs ≤ i ∧ i < ofs + new.length then new[i - ofs]? else l[i]? := by
  have front : (l.take ofs).length = ofs := by rw [List.length_take]; omega
  unfold overwrite
  rw [List.append_assoc, List.getElem?_append, front]
  by_cases before : i < ofs
  · rw [ite_eq_left before, ite_eq_right (by omega), List.getElem?_take_of_lt before]
  · rw [ite_eq_right before, List.getElem?_append]
    by_cases inside : i - ofs < new.length
    · rw [ite_eq_left inside, ite_eq_left (by omega)]
    · rw [ite_eq_right inside, ite_eq_right (by omega), List.getElem?_drop]
      congr 1
      omega

def Mem.replace (m : Mem) (b : Nat) (d : Data) : Mem :=
  { m with blocks := m.blocks.map (fun x => if x.1 == b then (b, d) else x) }

private theorem Mem.block?_replace (m : Mem) (b b' : Nat) (d : Data) :
    (m.replace b d).block? b' =
      if b' = b then (m.block? b).map (fun _ => d) else m.block? b' := by
  simp only [Mem.block?, Mem.replace]
  induction m.blocks with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons]
    by_cases hit : x.1 = b
    · by_cases same : b' = b
      · simp [hit, same]
      · have other : ¬b = b' := Ne.symm same
        simpa [List.find?_cons, hit, same, other] using ih
    · by_cases here : x.1 = b'
      · have other : ¬b' = b := fun h => hit (here.trans h)
        simp [here, other]
      · simpa [List.find?_cons, hit, here] using ih

/-- Replace a range inside one block. The whole range must lie in the block. -/
def Mem.splice (m : Mem) (b ofs : Nat) (cells : List Cell) : Option Mem := do
  let d ← m.block? b
  guard (ofs + cells.length ≤ d.bytes.length ∧ d.init.length = d.bytes.length ∧
    d.poison.length = d.bytes.length)
  return m.replace b
    ⟨overwrite d.bytes ofs (cells.map (·.1)), overwrite d.init ofs (cells.map (·.2.1)),
      overwrite d.poison ofs (cells.map (·.2.2))⟩

/-- Exactly the addressed range changes; every other byte and block is kept. -/
theorem Mem.cell_splice {m m' : Mem} {b ofs : Nat} {cells : List Cell}
    (run : m.splice b ofs cells = some m') (b' i : Nat) :
    m'.cell b' i =
      if b' = b ∧ ofs ≤ i ∧ i < ofs + cells.length then cells[i - ofs]?
      else m.cell b' i := by
  simp only [Mem.splice, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨d, found, _, checked, done⟩ := run
  simp only [guard] at checked
  split at checked
  case isFalse => contradiction
  case isTrue fits =>
    obtain ⟨fits, initLen, poisonLen⟩ := fits
    cases done
    by_cases same : b' = b
    · subst b'
      simp only [Mem.cell, Mem.block?_replace, ↓reduceIte, found, Option.map_some,
        Option.bind_eq_bind, Option.bind_some, true_and]
      rw [overwrite_get _ _ _ _ (by simpa using fits),
        overwrite_get _ _ _ _ (by simpa [initLen] using fits),
        overwrite_get _ _ _ _ (by simpa [poisonLen] using fits)]
      simp only [List.length_map, List.getElem?_map]
      split
      · rename_i inside
        have lt : i - ofs < cells.length := by omega
        simp [List.getElem?_eq_getElem lt]
      · rfl
    · simp [Mem.cell, Mem.block?_replace, same]

/-- A range write issues no block, and the rewritten table keeps its three
lists the same length. -/
theorem Mem.splice_tables {m m' : Mem} {b ofs : Nat} {cells : List Cell}
    (run : m.splice b ofs cells = some m') :
    m'.next = m.next ∧ (∃ d, m.block? b = some d) ∧
    ∀ x ∈ m'.blocks, x ∈ m.blocks ∨
      (x.1 = b ∧ x.2.init.length = x.2.bytes.length ∧
        x.2.poison.length = x.2.bytes.length) := by
  simp only [Mem.splice, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨d, found, _, checked, done⟩ := run
  simp only [guard] at checked
  split at checked
  case isFalse => contradiction
  case isTrue fits =>
    obtain ⟨fits, initLen, poisonLen⟩ := fits
    cases done
    refine ⟨rfl, ⟨d, found⟩, fun x member => ?_⟩
    obtain ⟨y, old, rfl⟩ := List.mem_map.mp member
    split
    · refine .inr ⟨rfl, ?_, ?_⟩ <;>
        simp only [overwrite, List.length_append, List.length_take, List.length_drop,
          List.length_map, initLen, poisonLen]
    · exact .inl old

/-- Write one cell value over `n` bytes. The bound is checked before the list is
built, so an oversized length fails immediately. -/
def Mem.fill (m : Mem) (b ofs n : Nat) (c : Cell) : Option Mem := do
  let d ← m.block? b
  guard (ofs + n ≤ d.bytes.length)
  m.splice b ofs (List.replicate n c)

theorem Mem.cell_fill {m m' : Mem} {b ofs n : Nat} {c : Cell}
    (run : m.fill b ofs n c = some m') (b' i : Nat) :
    m'.cell b' i =
      if b' = b ∧ ofs ≤ i ∧ i < ofs + n then some c else m.cell b' i := by
  simp only [Mem.fill, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨_, _, _, _, run⟩ := run
  rw [Mem.cell_splice run, List.length_replicate]
  split
  · rename_i inside
    rw [List.getElem?_replicate, ite_eq_left (by omega)]
  · rfl

private def Mem.cells (m : Mem) (b ofs : Nat) : Nat → Option (List Cell)
  | 0 => some []
  | n + 1 => do
    let c ← m.cell b ofs
    return c :: (← m.cells b (ofs + 1) n)

private theorem Mem.cells_get {m : Mem} {b : Nat} :
    ∀ {n ofs : Nat} {out : List Cell}, m.cells b ofs n = some out →
      out.length = n ∧ ∀ i, i < n → out[i]? = m.cell b (ofs + i) := by
  intro n
  induction n with
  | zero =>
    intro ofs out run
    cases run
    exact ⟨rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro ofs out run
    simp only [Mem.cells, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run
    obtain ⟨c, head, rest, tail, rfl⟩ := run
    obtain ⟨len, get⟩ := ih tail
    refine ⟨by simp [len], fun i h => ?_⟩
    cases i with
    | zero => simpa using head.symm
    | succ i =>
      rw [List.getElem?_cons_succ, get i (by omega)]
      congr 1
      omega

/-- Read the whole source range before writing, so overlapping ranges copy the
original bytes. -/
def Mem.copy (m : Mem) (db dofs sb sofs n : Nat) : Option Mem := do
  let d ← m.block? sb
  guard (sofs + n ≤ d.bytes.length)
  let cells ← m.cells sb sofs n
  m.splice db dofs cells

theorem Mem.cell_copy {m m' : Mem} {db dofs sb sofs n : Nat}
    (run : m.copy db dofs sb sofs n = some m') (b' i : Nat) :
    m'.cell b' i =
      if b' = db ∧ dofs ≤ i ∧ i < dofs + n then m.cell sb (sofs + (i - dofs))
      else m.cell b' i := by
  simp only [Mem.copy, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨_, _, _, _, cells, read, run⟩ := run
  obtain ⟨len, get⟩ := Mem.cells_get read
  rw [Mem.cell_splice run, len]
  split
  · exact get _ (by omega)
  · rfl

end Klean.Llvm
