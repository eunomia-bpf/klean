import Solver.Binary.Artifact
import Solver.CallGraph.ReadOnly

/-! Bind a symbolic dispatch column to one ET_REL object and one linked image.

A column is keyed by caller and call-site ordinal. Each entry names an ELF64
x86-64 RELA record by section and index. The relocated section, its symbol
table, the relocation type, the referenced symbol and the addend are read from
the object. Every other record applied to that section must have a kind of
known width, and the bytes it writes must miss the slot.
The final word is located through an indexed program header.

Both files must name each target as the extracted definition under the same
graph index does, so an entry cannot pair evidence for one function with a
call edge to another.

The graph has no table identity, so each receipt also takes the slots that
extraction saw the site read, and a column must name exactly those.
This is a static property of the two files. It does not prove which selector
is live, and it does not prove that the linker produced the image from this
object. -/
namespace Solver.CallGraph.Relocation
open Solver.Binary.Artifact

/-- Symbol table, entry, value and size of one named ELF64 symbol. -/
structure Symbol where
  table : Nat
  slot : Nat
  value : Nat
  size : Nat

/-- One element of a column. `offset` is the byte position in the initializer
of `tableName`, as read by the extracted program. -/
structure Entry where
  implementation : Nat
  tableName : List UInt8
  name : List UInt8
  offset : Nat
  rela : Nat
  index : Nat
  inputTable : Symbol
  inputCode : Symbol
  linkedTable : Symbol
  linkedCode : Symbol
  ph : Nat
  fileOffset : Nat

private structure Section where
  header : Nat
  off : Nat
  len : Nat

private def sectionAt (f : File) (i kind : Nat) : Option Section := do
  let sh ← f.field 40 8
  let stride ← f.field 58 2
  let count ← f.field 60 2
  guard (64 ≤ stride && sh + count*stride ≤ f.size && 0 < i && i < count && i < 0xff00)
  let h := sh + i*stride
  guard (f.field (h+4) 4 == some kind)
  let start ← f.field (h+24) 8
  let len ← f.field (h+32) 8
  guard (start + len ≤ f.size)
  return ⟨h, start, len⟩

-- Elf64_Rela and Elf64_Sym both have a 24-byte stride.
private def entryAt (f : File) (s : Section) (i : Nat) : Option Nat := do
  guard (f.field (s.header+56) 8 == some 24 && s.len % 24 == 0 && (i+1)*24 ≤ s.len)
  return s.off + 24*i

/-- Bytes written at `r_offset` by an x86-64 relocation kind: the absolute and
PC-relative data relocations. Kinds that a linker may relax by rewriting
neighbouring bytes, thread-local kinds and all others are unsupported. -/
def width : Nat → Option Nat
  | 1 | 24 => some 8               -- 64, PC64
  | 2 | 4 | 10 | 11 => some 4      -- PC32, PLT32, 32, 32S
  | 12 | 13 => some 2              -- 16, PC16
  | 14 | 15 => some 1              -- 8, PC8
  | _ => none

/-- Width of the write of the RELA record at file position `a`. -/
def extent (obj : File) (a : Nat) : Option Nat :=
  (obj.field (a+8) 8).bind fun info => width (info % 2^32)

/-- Section header `i` adds no second write to the eight bytes at `slot`.
Apart from the named record, every record of a RELA section applied to `data`
has a supported width and writes outside them. REL and CREL sections applied
to `data` are rejected. -/
def Entry.alone (obj : File) (e : Entry) (sh stride data slot i : Nat) : Bool :=
  let h := sh + i*stride
  obj.field (h+44) 4 != some data ||
    match obj.field (h+4) 4 with
    | some 4 => (sectionAt obj i 4).any fun s =>
        obj.field (s.header+56) 8 == some 24 && s.len % 24 == 0 &&
          (List.range (s.len/24)).all fun k =>
            (i == e.rela && k == e.index) ||
              (obj.field (s.off + 24*k) 8).any fun r =>
                (extent obj (s.off + 24*k)).any fun w => r + w ≤ slot || slot + 8 ≤ r
    | some 9 => false
    | some 0x40000014 => false
    | some _ => true
    | none => false

private def directory (obj : File) (rela : Nat) : Option (Section × Nat × Nat × Nat × Nat) := do
  let s ← sectionAt obj rela 4
  let data ← obj.field (s.header+44) 4
  let sh ← obj.field 40 8
  let stride ← obj.field 58 2
  let count ← obj.field 60 2
  return (s, data, sh, stride, count)

def Entry.unique (obj : File) (e : Entry) : Bool :=
  (directory obj e.rela).any fun (_, data, sh, stride, count) =>
    (List.range count).all (e.alone obj sh stride data (e.inputTable.value + e.offset))

/-- The same RELA section can cover many columns. Check adjacent offsets
once, in independent intervals, then reuse the proof for every slot. -/
def Spaced (obj : File) (off lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ x w y, obj.field (off + 24*i) 8 = some x ∧
    extent obj (off + 24*i) = some w ∧ obj.field (off + 24*(i+1)) 8 = some y ∧ x + w ≤ y

def spacing (obj : File) (off lo hi : Nat) : Bool :=
  (List.range (hi-lo)).all fun k =>
    let i := lo+k
    (obj.field (off + 24*i) 8).any fun x =>
      (extent obj (off + 24*i)).any fun w =>
        (obj.field (off + 24*(i+1)) 8).any fun y => x + w ≤ y

variable {obj : File} {off lo mid hi : Nat}

theorem spaced (ok : spacing obj off lo hi = true) : Spaced obj off lo hi := by
  intro i lower upper
  have h := List.all_eq_true.mp ok (i-lo) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le lower, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, w, hw, y, hy, le⟩ := h
  exact ⟨x, w, y, hx, hw, hy, le⟩

theorem Spaced.join (l : Spaced obj off lo mid) (r : Spaced obj off mid hi) :
    Spaced obj off lo hi := fun i a b =>
  if h : i < mid then l i a h else r i (by omega) b

private theorem Spaced.apart (h : Spaced obj off 0 hi) (i j : Nat) (lt : i < j) (le : j ≤ hi) :
    ∃ x w y, obj.field (off + 24*i) 8 = some x ∧ extent obj (off + 24*i) = some w ∧
      obj.field (off + 24*j) 8 = some y ∧ x + w ≤ y := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨x, w, y, hx, hw, hy, gap⟩ := h j (by omega) le
    by_cases eq : i = j
    · exact eq.symm ▸ ⟨x, w, y, hx, hw, hy, gap⟩
    obtain ⟨a, v, b, ha, hv, hb, _⟩ := ih (by omega) (by omega)
    have := Option.some.inj (hb.symm.trans hx)
    exact ⟨a, v, y, ha, hv, hy, by omega⟩

/-- A fast path for one sorted section with no competing relocation sections.
The general checker also supports unordered and split sections. -/
def sole (obj : File) (rela off n : Nat) : Bool :=
  (directory obj rela).any fun (s, data, sh, stride, count) =>
    s.off == off && s.len == n*24 && obj.field (sh + rela*stride + 4) 4 == some 4 &&
    obj.field (s.header+56) 8 == some 24 && (extent obj (off + 24*(n-1))).isSome &&
    (List.range count).all fun i =>
      i == rela || obj.field (sh + i*stride + 44) 4 != some data ||
        (obj.field (sh + i*stride + 4) 4).any fun ty => ty != 4 && ty != 9 && ty != 0x40000014

theorem Entry.uniqueOf {e : Entry} {n : Nat}
    (one : sole obj e.rela off n = true) (sorted : Spaced obj off 0 (n-1))
    (slot : e.index < n ∧ obj.field (off + 24*e.index) 8 = some (e.inputTable.value + e.offset) ∧
      extent obj (off + 24*e.index) = some 8) :
    e.unique obj = true := by
  obtain ⟨⟨s, data, sh, stride, count⟩, dir, h⟩ := (Option.any_eq_true _ _).mp one
  have sec : sectionAt obj e.rela 4 = some s := by
    unfold directory at dir
    cases eq : sectionAt obj e.rela 4 <;> simp [eq] at dir
    simp [Option.bind_eq_some_iff] at dir
    grind only
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨base, size⟩, kind⟩, stridden⟩, final⟩, all⟩ := h
  simp only [unique, dir, Option.any_some]
  apply List.all_eq_true.mpr
  intro i mem
  have other := List.all_eq_true.mp all i mem
  unfold alone
  by_cases same : i = e.rela
  · subst i
    simp only [kind, sec, Option.any_some, stridden, size, Nat.mul_mod_left,
      Nat.mul_div_cancel _ (by decide : 0 < 24), base, beq_self_eq_true, Bool.true_and,
      Bool.or_eq_true]
    right
    apply List.all_eq_true.mpr
    intro k hk
    have lim := List.mem_range.mp hk
    obtain ⟨atIndex, word, eight⟩ := slot
    rcases Nat.lt_trichotomy k e.index with lt | eq | gt
    · obtain ⟨x, w, y, a, known, b, gap⟩ := sorted.apart k e.index lt (by omega)
      rw [word] at b
      simp [a, known, Option.some.inj b, gap]
    · simp [eq]
    · obtain ⟨x, w, y, a, known, b, gap⟩ := sorted.apart e.index k gt (by omega)
      rw [word] at a
      rw [eight] at known
      obtain rfl := Option.some.inj known
      have supported : ∃ w, extent obj (off + 24*k) = some w := by
        by_cases last : k = n - 1
        · exact last ▸ Option.isSome_iff_exists.mp final
        · obtain ⟨_, w, _, _, known, _, _⟩ := sorted k (by omega) (by omega)
          exact ⟨w, known⟩
      obtain ⟨w, known⟩ := supported
      simp [b, known, Option.some.inj a, gap]
  · simp [same, Option.any_eq_true] at other
    rcases other with neq | ⟨t, ht, ⟨ht4, ht9⟩, htC⟩
    · simp [neq]
    · simp [ht]

/-- The record relocates `offset` bytes into the named object with the
absolute address of the named function. A section symbol plus addend is
accepted because the sum is compared in the function's own section. -/
private def Entry.relocatesAt (obj : File) (codeSlot : Bool) (e : Entry) : Bool := Option.isSome do
  guard (obj.field 16 2 == some 1 && obj.field 18 2 == some 62)
  let relas ← sectionAt obj e.rela 4
  let data ← obj.field (relas.header+44) 4
  let link ← obj.field (relas.header+40) 4
  guard (link == e.inputTable.table && link == e.inputCode.table)
  let _ ← sectionAt obj data 1
  let syms ← sectionAt obj link 2
  let rel ← entryAt obj relas e.index
  guard (obj.field rel 8 == some (e.inputTable.value + e.offset) &&
    e.offset + (if codeSlot then 4 else 8) ≤ e.inputTable.size)
  let info ← obj.field (rel+8) 8
  -- R_X86_64_64 or R_X86_64_32S against a defined, nonzero symbol entry.
  guard (info % 2^32 == (if codeSlot then 11 else 1) && info / 2^32 != 0)
  let addend ← obj.field (rel+16) 8
  guard (addend < 2^63)
  let sym ← entryAt obj syms (info / 2^32)
  let code ← obj.field (sym+6) 2
  let value ← obj.field (sym+8) 8
  guard (value + addend == e.inputCode.value && (!codeSlot || code == data))
  let table ← entryAt obj syms e.inputTable.slot
  guard (obj.field (table+6) 2 == some data)
  let fn ← entryAt obj syms e.inputCode.slot
  guard (obj.field (fn+6) 2 == some code)
  guard (obj.symbol e.inputTable.table e.inputTable.slot e.inputTable.value
    e.inputTable.size codeSlot (some e.tableName))
  guard (obj.symbol e.inputCode.table e.inputCode.slot e.inputCode.value
    e.inputCode.size true (some e.name))
  return ()

/-- The same column position is file-backed by the indexed PT_LOAD header. -/
private def Entry.placedAt (linked : File) (codeSlot : Bool) (e : Entry) : Bool := Option.isSome do
  guard ((linked.field 16 2 == some 2 || linked.field 16 2 == some 3) &&
    linked.field 18 2 == some 62)
  let phoff ← linked.field 32 8
  let stride ← linked.field 54 2
  let count ← linked.field 56 2
  guard (56 ≤ stride && e.ph < count && phoff + count*stride ≤ linked.size)
  let h := phoff + e.ph*stride
  guard (linked.field h 4 == some 1)
  let off ← linked.field (h+8) 8
  let base ← linked.field (h+16) 8
  let len ← linked.field (h+32) 8
  let slot := e.linkedTable.value + e.offset
  let width := if codeSlot then 4 else 8
  guard (e.offset + width ≤ e.linkedTable.size && base ≤ slot && slot + width ≤ base + len &&
    off + len ≤ linked.size && e.fileOffset == off + (slot - base))
  guard (linked.symbol e.linkedTable.table e.linkedTable.slot e.linkedTable.value
    e.linkedTable.size codeSlot (some e.tableName))
  guard (linked.symbol e.linkedCode.table e.linkedCode.slot e.linkedCode.value
    e.linkedCode.size true (some e.name))
  return ()

def Entry.relocates (obj : File) (e : Entry) := e.relocatesAt obj false
def Entry.placed (linked : File) (e : Entry) := e.placedAt linked false

def Entry.check (obj linked : File) (e : Entry) : Bool :=
  e.relocates obj && e.unique obj && e.placed linked &&
    linked.field e.fileOffset 8 == some e.linkedCode.value

/-- The ELF function name is the UTF-8 name of the extracted definition that
`targets` selects at the entry's graph index, and that definition has the
implementation identity of the graph row. -/
def Entry.named (g : Graph) (targets : ReadOnly.Image) (e : Entry) : Bool :=
  (g.lookup e.implementation).any fun row =>
    (targets.lookup e.implementation).any fun b =>
      row.implementation == b.implementation && b.fn.name.toUTF8.data.toList == e.name

/-- `ordinal` indexes the caller's call sites in extraction order. -/
structure Column where
  caller : Nat
  ordinal : Nat
  entries : List Entry

def Column.implementations (c : Column) : List Nat := c.entries.map Entry.implementation

/-- Table name and byte offset of each element, in column order. -/
def Column.slots (c : Column) : List (List UInt8 × Nat) :=
  c.entries.map fun e => (e.tableName, e.offset)

/-- What extraction saw one call site read. -/
structure Read where
  caller : Nat
  ordinal : Nat
  slots : List (List UInt8 × Nat)

def Column.reads (rs : List Read) (c : Column) : Bool :=
  let key := fun r : Read => r.caller == c.caller && r.ordinal == c.ordinal
  (rs.filter key).length == 1 && (rs.find? key).any fun r => r.slots == c.slots

-- No extra implementation may enter a relocation-backed target set.
def exactSite (js : List Nat) : Site → Bool
  | .unknown .. | .candidate .. => false
  | .known _ _ _ t => (t.updates.isEmpty && t.initial == js) && t.targets.all js.contains

-- The same coverage for a site whose installation is not established.
def exactCandidate (js : List Nat) : Site → Bool
  | .candidate _ _ _ t .. => (t.updates.isEmpty && t.initial == js) && t.targets.all js.contains
  | _ => false

def Column.agrees (g : Graph) (rs : List Read) (c : Column) : Bool :=
  c.reads rs && !c.entries.isEmpty &&
    (g.lookup c.caller).any fun row => row.sites[c.ordinal]?.any fun site =>
      exactSite c.implementations site && checkSite g row site

def Column.check (g : Graph) (targets : ReadOnly.Image) (rs : List Read) (obj linked : File)
    (c : Column) : Bool :=
  c.agrees g rs && c.entries.all (Entry.named g targets) && c.entries.all (Entry.check obj linked)

theorem checkedCons {linked : File} {e : Entry} {es : List Entry}
    (unique : e.unique obj = true)
    (entry : (e.relocates obj && e.placed linked &&
      linked.field e.fileOffset 8 == some e.linkedCode.value) = true)
    (rest : es.all (Entry.check obj linked) = true) :
    (e :: es).all (Entry.check obj linked) = true := by
  simpa only [List.all_cons, Entry.check, unique, rest, Bool.and_true] using entry

def Column.Bound (g : Graph) (targets : ReadOnly.Image) (rs : List Read) (obj linked : File)
    (c : Column) : Prop :=
  (∃ r ∈ rs, r.caller = c.caller ∧ r.ordinal = c.ordinal ∧ r.slots = c.slots) ∧
  (∃ row site, g.lookup c.caller = some row ∧ row.sites[c.ordinal]? = some site ∧
    exactSite c.implementations site = true ∧ checkSite g row site = true) ∧
  ∀ (i : Nat) (e : Entry), c.entries[i]? = some e →
    e.relocates obj = true ∧ e.unique obj = true ∧ e.placed linked = true ∧
    linked.field e.fileOffset 8 = some e.linkedCode.value ∧
    c.implementations[i]? = some e.implementation ∧
    ∃ row body, g.lookup e.implementation = some row ∧
      targets.lookup e.implementation = some body ∧
      row.implementation = body.implementation ∧ body.fn.name.toUTF8.data.toList = e.name

theorem Column.bound {g : Graph} {targets : ReadOnly.Image} {rs : List Read}
    {obj linked : File} {c : Column} (ok : c.check g targets rs obj linked = true) :
    c.Bound g targets rs obj linked := by
  simp only [check, agrees, reads, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, read⟩, _⟩, site⟩, names⟩, all⟩ := ok
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, found, same⟩ := (Option.any_eq_true _ _).mp read
    have key := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    exact ⟨r, List.mem_of_find?_eq_some found, key.1, key.2, beq_iff_eq.mp same⟩
  · cases found : g.lookup c.caller with
    | none => simp [found] at site
    | some row =>
      cases at_ : row.sites[c.ordinal]? with
      | none => simp [found, at_] at site
      | some s => exact ⟨row, s, rfl, at_, by simpa [found, at_] using site⟩
  · intro i e hit
    have one := List.all_eq_true.mp all e (List.mem_of_getElem? hit)
    simp only [Entry.check, Bool.and_eq_true, beq_iff_eq] at one
    have named := List.all_eq_true.mp names e (List.mem_of_getElem? hit)
    obtain ⟨row, found, body⟩ := (Option.any_eq_true _ _).mp named
    obtain ⟨b, selected, same⟩ := (Option.any_eq_true _ _).mp body
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact ⟨one.1.1.1, one.1.1.2, one.1.2, one.2, by simp [implementations, List.getElem?_map, hit],
      row, b, found, selected, same.1, same.2⟩

/-! A second kind of binding uses the signed immediates of a code
symbol, not the initial contents of a data symbol. Every incoming phi
alternative must have a matching relocation and a matching sign-extended
linked value in that installer. The reaching store remains explicit:
other initializers, writes and intervening interference are not excluded. -/
open Klean.Llvm

def Entry.immediate (obj linked : File) (e : Entry) : Bool :=
  e.relocatesAt obj true && e.placedAt linked true &&
    e.inputCode.value + e.linkedTable.value == e.linkedCode.value + e.inputTable.value &&
    (linked.field e.fileOffset 4).any fun v =>
      (if v < 2^31 then v else v + (2^64 - 2^32)) == e.linkedCode.value

private def definition (f : Fn) (r : String) : Option Instr := do
  let [s] := (f.blocks.flatMap Block.body).filter (·.result == some r) | none
  return s.body

private def byteField (f : Fn) (addr : Val) (offset : Nat) : Option Val := do
  let .reg r := addr | none
  let .gep (.i 8) (.reg base) [⟨.i 64, .int 64 k⟩] ← definition f r | none
  guard (k == offset && offset < 2^63)
  return .reg base

private def parameterField (f : Fn) (addr : Val) (offset : Nat) : Option Val := do
  let .reg base ← byteField f addr offset | none
  guard (f.params.any fun (r, ty) => match ty with | .ptr => r == base | _ => false)
  return .reg base

structure Installation where
  writer : Nat
  phi : String
  field : Nat
  entries : List Entry

def Installation.stores (a : Installation) (f : Fn) : Bool := Option.isSome do
  let .phi .ptr pairs ← definition f a.phi | none
  let names ← pairs.mapM fun (v, _) => do
    let .glob n := v | none
    return n.toUTF8.data.toList
  guard (!names.isEmpty && names == a.entries.map Entry.name)
  guard (a.entries.all (fun e => e.tableName == f.name.toUTF8.data.toList))
  guard (f.blocks.any fun b => b.body.any fun s =>
    match s.body with
    | .store .ptr dst (.reg r) _ => r == a.phi && (parameterField f dst a.field).isSome
    | _ => false)
  return ()

def Installation.check (g : Graph) (img : ReadOnly.Image) (obj linked : File)
    (a : Installation) : Bool :=
  ((g.lookup a.writer).any fun r => (img.lookup a.writer).any fun b =>
    r.implementation == b.implementation && a.stores b.fn) &&
  a.entries.all fun e => e.named g img && e.immediate obj linked

def Installation.Bound (g : Graph) (img : ReadOnly.Image) (obj linked : File)
    (a : Installation) : Prop :=
  (∃ r b, g.lookup a.writer = some r ∧ img.lookup a.writer = some b ∧
    r.implementation = b.implementation ∧ a.stores b.fn = true) ∧
  ∀ e ∈ a.entries, e.named g img = true ∧ e.immediate obj linked = true

theorem Installation.bound {g img obj linked a}
    (ok : Installation.check g img obj linked a = true) : a.Bound g img obj linked := by
  simp only [check, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨r, hr, b, hb, eq, store⟩, all⟩ := ok
  exact ⟨⟨r, b, hr, hb, eq, store⟩, all⟩

-- One imported call slot in extraction order: an ordinary call carries its
-- call record, while an `invoke` or non-assembly `callbr` occupies a slot
-- (the row's `sites` include them) without being a plain call. The ordinal
-- assignment must match extraction's site list so a receipt cannot name a
-- later call while the graph row names an earlier terminator site.
private def callPositions (f : Fn) : List (Nat × Nat × Call) :=
  (List.range f.blocks.length).flatMap fun b =>
    (List.range ((f.blocks[b]?).map (·.body.length) |>.getD 0)).flatMap fun i =>
      match (f.blocks[b]?).bind (·.body[i]?) with
      | some s => (match s.body with
          | .call c => match c.callee with
            | .asm .. => []
            | _ => if Effect.localCall c then [] else [(b, i, c)]
          | _ => [])
      | none => []

/-- Every graph site denotes, by its carried `(block, index)`, exactly
the `k`-th emitted call statement, and vice versa. A prepended
terminator slot (`invoke` / `callbr`) plus an appended unmatched call
cancel in a length check, so the pairing is checked statement by
statement, not by cardinality. Terminator slots have no graph `Site`;
the ordinal still counts them, so `readsField` indexes the full slot
list after `sitesMatch` fixes the ordinary positions. -/
def sitesMatch (f : Fn) (sites : List Site) : Bool :=
  let positions := callPositions f
  positions.length == sites.length &&
    (sites.zip positions).all fun (site, ⟨b, i, _⟩) =>
      match site with
      | .known sb si _ _ => sb == b && si == i
      | .unknown sb si _ _ => sb == b && si == i
      | .candidate sb si _ _ _ _ => sb == b && si == i

private def slotPositions (f : Fn) : List (Option Call) :=
  f.blocks.flatMap fun b =>
    (b.body.filterMap fun s =>
      match s.body with
      | .call c => match c.callee with
        | .asm .. => none
        | _ => if Effect.localCall c then none else some (some c)
      | .extram "invoke" .. => some none
      | _ => none)
    ++ (match b.term with
        | .callbr c _ _ =>
          match c.callee with
          | .asm .. => []
          | _ => [none]
        | _ => [])

-- Re-read the indirect instruction at the graph ordinal, counting every
-- imported call site in extraction order: ordinary calls, `invoke` and
-- non-assembly `callbr`. Local instructions and inline assembly are skipped.
-- Only an ordinary indirect call can satisfy the field-read receipt.
def readsField (f : Fn) (sites : List Site) (index field : Nat) (passesBase := true)
    (siteCount : Option Nat := none) : Bool := Option.isSome do
  guard (sitesMatch f sites)
  let slots := slotPositions f
  guard (siteCount.all (· == slots.length))
  let entry ← slots[index]?
  let c ← entry
  let .indirect (.reg reg) := c.callee | none
  let .load .ptr addr _ ← definition f reg | none
  let base ← byteField f addr field
  guard (!passesBase || c.args.head? == some base)
  return ()

/-- Dynamic table receivers need the actual load and byte displacement in
the caller as well as every relocation in the column. Which table object
the receiver designates, and persistence until dispatch, remain external. -/
def Column.receiver (g : Graph) (f : Fn) (id field : Nat) (c : Column) : Bool :=
  ((g.lookup c.caller).any fun r =>
    r.implementation == id && readsField f r.sites c.ordinal field false) &&
    c.entries.all (·.offset == field)

theorem Column.selected {g img rs obj linked f id field c}
    (bound : Column.Bound g img rs obj linked c)
    (ok : c.receiver g f id field = true) :
    c.Bound g img rs obj linked ∧
      (∃ r, g.lookup c.caller = some r ∧ r.implementation = id ∧
        readsField f r.sites c.ordinal field false = true) ∧
      ∀ e ∈ c.entries, e.offset = field := by
  simp only [receiver, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨bound, ok.1, ok.2⟩

structure Use where
  caller : Nat
  ordinal : Nat

def Use.check (g : Graph) (img : ReadOnly.Image) (a : Installation) (u : Use) : Bool :=
  (g.lookup u.caller).any fun r => (img.lookup u.caller).any fun b =>
    r.implementation == b.implementation &&
    readsField b.fn r.sites u.ordinal a.field true (some r.sites.length) &&
    (r.sites[u.ordinal]?).any fun site =>
      checkSite g r site && exactCandidate (a.entries.map Entry.implementation) site

def Use.Bound (g : Graph) (img : ReadOnly.Image) (obj linked : File)
    (a : Installation) (u : Use) : Prop :=
  a.Bound g img obj linked ∧ u.check g img a = true ∧
  ∀ e ∈ a.entries, e.named g img = true ∧ e.immediate obj linked = true ∧
    ∃ r block index abi t w c, g.lookup u.caller = some r ∧ r.sites[u.ordinal]? = some (.candidate block index abi t w c) ∧
      e.implementation ∈ t.targets

theorem Use.bound {g img obj linked a u}
    (installed : Installation.Bound g img obj linked a) (ok : Use.check g img a u = true) :
    u.Bound g img obj linked a := by
  refine ⟨installed, ok, fun e mem => ⟨(installed.2 e mem).1, (installed.2 e mem).2, ?_⟩⟩
  simp only [check, Option.any_eq_true, Bool.and_eq_true] at ok
  obtain ⟨r, hr, _, _, _, site, hs, good, exactMatch⟩ := ok
  cases site with
  | unknown => simp [exactCandidate] at exactMatch
  | known => simp [exactCandidate] at exactMatch
  | candidate b i abi t w c =>
    refine ⟨r, b, i, abi, t, w, c, hr, hs, ?_⟩
    have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2).2
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp exactMatch).1).2
    exact of_decide_eq_true (all _ (List.mem_append_left _ (eq.symm ▸ List.mem_map_of_mem mem)))

/-- Exact coverage in both directions, including repeated phi alternatives.
This transfers an all-target property without treating one good arm as a
proof for the other implementations. -/
theorem Use.Bound.targets {g img obj linked a u} (binding : Use.Bound g img obj linked a u) :
    ∃ r block index abi t w c, g.lookup u.caller = some r ∧ r.sites[u.ordinal]? = some (.candidate block index abi t w c) ∧
      ∀ j, j ∈ t.targets ↔ ∃ e ∈ a.entries, e.implementation = j ∧
        e.named g img = true ∧ e.immediate obj linked = true := by
  have ok := binding.2.1
  simp only [Use.check, Option.any_eq_true, Bool.and_eq_true] at ok
  obtain ⟨r, hr, _, _, _, site, hs, good, same⟩ := ok
  cases site with
  | unknown => simp [exactCandidate] at same
  | known => simp [exactCandidate] at same
  | candidate b i abi t w c =>
    refine ⟨r, b, i, abi, t, w, c, hr, hs, fun j => ⟨fun hit => ?_, ?_⟩⟩
    · have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).2 j hit
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
      exact ⟨e, he, rfl, binding.1.2 e he⟩
    · rintro ⟨e, he, rfl, _, _⟩
      obtain ⟨_, _, row, _, _, abi, t, w, c, hrow, hsite, ht⟩ := binding.2.2 e he
      rw [hr] at hrow
      cases Option.some.inj hrow
      rw [hs] at hsite
      cases Option.some.inj hsite
      exact ht

/-! A transitive store footprint for installed callbacks. Every ordinary
store must name a global. Inline assembly remains a distinct opaque event,
including possible device effects. Any unbound call opens the footprint.
No assertion about aliasing or a template's hardware effects is implicit. -/
namespace Footprint

inductive Action where
  | store (name : String)
  | assembly (text : String)
  | invoke (index : Nat)
  | unknown
  deriving DecidableEq

def classify (img : ReadOnly.Image) (r : Row) (b : ReadOnly.Body) (st : Stmt) : Option Action :=
  match st.body with
  | .extram .. => some .unknown
  | .store _ (.glob n) _ _ => some (.store n)
  | .store .. => some .unknown
  | .call c =>
    if (scalarCall c).isSome then none else
    match c.callee with
    | .asm text _ => some (.assembly text)
    | .fn n =>
      let js := b.targets c
      match js with
      | [j] => if r.sites.any (ReadOnly.matchesSite js) &&
          (img.lookup j).any (·.fn.name == n) then some (.invoke j) else some .unknown
      | _ => some .unknown
    | _ => some .unknown
  | _ => none

def actions (g : Graph) (img : ReadOnly.Image) (i : Nat) : List Action :=
  match g.lookup i, img.lookup i with
  | some r, some b =>
    if r.implementation == b.implementation && b.fn.blocks.any (·.label == "entry") then
      b.fn.blocks.flatMap fun block =>
        if !Effect.localTerm block.term then [.unknown] else
        block.body.filterMap (classify img r b)
    else [.unknown]
  | _, _ => [.unknown]

/-- Overapproximate all paths, including calls in untaken blocks. An
unclassified operation may produce *any* store or assembly event. -/
inductive Emits (g : Graph) (img : ReadOnly.Image) : Nat → Action → Prop where
  | store {i n} : .store n ∈ actions g img i → Emits g img i (.store n)
  | assembly {i t} : .assembly t ∈ actions g img i → Emits g img i (.assembly t)
  | unknown {i a} : .unknown ∈ actions g img i → Emits g img i a
  | nested {i j a} : .invoke j ∈ actions g img i → Emits g img j a → Emits g img i a

structure Spec where
  bodies : List Nat
  globals : List String
  templates : List String

def Spec.permits (p : Spec) : Action → Bool
  | .store n => p.globals.contains n
  | .assembly t => p.templates.contains t
  | .invoke j => p.bodies.contains j
  | .unknown => false

def check (g : Graph) (img : ReadOnly.Image) (a : Installation) (p : Spec) : Bool :=
  (a.entries.all fun e => p.bodies.contains e.implementation) &&
    p.bodies.all fun i => (actions g img i).all p.permits

theorem sound {g img a p} (ok : check g img a p = true) {i event}
    (hit : Emits g img i event) (mem : i ∈ p.bodies) :
    (∃ n ∈ p.globals, event = .store n) ∨ (∃ t ∈ p.templates, event = .assembly t) := by
  have allowed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  induction hit with
  | store h => exact .inl ⟨_, List.contains_iff_mem.mp (List.all_eq_true.mp (allowed _ mem) _ h), rfl⟩
  | assembly h => exact .inr ⟨_, List.contains_iff_mem.mp (List.all_eq_true.mp (allowed _ mem) _ h), rfl⟩
  | unknown h =>
    have bad : false = true := List.all_eq_true.mp (allowed _ mem) _ h
    contradiction
  | nested h _ ih => exact ih (List.contains_iff_mem.mp (List.all_eq_true.mp (allowed _ mem) _ h))

/-- Follow ordinary store instructions through direct calls, independently
of the proposed global set and of the event classifier. -/
inductive Store (img : ReadOnly.Image) : Nat → Ty → Val → Prop where
  | here {i b block dst ty ptr value align}
      (body : img.lookup i = some b) (atBlock : block ∈ b.fn.blocks)
      (st : ⟨dst, .store ty ptr value align⟩ ∈ block.body) : Store img i ty ptr
  | call {i b block dst c j ty ptr}
      (body : img.lookup i = some b) (atBlock : block ∈ b.fn.blocks)
      (st : ⟨dst, .call c⟩ ∈ block.body) (external : (scalarCall c).isSome = false)
      (selected : j ∈ b.targets c) (child : Store img j ty ptr) : Store img i ty ptr

private theorem permitted {g img a p i b block st} (ok : check g img a p = true)
    (mem : i ∈ p.bodies) (body : img.lookup i = some b) (atBlock : block ∈ b.fn.blocks)
    (here : st ∈ block.body) :
    ∃ r, ∀ e, classify img r b st = some e → p.permits e = true := by
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem
  rw [actions, body] at all
  cases row : g.lookup i with
  | none => simp [row, Spec.permits] at all
  | some r =>
    refine ⟨r, fun e h => ?_⟩
    rw [row] at all
    dsimp only at all
    split at all
    · have each := List.all_eq_true.mp all
      cases ht : Effect.localTerm block.term with
      | true =>
        apply each
        refine List.mem_flatMap.mpr ⟨block, atBlock, ?_⟩
        simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_filterMap.mpr ⟨st, here, h⟩
      | false =>
        have bad := each .unknown (List.mem_flatMap.mpr ⟨block, atBlock, by simp [ht]⟩)
        contradiction
    · simp [Spec.permits] at all

theorem store {g img a p i ty ptr} (ok : check g img a p = true)
    (hit : Store img i ty ptr) (mem : i ∈ p.bodies) :
    ∃ n ∈ p.globals, ptr = .glob n := by
  induction hit with
  | @here _ _ _ _ _ ptr _ _ body blk st =>
    obtain ⟨r, allowed⟩ := permitted ok mem body blk st
    cases ptr <;> first
      | exact ⟨_, List.contains_iff_mem.mp (allowed _ rfl), rfl⟩
      | have bad : false = true := allowed .unknown rfl; contradiction
  | @call i b block dst c j ty ptr body blk st ext selected _ ih =>
    obtain ⟨r, allowed⟩ := permitted ok mem body blk st
    apply ih
    cases hc : c.callee with
    | fn n =>
      simp only [classify, ext, Bool.false_eq_true, ↓reduceIte, hc] at allowed
      cases targets : b.targets c with
      | nil => simp [targets] at selected
      | cons k ks =>
        cases ks with
        | nil =>
          have eq : j = k := by simpa [targets] using selected
          subst k
          simp only [targets] at allowed
          split at allowed
          · exact List.contains_iff_mem.mp (allowed _ rfl)
          · have bad : false = true := allowed _ rfl
            contradiction
        | cons =>
          have bad : false = true := allowed .unknown (by simp [targets])
          contradiction
    | asm => simp [ReadOnly.Body.targets, hc] at selected
    | indirect =>
      have bad : false = true := allowed .unknown (by simp [classify, ext, hc])
      contradiction

/-- Every successful shared store resolves at a listed global. This also
covers poison stores. The address map may change between accesses. -/
def Confined (img : ReadOnly.Image) (i : Nat) (p : Spec) : Prop :=
  ∀ ty ptr, Store img i ty ptr → ∀ (resolve : Effect.Resolve) rt pa w,
    Effect.access resolve rt ty ptr = some (pa, w) →
      ∃ n ∈ p.globals, resolve rt (rt.globalAddr n) w = some pa

theorem confined {g img a p i} (ok : check g img a p = true) (mem : i ∈ p.bodies) :
    Confined img i p := by
  intro ty ptr hit resolve rt pa w acc
  obtain ⟨n, hn, rfl⟩ := store ok hit mem
  refine ⟨n, hn, ?_⟩
  simp [Effect.access, evalVal, evalScalar, Scalar.concrete, Option.bind_eq_some_iff] at acc
  grind

def Closed (g : Graph) (img : ReadOnly.Image) (u : Use) (p : Spec) : Prop :=
  ∃ r block index abi t w c, g.lookup u.caller = some r ∧ r.sites[u.ordinal]? = some (.candidate block index abi t w c) ∧
    ∀ i ∈ t.targets, Confined img i p ∧ ∀ event, Emits g img i event →
      (∃ n ∈ p.globals, event = .store n) ∨ (∃ text ∈ p.templates, event = .assembly text)

theorem closed {g img obj linked a u p}
    (binding : Use.Bound g img obj linked a u) (ok : check g img a p = true) : Closed g img u p := by
  obtain ⟨r, b, i, abi, t, w, c, row, site, exactSet⟩ := binding.targets
  refine ⟨r, b, i, abi, t, w, c, row, site, ?_⟩
  intro i mem
  obtain ⟨e, he, rfl, _⟩ := (exactSet i).mp mem
  have body := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ he)
  exact ⟨confined ok body, fun _ hit => sound ok hit body⟩

end Footprint

end Solver.CallGraph.Relocation
