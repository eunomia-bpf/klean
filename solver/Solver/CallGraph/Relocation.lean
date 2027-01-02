import Solver.Binary.Artifact
import Solver.CallGraph.ReadOnly

/-! Bind a symbolic dispatch column to one ET_REL object and one linked image.

A column is keyed by caller and call-site ordinal. Each entry names an ELF64
x86-64 RELA record by section and index. The relocated section, its symbol
table, the relocation type, the referenced symbol and the addend are read from
the object. No other record applied to that section may overlap the slot.
The final word is located through an indexed program header.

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

/-- Section header `i` adds no second write to the eight bytes at `slot`.
A RELA section applied to `data` may overlap them only with the named record.
REL and CREL sections applied to `data` are rejected. -/
def Entry.alone (obj : File) (e : Entry) (sh stride data slot i : Nat) : Bool :=
  let h := sh + i*stride
  obj.field (h+44) 4 != some data ||
    match obj.field (h+4) 4 with
    | some 4 => (sectionAt obj i 4).any fun s =>
        s.len % 24 == 0 && (List.range (s.len/24)).all fun k =>
          (i == e.rela && k == e.index) ||
            (obj.field (s.off + 24*k) 8).any fun r => r + 8 ≤ slot || slot + 8 ≤ r
    | some 9 => false
    | some 0x40000014 => false
    | some _ => true
    | none => false

def Entry.unique (obj : File) (e : Entry) : Bool := Option.isSome do
  let relas ← sectionAt obj e.rela 4
  let data ← obj.field (relas.header+44) 4
  let sh ← obj.field 40 8
  let stride ← obj.field 58 2
  let count ← obj.field 60 2
  guard ((List.range count).all
    (e.alone obj sh stride data (e.inputTable.value + e.offset)))

/-- The record relocates `offset` bytes into the named object with the
absolute address of the named function. A section symbol plus addend is
accepted because the sum is compared in the function's own section. -/
def Entry.relocates (obj : File) (e : Entry) : Bool := Option.isSome do
  guard (obj.field 16 2 == some 1 && obj.field 18 2 == some 62)
  let relas ← sectionAt obj e.rela 4
  let data ← obj.field (relas.header+44) 4
  let link ← obj.field (relas.header+40) 4
  guard (link == e.inputTable.table && link == e.inputCode.table)
  let _ ← sectionAt obj data 1
  let syms ← sectionAt obj link 2
  let rel ← entryAt obj relas e.index
  guard (obj.field rel 8 == some (e.inputTable.value + e.offset) &&
    e.offset + 8 ≤ e.inputTable.size)
  let info ← obj.field (rel+8) 8
  -- R_X86_64_64 against a defined, nonzero symbol entry.
  guard (info % 2^32 == 1 && info / 2^32 != 0)
  let addend ← obj.field (rel+16) 8
  guard (addend < 2^63)
  let sym ← entryAt obj syms (info / 2^32)
  let code ← obj.field (sym+6) 2
  let value ← obj.field (sym+8) 8
  guard (value + addend == e.inputCode.value)
  let table ← entryAt obj syms e.inputTable.slot
  guard (obj.field (table+6) 2 == some data)
  let fn ← entryAt obj syms e.inputCode.slot
  guard (obj.field (fn+6) 2 == some code)
  guard (obj.symbol e.inputTable.table e.inputTable.slot e.inputTable.value
    e.inputTable.size false (some e.tableName))
  guard (obj.symbol e.inputCode.table e.inputCode.slot e.inputCode.value
    e.inputCode.size true (some e.name))
  return ()

/-- The same column position is file-backed by the indexed PT_LOAD header. -/
def Entry.placed (linked : File) (e : Entry) : Bool := Option.isSome do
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
  guard (e.offset + 8 ≤ e.linkedTable.size && base ≤ slot && slot + 8 ≤ base + len &&
    off + len ≤ linked.size && e.fileOffset == off + (slot - base))
  guard (linked.symbol e.linkedTable.table e.linkedTable.slot e.linkedTable.value
    e.linkedTable.size false (some e.tableName))
  guard (linked.symbol e.linkedCode.table e.linkedCode.slot e.linkedCode.value
    e.linkedCode.size true (some e.name))
  return ()

def Entry.check (obj linked : File) (e : Entry) : Bool :=
  e.relocates obj && e.unique obj && e.placed linked &&
    linked.field e.fileOffset 8 == some e.linkedCode.value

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
  (rs.find? fun r => r.caller == c.caller && r.ordinal == c.ordinal).any
    fun r => r.slots == c.slots

def Column.check (g : Graph) (rs : List Read) (obj linked : File) (c : Column) : Bool :=
  c.reads rs &&
  ((g.lookup c.caller).bind fun r => r.sites[c.ordinal]?).any
      (ReadOnly.matchesSite c.implementations) &&
    !c.entries.isEmpty && c.entries.all (Entry.check obj linked)

def Column.Bound (g : Graph) (rs : List Read) (obj linked : File) (c : Column) : Prop :=
  (∃ r ∈ rs, r.caller = c.caller ∧ r.ordinal = c.ordinal ∧ r.slots = c.slots) ∧
  (∃ row site, g.lookup c.caller = some row ∧ row.sites[c.ordinal]? = some site ∧
    ReadOnly.matchesSite c.implementations site = true) ∧
  ∀ (i : Nat) (e : Entry), c.entries[i]? = some e →
    e.relocates obj = true ∧ e.unique obj = true ∧ e.placed linked = true ∧
    linked.field e.fileOffset 8 = some e.linkedCode.value ∧
    c.implementations[i]? = some e.implementation

theorem Column.bound {g : Graph} {rs : List Read} {obj linked : File} {c : Column}
    (ok : c.check g rs obj linked = true) : c.Bound g rs obj linked := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨read, site⟩, _⟩, all⟩ := ok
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
    exact ⟨one.1.1.1, one.1.1.2, one.1.2, one.2, by simp [implementations, List.getElem?_map, hit]⟩

end Solver.CallGraph.Relocation
