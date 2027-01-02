import Solver.Binary.Control

/-! Random access during kernel reduction. The file is a tree of little-endian
natural literals. Rewrite reads before reducing the shared loader so that
Array.ofFn never has to materialize an entire file in the kernel. -/
namespace Solver.Binary.Artifact
open Solver.Core Solver.Machine.Image

inductive Tree where
  | leaf (bits : Nat)
  | node (leftSize : Nat) (left right : Tree)

def Tree.read : Tree → Nat → UInt8
  | .leaf bits, i => UInt8.ofNat ((bits >>> (8*i)) % 256)
  | .node n l r, i => if i < n then l.read i else r.read (i-n)

structure File where
  size : Nat
  data : Tree

def File.bytes (f : File) : ByteArray :=
  ⟨Array.ofFn (n := f.size) fun i => f.data.read i.val⟩

theorem File.length (f : File) : f.bytes.size = f.size := by
  simp [bytes, ByteArray.size]

theorem File.byte (f : File) (i : Nat) (h : i < f.bytes.size) :
    f.bytes[i] = f.data.read i := by
  rw [ByteArray.getElem_eq_getElem_data]
  simp [bytes]

def File.field (f : File) (off len : Nat) : Option Nat :=
  le ⟨Array.ofFn (n := min len (f.size - off)) fun i => f.data.read (off + i.val)⟩ 0 len

private theorem le_congr {x y : ByteArray} {i j n : Nat}
    (eq : ∀ k < n, x[i+k]? = y[j+k]?) : le x i n = le y j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [le, le, show x[i]? = y[j]? by simpa using eq 0 (Nat.zero_lt_succ _)]
    rw [ih (i := i+1) (j := j+1) (by
      intro k hk
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 k]
      exact eq (k+1) (by omega))]

theorem File.le_eq (f : File) (off n : Nat) : le f.bytes off n = f.field off n := by
  apply le_congr
  intro k hk
  by_cases h : off + k < f.bytes.size
  · rw [getElem?_pos f.bytes (off+k) h, File.byte, getElem?_pos]
    · rw [ByteArray.getElem_eq_getElem_data]
      simp
    · rw [File.length] at h
      simp [ByteArray.size]; omega
  · rw [getElem?_neg f.bytes (off+k) h, getElem?_neg]
    rw [File.length] at h
    simp [ByteArray.size]; omega

/-- A segment argument is a file slice, with the permissions and extent of
the corresponding loadable program header. -/
def File.segment (f : File) (off len base size : Nat) (write exec : Bool) : Segment :=
  ⟨base, f.bytes.extract off (off + len), size, write, exec⟩

theorem File.segment_size (f : File) (off len base size : Nat) (w x : Bool) :
    (f.segment off len base size w x).data.size = min (off + len) f.size - off := by
  simp only [segment, ByteArray.size_extract, length]

theorem File.segment_byte (f : File) (off len base size : Nat) (w x : Bool)
    {a : Nat} (bound : off + len ≤ f.size) (lo : base ≤ a) (hi : a < base + len) :
    (f.segment off len base size w x).byte a = f.data.read (off + (a-base)) := by
  have h : a-base < (f.segment off len base size w x).data.size := by
    rw [segment_size]; omega
  simp only [Segment.byte, segment] at h ⊢
  rw [getElem?_pos (f.bytes.extract off (off + len)) (a-base) h, Option.getD_some]
  simp only [ByteArray.getElem_extract, File.byte]

/-- File-backed data or code. Function proofs require executable mappings. -/
structure Mapping where
  off : Nat
  len : Nat
  base : Nat
  size : Nat
  write : Bool

def Mapping.segment (r : Mapping) (f : File) (exec : Bool := true) :=
  f.segment r.off r.len r.base r.size r.write exec

def Mapping.ok (r : Mapping) (f : File) :=
  r.off + r.len ≤ f.size ∧ r.len ≤ r.size

instance (r : Mapping) (f : File) : Decidable (r.ok f) := by unfold Mapping.ok; infer_instance

def File.slice (f : File) (i : Nat) : Nat → List UInt8
  | 0 => []
  | n+1 => f.data.read i :: f.slice (i+1) n

theorem fetch_slice {r : Mapping} {f : File} {img : Image} {m : PhysicalMemory}
    {exec : Bool} (valid : r.ok f) (mem : r.segment f exec ∈ img.segments) (loaded : Loaded img m)
    {a n : Nat} (lo : r.base ≤ a) (hi : a+n ≤ r.base+r.len) :
    fetch m a n = f.slice (r.off + (a-r.base)) n := by
  obtain ⟨file, size⟩ := valid
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have cov : (r.segment f exec).covers a = true := by
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo, decide_eq_true (show a < r.base + r.size by omega)⟩
    rw [fetch, loaded _ mem _ cov, Mapping.segment, File.segment_byte _ _ _ _ _ _ _ file lo
      (by omega), File.slice, ih (a := a+1) (by omega) (by omega)]
    rw [show r.off + (a+1-r.base) = r.off + (a-r.base) + 1 by omega]

def Installed (f : File) (pc : Nat) (xs : Control.Body) : Prop :=
  ∃ img, parse f.bytes false = some img ∧ ∀ before, Bound (layout pc xs) (load img before)

theorem installed {f : File} {img : Image} {r : Mapping} {pc size : Nat} {xs : Control.Body}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + size ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) size = xs.flatten)
    (len : xs.flatten.length = size) : Installed f pc xs := by
  refine ⟨img, parsed, fun before => Control.bound_chunks ?_⟩
  rw [len, fetch_slice valid mem (load_loaded (parse_check parsed) before)
    extent.1 extent.2, raw]

def Linked (f : File) (pc size : Nat) (xs : Control.Body) : Prop :=
  Control.Closed pc size xs ∧ Installed f pc xs

theorem linked {f : File} {img : Image} {r : Mapping} {pc size : Nat} {xs : Control.Body}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + size ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) size = xs.flatten)
    (closed : Control.Closed pc size xs) : Linked f pc size xs :=
  ⟨closed, installed parsed valid mem extent raw closed.2.1⟩

def LinkedDirection (f : File) (pc size : Nat) (xs : Control.Body) : Prop :=
  Direction.Closed pc size xs ∧ Installed f pc xs

theorem linkedDirection {f : File} {img : Image} {r : Mapping} {pc size : Nat} {xs : Control.Body}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + size ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) size = xs.flatten)
    (closed : Direction.Closed pc size xs) : LinkedDirection f pc size xs :=
  ⟨closed, installed parsed valid mem extent raw closed.2.1⟩

/-- Reduce the fixed-width fields separately from the shared program-header
reader. The bytes at offsets 16 and 18 distinguish linked x86-64 images. -/
def File.ident (f : File) (entry off stride count : Nat) : Bool :=
  f.field 0 4 == some 0x464c457f && f.field 4 1 == some 2 && f.field 5 1 == some 1 &&
  (f.field 16 2 == some 2 || f.field 16 2 == some 3) && f.field 18 2 == some 62 &&
  f.field 24 8 == some entry && f.field 32 8 == some off &&
  f.field 54 2 == some stride && f.field 56 2 == some count && decide (56 ≤ stride)

theorem File.parsed {physical : Bool} {f : File} {entry off stride count : Nat} {segs : List Segment}
    (ok : f.ident entry off stride count = true)
    (hdr : headers f.bytes physical off stride count = some segs)
    (valid : check ⟨entry, segs⟩ = true) :
    parse f.bytes physical = some ⟨entry, segs⟩ := by
  simp only [ident, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨magic, cls⟩, order⟩, _⟩, _⟩, e⟩, o⟩, s⟩, n⟩, strideOk⟩ := ok
  simp [parse, File.le_eq, magic, cls, order, e, o, s, n, Nat.not_lt.mpr strideOk, hdr, valid]

/-- A little-endian ELF64 x86-64 executable or shared object. -/
def File.x86_64 (f : File) : Bool :=
  f.field 0 4 == some 0x464c457f && f.field 4 1 == some 2 && f.field 5 1 == some 1 &&
  (f.field 16 2 == some 2 || f.field 16 2 == some 3) && f.field 18 2 == some 62

/-- `bs` are file bytes of an executable load segment, installed at the
link-time address `pc`. -/
def File.Executable (f : File) (img : Image) (pc : Nat) (bs : List UInt8) : Prop :=
  ∃ text : Mapping, text.ok f ∧ text.segment f ∈ img.segments ∧
    text.base ≤ pc ∧ pc + bs.length ≤ text.base + text.len ∧
    f.slice (text.off + (pc - text.base)) bs.length = bs

/-- Check an allocated ELF64 object or function. When a name is supplied,
read it from the string table referenced by this specific symbol table. -/
def File.symbol (f : File) (table slot pc size : Nat) (code : Bool)
    (name : Option (List UInt8)) : Bool := Option.isSome do
  let sh ← f.field 40 8
  let stride ← f.field 58 2
  let count ← f.field 60 2
  guard (64 ≤ stride && sh + count * stride ≤ f.size && 0 < table && table < count)
  let tab := sh + table * stride
  let kind ← f.field (tab + 4) 4
  guard (kind == 2 || kind == 11)
  let start ← f.field (tab + 24) 8
  let len ← f.field (tab + 32) 8
  guard (f.field (tab + 56) 8 == some 24 && start + len ≤ f.size && (slot+1)*24 ≤ len)
  let sym := start + slot * 24
  let info ← f.field (sym + 4) 1
  let idx ← f.field (sym + 6) 2
  guard (info % 16 == (if code then 2 else 1) && 0 < idx && idx < count && idx < 0xff00)
  guard (f.field (sym + 8) 8 == some pc && f.field (sym + 16) 8 == some size)
  let sec := sh + idx * stride
  let flags ← f.field (sec + 8) 8
  let base ← f.field (sec + 16) 8
  let span ← f.field (sec + 32) 8
  guard (flags.testBit 1 && (!code || flags.testBit 2) && base ≤ pc && 0 < size && pc+size ≤ base+span)
  if let some bytes := name then
    let link ← f.field (tab + 40) 4
    guard (0 < link && link < count && !bytes.isEmpty && !bytes.contains 0)
    let strings := sh + link * stride
    guard (f.field (strings + 4) 4 == some 3)
    let off ← f.field (strings + 24) 8
    let n ← f.field (strings + 32) 8
    let pos ← f.field sym 4
    guard (0 < pos && pos + bytes.length < n && off + n ≤ f.size)
    guard (f.slice (off + pos) (bytes.length + 1) == bytes ++ [0])
  return ()

/-- Aliases of a sized executable range need no name lookup. -/
def File.function (f : File) (table slot pc size : Nat) : Bool :=
  f.symbol table slot pc size true none

end Solver.Binary.Artifact
