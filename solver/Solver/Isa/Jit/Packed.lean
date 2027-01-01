import Solver.Isa.Jit.Elf
import Solver.ThirdParty.EDSL.ELF.Format

/-! Random access for kernel replay of large executables. A file denotes
one concrete ByteArray. Reduce only the header and the instruction windows
used by a proof, without normalizing the array of the whole image. -/
namespace Solver.Isa.Jit.Elf
open Solver.Core Solver.Machine.Image

structure File where
  size : Nat
  read : Nat → UInt8

namespace File
variable (f : File)

def bytes : ByteArray := ⟨Array.ofFn (n := f.size) fun i => f.read i.val⟩

theorem size_bytes : f.bytes.size = f.size := by simp [bytes, ByteArray.size]

theorem read_bytes {i : Nat} (h : i < f.bytes.size) : f.bytes[i] = f.read i := by
  rw [ByteArray.getElem_eq_getElem_data]
  simp [bytes]

def field (i : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => if i < f.size then
      (field (i+1) n).map fun v => (f.read i).toNat + 256 * v
    else none

theorem field_eq (i n : Nat) : le f.bytes i n = f.field i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    by_cases h : i < f.bytes.size
    · simp [le, field, h, ← size_bytes, read_bytes, ih, Option.map_eq_bind, Function.comp_def]
    · simp [le, field, h, ← size_bytes]

/-- File-backed portion and in-memory extent of a PT_LOAD. -/
abbrev Region := EDSL.ELF.Segment

def segment (r : Region) : Segment :=
  ⟨r.virtualAddress, f.bytes.extract r.offset (r.offset + r.fileSize), r.memorySize,
    r.flags.testBit 1, r.flags.testBit 0⟩

def region (i : Nat) : Option (Option Region) := do
  let kind ← f.field i 4
  if kind != 1 then return none
  let flags ← f.field (i+4) 4
  let start ← f.field (i+8) 8
  let base ← f.field (i+16) 8
  let len ← f.field (i+32) 8
  let size ← f.field (i+40) 8
  if f.size < start + len then none
  else return some ⟨start, base, len, size, flags, (f.field (i+48) 8).getD 0⟩

theorem region_eq (i : Nat) :
    header f.bytes false i = (f.region i).map (Option.map f.segment) := by
  simp [header, region, field_eq, size_bytes, Option.map_bind, Function.comp_def, segment,
    apply_ite (Option.map _)]

def regions (i stride : Nat) : Nat → Option (List Region)
  | 0 => some []
  | n+1 => do
    let r ← f.region i
    let rs ← regions (i+stride) stride n
    return r.toList ++ rs

theorem regions_eq (i stride n : Nat) :
    headers f.bytes false i stride n = (f.regions i stride n).map (List.map f.segment) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [headers, regions, region_eq, ih]
    cases f.region i with
    | none => rfl
    | some r =>
      cases f.regions (i+stride) stride n <;> cases r <;> rfl

structure Layout where
  entry : Nat
  loads : List Region
  deriving DecidableEq

def image (l : Layout) : Image := ⟨l.entry, l.loads.map f.segment⟩

private def extent (r : Region) : Segment :=
  ⟨r.virtualAddress, .empty, r.memorySize, r.writable, r.executable⟩

private theorem separation (rs : List Region) :
    separated (rs.map f.segment) = separated (rs.map extent) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, separated, ih, List.all_map]
    rfl

def layout : Option Layout := do
  guard (f.field 0 4 == some 0x464c457f && f.field 4 1 == some 2 &&
    f.field 5 1 == some 1 && f.field 16 2 == some 2 && f.field 18 2 == some 62)
  let entry ← f.field 24 8
  let i ← f.field 32 8
  let stride ← f.field 54 2
  let n ← f.field 56 2
  guard (56 ≤ stride ∧ i + n * stride ≤ f.size)
  let rs ← f.regions i stride n
  guard (rs.all fun r => decide (r.offset + r.fileSize ≤ f.size) &&
    decide (r.fileSize ≤ r.memorySize) && decide (r.virtualAddress + r.memorySize ≤ 2^64))
  guard (separated (rs.map extent))
  return ⟨entry, rs⟩

variable {f} {l : Layout}

theorem parsed (h : f.layout = some l) :
    le f.bytes 16 2 = some 2 ∧ le f.bytes 18 2 = some 62 ∧
    parse f.bytes false = some (f.image l) ∧
    ∀ r ∈ l.loads, r.offset + r.fileSize ≤ f.size ∧ r.fileSize ≤ r.memorySize := by
  simp only [layout, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure,
    Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, a, entry, he, i, hi, stride, hs, n, hn, _, b, rs, hr, _, c, _, d, eq⟩ := h
  cases eq
  split at a <;> try contradiction
  split at b <;> try contradiction
  split at c <;> try contradiction
  split at d <;> try contradiction
  rename_i hdr strideOk bounds sep
  obtain ⟨⟨⟨⟨magic, cls⟩, order⟩, typ⟩, arch⟩ := hdr
  have valid := List.all_eq_true.mp bounds
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  have ok : check (f.image ⟨entry, rs⟩) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, (separation f rs).trans sep⟩
    intro g hg
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hg
    obtain ⟨⟨hf, hl⟩, ha⟩ := valid r mem
    simp [segment, ByteArray.size_extract, size_bytes, Nat.min_eq_left hf, hl, ha]
  refine ⟨by rwa [field_eq], by rwa [field_eq], ?_, fun r mem => (valid r mem).1⟩
  simp [parse, field_eq, magic, cls, order, he, hi, hs, hn, Nat.not_lt.mpr strideOk.1,
    regions_eq, hr, image] at ok ⊢
  exact ok

def block (f : File) (r : Region) (pc n : Nat) : Bytes :=
  (List.range n).map fun j => (f.read (r.offset + (pc+j-r.virtualAddress))).toBitVec

theorem fetched (h : f.layout = some l) {r : Region} (mem : r ∈ l.loads)
    {pc n : Nat} (lo : r.virtualAddress ≤ pc) (hi : pc+n ≤ r.virtualAddress+r.fileSize)
    {keep : Nat → Bool} {m : PhysicalMemory} (sealed : Sealed (f.image l) keep m)
    (kept : ∀ i, pc ≤ i → i < pc+n → keep i = true) :
    (fetch m pc n).map UInt8.toBitVec = f.block r pc n := by
  obtain ⟨_, _, good, bounds⟩ := parsed h
  obtain ⟨hf, hl⟩ := bounds r mem
  induction n generalizing pc with
  | zero => rfl
  | succ n ih =>
    have cov : (f.segment r).covers pc = true := by
      simp [Segment.covers, segment, lo]; omega
    have off : pc-r.virtualAddress < (f.segment r).data.size := by
      simp [segment, ByteArray.size_extract, size_bytes, Nat.min_eq_left hf]; omega
    have eq : (f.segment r).byte pc = f.read (r.offset + (pc-r.virtualAddress)) := by
      unfold Segment.byte
      change (f.segment r).data[pc-r.virtualAddress]?.getD 0 = _
      simp only [off, getElem?_pos, Option.getD_some]
      simp only [segment, ByteArray.getElem_extract, read_bytes]
    have found : find (f.image l) pc = some (f.segment r) :=
      find_separated (Bool.and_eq_true_iff.mp (parse_check good)).2 (List.mem_map_of_mem mem) cov
    have loaded := sealed pc ((f.segment r).byte pc)
      (by simp [sealedByte, kept pc (by omega) (by omega), found])
    rw [fetch, loaded, eq, List.map_cons, ih (by omega) (by omega)
      (fun i _ _ => kept i (by omega) (by omega))]
    simp [block, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

end File
end Solver.Isa.Jit.Elf
