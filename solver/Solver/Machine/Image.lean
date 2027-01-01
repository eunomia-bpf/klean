/-
  Solver.Machine.Image — Linked-image layout: loadable segments, a total ELF64
  little-endian program-header reader, and preservation of selected bytes of a
  loaded image along `Solver.Core` executions.

  Nothing here depends on a particular program, symbol table or operating system.
  The caller chooses which locations must stay unchanged, so locations rewritten
  at run time are simply not selected.
-/
import Solver.Core

namespace Solver.Machine.Image
open Solver.Core

/-- One loadable segment. Bytes past `data` and below `size` are zero. -/
structure Segment where
  base : Nat
  data : ByteArray
  size : Nat
  write : Bool
  exec : Bool

structure Image where
  entry : Nat
  segments : List Segment

def Segment.covers (g : Segment) (a : Nat) : Bool :=
  decide (g.base ≤ a) && decide (a < g.base + g.size)

def Segment.byte (g : Segment) (a : Nat) : UInt8 :=
  g.data[a - g.base]?.getD 0

def disjoint (g h : Segment) : Bool :=
  decide (g.base + g.size ≤ h.base) || decide (h.base + h.size ≤ g.base)

def separated : List Segment → Bool
  | [] => true
  | g :: rest => rest.all (disjoint g) && separated rest

/-- File bytes fit the memory size, addresses do not wrap, segments do not overlap. -/
def check (img : Image) : Bool :=
  (img.segments.all fun g =>
    decide (g.data.size ≤ g.size) && decide (g.base + g.size ≤ 2 ^ 64)) &&
    separated img.segments

def find (img : Image) (a : Nat) : Option Segment :=
  img.segments.find? (·.covers a)

def Loaded (img : Image) (m : PhysicalMemory) : Prop :=
  ∀ g ∈ img.segments, ∀ a, g.covers a = true → m (UInt64.ofNat a) = g.byte a

/-- Memory after an ideal loader has copied the image over `before`. -/
def load (img : Image) (before : PhysicalMemory) : PhysicalMemory := fun p =>
  match find img p.toNat with
  | some g => g.byte p.toNat
  | none => before p

private theorem find_separated {segs : List Segment} (ok : separated segs = true)
    {g : Segment} (mem : g ∈ segs) {a : Nat} (cov : g.covers a = true) :
    segs.find? (·.covers a) = some g := by
  induction segs with
  | nil => contradiction
  | cons h rest ih =>
    obtain ⟨apart, tail⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp mem with rfl | later
    · simp [cov]
    have other : h.covers a = false := by
      have d := List.all_eq_true.mp apart g later
      simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov
      simp only [disjoint, Bool.or_eq_true, decide_eq_true_eq] at d
      simp only [Segment.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simpa [other] using ih tail later

theorem load_loaded {img : Image} (ok : check img = true) (before : PhysicalMemory) :
    Loaded img (load img before) := by
  intro g mem a cov
  obtain ⟨bounds, apart⟩ := Bool.and_eq_true_iff.mp ok
  have bound := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds g mem)).2
  have small : a < 2 ^ 64 := by
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov bound
    omega
  have back : (UInt64.ofNat a).toNat = a := by
    simp [Nat.mod_eq_of_lt small]
  simp only [load, find, back, find_separated apart mem cov]

/-- The byte fixed at `a`: it belongs to the image and to the set `keep` of
    locations required to stay unchanged. Segment permissions do not decide this:
    linked entry code may sit in a writable segment. -/
def sealedByte (img : Image) (keep : Nat → Bool) (a : Nat) : Option UInt8 :=
  if keep a then (find img a).map (·.byte a) else none

def Sealed (img : Image) (keep : Nat → Bool) (m : PhysicalMemory) : Prop :=
  ∀ a b, sealedByte img keep a = some b → m (UInt64.ofNat a) = b

theorem Loaded.sealed {img : Image} {m : PhysicalMemory} (h : Loaded img m)
    (keep : Nat → Bool) : Sealed img keep m := by
  intro a b eq
  unfold sealedByte at eq
  split at eq
  · obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp eq
    unfold find at found
    have cov := List.find?_some found
    exact h g (List.mem_of_find?_eq_some found) a cov
  · contradiction

/-- `n` consecutive sealed bytes, or `none` if any of them is not fixed by the image. -/
def window (img : Image) (keep : Nat → Bool) : Nat → Nat → Option (List UInt8)
  | _, 0 => some []
  | a, n + 1 => do
    let b ← sealedByte img keep a
    let rest ← window img keep (a + 1) n
    return b :: rest

def fetch (m : PhysicalMemory) : Nat → Nat → List UInt8
  | _, 0 => []
  | a, n + 1 => m (UInt64.ofNat a) :: fetch m (a + 1) n

/-- A fetch enumerates consecutive natural addresses and converts each
address separately, including for a window that crosses the word boundary. -/
theorem fetch_range (m : PhysicalMemory) (a n : Nat) :
    fetch m a n = (List.range' a n).map (fun x => m (UInt64.ofNat x)) := by
  induction n generalizing a <;> simp [fetch, List.range', *]

theorem fetch_length (m : PhysicalMemory) (a n : Nat) : (fetch m a n).length = n := by
  simp [fetch_range]

theorem fetch_take (m : PhysicalMemory) (a k n : Nat) (h : k ≤ n) :
    (fetch m a n).take k = fetch m a k := by
  rw [fetch_range, ← List.map_take, List.take_range'_of_length_ge h, fetch_range]

theorem fetch_drop (m : PhysicalMemory) (a n k : Nat) :
    (fetch m a n).drop k = fetch m (a + k) (n - k) := by
  rw [fetch_range, ← List.map_drop, List.drop_range', Nat.mul_one, fetch_range]

theorem fetch_congr {m m' : PhysicalMemory} {a n : Nat}
    (h : ∀ i < n, m' (UInt64.ofNat (a + i)) = m (UInt64.ofNat (a + i))) :
    fetch m' a n = fetch m a n := by
  simp only [fetch_range, List.range'_eq_map_range, List.map_map]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem fetch_of_bytes {m : PhysicalMemory} {a : Nat} {bytes : List UInt8}
    (h : ∀ i (lt : i < bytes.length), m (UInt64.ofNat (a + i)) = bytes[i]) :
    fetch m a bytes.length = bytes := by
  apply List.ext_getElem (fetch_length ..)
  intro i _ hi
  simpa [fetch_range] using h i hi

theorem Sealed.fetch_eq {img : Image} {keep : Nat → Bool} {m : PhysicalMemory}
    (h : Sealed img keep m) {a n : Nat} {bytes : List UInt8}
    (w : window img keep a n = some bytes) : fetch m a n = bytes := by
  induction n generalizing a bytes with
  | zero => cases w; rfl
  | succ n ih =>
    simp only [window, Option.bind_eq_bind, Option.bind_eq_some_iff] at w
    obtain ⟨b, hb, rest, hr, eq⟩ := w
    cases eq
    simp only [fetch, h a b hb, ih hr]

/-- The write-protection premise: no step changes a sealed byte. It must be
    justified by the page permissions, DMA rights and code of the machine. -/
def Protects {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (img : Image) (keep : Nat → Bool) : Prop :=
  ∀ s l t, Reachable M init s → M.step s l t → ∀ a b,
    sealedByte img keep a = some b → t.memory (UInt64.ofNat a) = s.memory (UInt64.ofNat a)

theorem Protects.reachable {P : Platform} {M : MachineSemantics P} {init : MachineState P}
    {img : Image} {keep : Nat → Bool} (h : Protects M init img keep)
    (loaded : Sealed img keep init.memory) :
    ∀ s, Reachable M init s → Sealed img keep s.memory := by
  have both : ∀ s, Reachable M init s → Reachable M init s ∧ Sealed img keep s.memory := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, loaded⟩
    · rintro s l t ⟨hr, inv⟩ step
      refine ⟨hr.step step, fun a b eq => ?_⟩
      rw [h s l t hr step a b eq]
      exact inv a b eq
  exact fun s hr => (both s hr).2

/-! ### ELF64 little-endian program headers -/

/-- Unsigned little-endian field; `none` when it runs past the file. -/
def le (f : ByteArray) (off : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let b ← f[off]?
    let rest ← le f (off + 1) n
    return b.toNat + 256 * rest

/-- One program header. Non-loadable entries yield `some none`.
    `physical` selects the load address used before translation is enabled. -/
def header (f : ByteArray) (physical : Bool) (off : Nat) : Option (Option Segment) := do
  let kind ← le f off 4
  if kind != 1 then return none
  let flags ← le f (off + 4) 4
  let start ← le f (off + 8) 8
  let base ← le f (off + (if physical then 24 else 16)) 8
  let filesz ← le f (off + 32) 8
  let memsz ← le f (off + 40) 8
  if f.size < start + filesz then none
  else return some ⟨base, f.extract start (start + filesz), memsz,
    flags.testBit 1, flags.testBit 0⟩

def headers (f : ByteArray) (physical : Bool) (off stride : Nat) : Nat → Option (List Segment)
  | 0 => some []
  | n + 1 => do
    let g ← header f physical off
    let rest ← headers f physical (off + stride) stride n
    return g.toList ++ rest

/-- Read the loadable image of an ELF64 little-endian file. Malformed, truncated
    or overlapping inputs are rejected. -/
def parse (f : ByteArray) (physical : Bool) : Option Image := do
  let magic ← le f 0 4
  let cls ← le f 4 1
  let order ← le f 5 1
  if magic != 0x464c457f || cls != 2 || order != 1 then none
  let entry ← le f 24 8
  let off ← le f 32 8
  let stride ← le f 54 2
  let count ← le f 56 2
  if stride < 56 then none
  let segments ← headers f physical off stride count
  let img : Image := ⟨entry, segments⟩
  if check img then return img else none

theorem parse_check {f : ByteArray} {physical : Bool} {img : Image}
    (h : parse f physical = some img) : check img = true := by
  simp only [parse, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  split at h
  · simp at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  split at h
  · simp at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · rename_i ok
    cases h
    exact ok
  · contradiction

end Solver.Machine.Image
