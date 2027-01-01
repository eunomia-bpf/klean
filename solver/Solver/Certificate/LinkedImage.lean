import Solver.Certificate.LinkedLeaf

/-! ELF64 projection for a sequential x86-64 invocation. Relocation values
are immaterial to this property. Check the full write footprint, including
PLT slots, and quantify over the eight bytes written to each slot. -/
namespace Solver.Certificate.LinkedImage
open Solver.Machine.Image Solver.Machine.Relocation
open Solver.Certificate.LinkedLeaf

structure Slot where
  site : Nat
  kind : Nat

structure Layout where
  img : Image
  slots : List Slot

def Layout.fixes (l : Layout) (values : Nat → BitVec 64) : List Fix :=
  l.slots.map fun r => ⟨r.site, (Klean.Isa.bytesOf (values r.site)).map (fun b => UInt8.ofNat b.toNat)⟩

private def field (img : Image) (addr n : Nat) : Option Nat := do
  let g ← find img addr
  guard (addr + n ≤ g.base + g.data.size)
  le g.data (addr - g.base) n

private def records (img : Image) (bias table size : Nat) : Option (List Slot) := do
  guard (size % 24 == 0)
  if size == 0 then return []
  let g ← find img (bias + table)
  guard (bias + table + size ≤ g.base + g.data.size)
  (List.range (size / 24)).mapM fun i => do
    let a := bias + table + i * 24
    let dst ← field img a 8
    let info ← field img (a+8) 8
    let kind := info % 2^32
    guard (kind == 6 || kind == 7 || kind == 8)
    return ⟨bias + dst, kind⟩

private def dynamic (img : Image) (bias start size : Nat) : Option (List Slot) := do
  guard (size % 16 == 0)
  let mut tags : List (Nat × Nat) := []
  let mut terminated := false
  for i in [:size / 16] do
    let tag ← field img (start + 16*i) 8
    if tag == 0 then
      terminated := true
      break
    -- Reject REL, RELR, packed relocations and text relocations.
    guard (![17,18,19,22,35,36,37,0x6000000f,0x60000010,0x60000011,0x60000012,
      0x6fffe000,0x6fffe001,0x6fffe003].contains tag)
    let val ← field img (start + 16*i + 8) 8
    guard (tag != 30 || !val.testBit 2)
    if [7,8,9,2,20,23].contains tag then
      guard ((tags.lookup tag).isNone)
      tags := (tag, val) :: tags
  guard terminated
  let mut slots := []
  if (tags.lookup 7).isSome || (tags.lookup 8).isSome then
    guard (tags.lookup 9 == some 24)
    slots ← records img bias (← tags.lookup 7) (← tags.lookup 8)
  if (tags.lookup 23).isSome || (tags.lookup 2).isSome then
    guard (tags.lookup 20 == some 7)
    slots := slots ++ (← records img bias (← tags.lookup 23) (← tags.lookup 2))
  return slots

/-- Rebase PT_LOAD before reading virtual pointers from PT_DYNAMIC.
Section headers and proposed symbol sizes play no role in loading. -/
def layout (file : ByteArray) (bias : Nat) : Option Layout := do
  let raw ← parse file false
  guard (le file 18 2 == some 62 && le file 20 4 == some 1 && le file 6 1 == some 1)
  let kind ← le file 16 2
  guard ((kind == 2 && bias == 0) || kind == 3)
  guard (bias % EDSL.ELF.pageSize == 0)
  let img : Image := ⟨raw.entry + bias, raw.segments.map fun s => { s with base := s.base + bias }⟩
  guard (Solver.Machine.Image.check img)
  let off ← le file 32 8
  let stride ← le file 54 2
  let count ← le file 56 2
  let mut table := none
  for i in [:count] do
    let p := off + stride * i
    let tag ← le file p 4
    if tag == 1 then
      let align ← le file (p+48) 8
      let addr ← le file (p+16) 8
      let pos ← le file (p+8) 8
      guard (align ≤ 1 || (EDSL.ELF.powerOfTwo align && bias % align == 0 &&
        addr % align == pos % align))
    if tag == 2 then
      guard table.isNone
      table := some (bias + (← le file (p+16) 8), ← le file (p+32) 8)
  let slots ← match table with
    | none => some []
    | some (a, n) => dynamic img bias a n
  return ⟨img, slots⟩

def valid (l : Layout) (values : Nat → BitVec 64) : Bool :=
  admissible l.img (l.fixes values) && avoids (text l.img) (l.fixes values)

/-- Placement depends on relocation widths, never on the result of
symbol lookup. A zero-filled probe covers every possible resolution. -/
theorem valid_values (l : Layout) (x y : Nat → BitVec 64) : valid l x = valid l y := by
  have sep : apart (l.fixes x) = apart (l.fixes y) := by
    unfold Layout.fixes
    induction l.slots with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, apart, ih, List.all_map, Function.comp_def, Fix.disjoint,
        List.length_map, Klean.Isa.bytesOf_length]
  unfold valid admissible
  rw [sep]
  simp only [Layout.fixes, avoids, List.all_map, Function.comp_def, within, List.length_map,
    Klean.Isa.bytesOf_length]

def project (l : Layout) (pc n : Nat) : Option (List UInt8) :=
  window l.img (text l.img) pc n

theorem loaded {l : Layout} {pc rank : Nat} {bs : List UInt8}
    (values : Nat → BitVec 64) (ok : valid l (fun _ => 0) = true)
    (span : project l pc bs.length = some bs) (proof : Closed pc bs rank)
    (s : State) (start : done s = false) (live : (cpu s).stopped = false)
    (rip : (cpu s).rip.toNat = pc) :
    let t := { s with memory := load (patch l.img (l.fixes values)) s.memory }
    Solver.Core.ContractSatisfied machine t (contract t rank) := by
  rw [valid_values l _ values] at ok
  obtain ⟨layout, clear⟩ := Bool.and_eq_true_iff.mp ok
  exact proof.1.loaded layout clear span s start live rip

/-- Certificate for the exact executable window and its embedding in any
accepted ELF file with that projection, at the declared load bias. -/
def Verified (addr bias : Nat) (bs : List UInt8) (rank : Nat) : Prop :=
  Closed (addr + bias) bs rank ∧
  ∀ file l, layout file bias = some l → valid l (fun _ => 0) = true →
    project l (addr + bias) bs.length = some bs →
    ∀ (values : Nat → BitVec 64) (s : State), done s = false → (cpu s).stopped = false →
    (cpu s).rip.toNat = addr + bias →
    let t := { s with memory := load (patch l.img (l.fixes values)) s.memory }
    Solver.Core.ContractSatisfied machine t (contract t rank)

theorem verified {addr bias rank : Nat} {bs : List UInt8}
    (ok : replay (addr + bias) bs rank = true) : Verified addr bias bs rank :=
  ⟨closed ok, fun _ _ _ valid span values => loaded values valid span (closed ok)⟩

/-- Search is outside the proof. Scan to a RET beyond all forward
targets. The checked plan validates the boundaries again from the bytes. -/
def discover (l : Layout) (pc extent : Nat) : Option (Nat × List UInt8) := do
  let mut pos := pc
  let mut furthest := pc
  for i in [:extent] do
    let (op, n) ← instruction (← project l pos 15)
    pos := pos + n
    guard (pos ≤ pc + extent)
    if let some dst := op.bind (Action.target (BitVec.ofNat 64 pos)) then
      guard (pos ≤ dst.toNat && dst.toNat < pc + extent)
      furthest := max furthest dst.toNat
    if op.isNone && furthest < pos then
      let bytes ← project l pc (pos - pc + 14)
      guard (Solver.Certificate.LinkedLeaf.check pc bytes (i+1))
      return (i+1, bytes)
  none

end Solver.Certificate.LinkedImage
