import Solver.EndToEnd.BootRelocation

/-! Relocation tables for two instruction sets applied to a real ELF64 byte
string. Expected encodings are those `ld.lld --no-relax` produces for the same
inputs. A certificate over bytes outside every field is shown to keep its verdict
for every symbol value. -/
namespace RelocationCheck
open Solver.Core Solver.Machine.Image Solver.Machine.Relocation Solver.EndToEnd.Boot

def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

def elf (text : List UInt8) : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 0 ++ word 4 1 ++ word 8 0x210000 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 5 ++ word 8 120 ++ word 8 0x210000 ++ word 8 0x210000 ++
    word 8 text.length ++ word 8 text.length ++ word 8 1 ++ text).toArray⟩

def whole (len : Nat) : Slice := ⟨0, 0, len⟩

def abs64 : Kind := { width := 8, bits := 64, range := .truncate, slices := [whole 64] }
def abs32S : Kind := { width := 4, bits := 32, range := .signed, slices := [whole 32] }
def pc32 : Kind :=
  { width := 4, relative := true, bits := 32, range := .signed, slices := [whole 32] }
/-- A 32-bit load-time slide added to the linked field. -/
def slide32 : Kind :=
  { width := 4, inplace := true, bits := 32, range := .truncate, slices := [whole 32] }
def call26 : Kind :=
  { width := 4, shift := 2, relative := true, aligned := true, bits := 26,
    range := .signed, slices := [whole 26] }
def adrPage : Kind :=
  { width := 4, shift := 12, page := 4096, relative := true, bits := 21,
    range := .signed, slices := [⟨0, 29, 2⟩, ⟨2, 5, 19⟩] }
def addLow12 : Kind := { width := 4, bits := 12, range := .truncate, slices := [⟨0, 10, 12⟩] }

def aarch64 : List UInt8 :=
  word 4 0x94000000 ++ word 4 0x90000000 ++ word 4 0x91000000 ++ word 4 0x14000000

def x86 : List UInt8 :=
  [0xe8, 0, 0, 0, 0, 0x48, 0xc7, 0xc0, 0, 0, 0, 0] ++ word 8 0

def armTable (far : Int) : List Record :=
  [⟨0x210000, call26, far, 0⟩, ⟨0x210004, adrPage, far, 0⟩,
    ⟨0x210008, addLow12, far, 0⟩, ⟨0x21000c, call26, 0x210000, 0⟩]

def x86Table : List Record :=
  [⟨0x210001, pc32, 0x21000c, -4⟩, ⟨0x210008, abs32S, 0x21000c, 0⟩,
    ⟨0x21000c, abs64, 0x21000c, 0⟩]

def applied (text : List UInt8) (rs : List Record) (len : Nat) : Option (List UInt8) :=
  (parse (elf text) false).bind fun img =>
    (relocate img rs).bind fun out => window out.2 (fun _ => true) 0x210000 len

/-- info: true -/
#guard_msgs in
#eval applied aarch64 (armTable 0x345678) 16 ==
  some (word 4 0x9404d59e ++ word 4 0xb00009a0 ++ word 4 0x9119e000 ++ word 4 0x17fffffd)

/-- info: true -/
#guard_msgs in
#eval applied x86 x86Table 20 ==
  some ([0xe8, 7, 0, 0, 0, 0x48, 0xc7, 0xc0] ++ word 4 0x21000c ++ word 8 0x21000c)

/-- info: true -/
#guard_msgs in
#eval applied (word 4 0xfffff000) [⟨0x210000, slide32, 0x2000, 0⟩] 4 == some (word 4 0x1000)

def rejects (text : List UInt8) (rs : List Record) : Bool :=
  (applied text rs 1).isNone

/- Branch out of range, misaligned target, signed overflow, overlapping fields,
   a field past the file bytes and a zero rounding granularity. -/
/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval [rejects aarch64 [⟨0x210000, call26, 0x210000 + 2 ^ 27, 0⟩],
  rejects aarch64 [⟨0x210000, call26, 0x210002, 0⟩],
  rejects x86 [⟨0x210008, abs32S, 2 ^ 31, 0⟩],
  rejects x86 [⟨0x210008, abs32S, 0, 0⟩, ⟨0x21000a, abs32S, 0, 0⟩],
  rejects x86 [⟨0x210012, abs32S, 0, 0⟩],
  rejects aarch64 [⟨0x210004, { adrPage with page := 0 }, 0, 0⟩]]

/-- Only the opcode byte of the call is certified. -/
def opcode : Nat → Bool := fun a => a == 0x210000

def callTable (far : Int) : List Record := [⟨0x210001, pc32, far, -4⟩]

private theorem resolve_site {img : Image} {r : Record} {f : Fix}
    (h : resolve img r = some f) : f.site = r.site := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; rfl
  · contradiction

private theorem resolve_length {img : Image} {r : Record} {f : Fix}
    (h : resolve img r = some f) : f.bytes.length = r.kind.width := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; simp [Kind.bytes]
  · contradiction

/-- One verdict for every call target the relocation accepts. -/
theorem any_target {P : Platform} {I : Isa P} (D : Domain I) (reset : D.A) (c : Cert D)
    {img out : Image} {fs : List Fix} {far : Int}
    (relocated : relocate img (callTable far) = some (fs, out)) :
    check D out opcode reset c = check D img opcode reset c := by
  refine check_relocated D relocated (avoids_sound ?_) reset c
  obtain ⟨mapped, _, _⟩ := relocate_sound relocated
  simp only [callTable, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at mapped
  obtain ⟨f, res, _, rest, eq⟩ := mapped
  cases rest
  cases eq
  have site := resolve_site res
  have len := resolve_length res
  simp only [avoids, List.all_cons, List.all_nil, Bool.and_true, site, len, pc32]
  decide

end RelocationCheck
