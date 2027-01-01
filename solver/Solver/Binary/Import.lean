import Solver.Binary.Artifact

/-! Match ELF64 function relocations to executable definitions in a second
file. This is a section-table property at link addresses. Choosing a provider,
applying a load bias and installing a value in the slot are separate steps. -/
namespace Solver.Binary.Import
open Solver.Machine.Image Solver.Binary.Artifact

structure Row where
  rela : Nat
  index : Nat
  site : Nat
  kind : Nat
  consumerTable : Nat
  source : Nat
  providerTable : Nat
  target : Nat
  name : List UInt8
  pc : Nat
  size : Nat

private structure Section where
  header : Nat
  off : Nat
  len : Nat

private def sectionAt (f : File) (i kind : Nat) : Option Section := do
  let sh ← f.field 40 8
  let stride ← f.field 58 2
  let count ← f.field 60 2
  guard (0 < sh && 64 ≤ stride && sh + count*stride ≤ f.size &&
    0 < i && i < count && i < 0xff00)
  let h := sh + i*stride
  guard (f.field (h+4) 4 == some kind && (← f.field (h+8) 8).testBit 1)
  let start ← f.field (h+24) 8
  let len ← f.field (h+32) 8
  guard (start + len ≤ f.size)
  return ⟨h, start, len⟩

-- Elf64_Rela and Elf64_Sym both have a 24-byte stride.
private def entry (f : File) (s : Section) (i : Nat) : Option Nat := do
  guard (f.field (s.header+56) 8 == some 24 && s.len % 24 == 0 && (i+1)*24 ≤ s.len)
  return s.off + 24*i

private def functionAt (f : File) (table slot : Nat) (name : List UInt8) : Option Nat := do
  let syms ← sectionAt f table 11
  let strings ← sectionAt f (← f.field (syms.header+40) 4) 3
  let sym ← entry f syms slot
  let info ← f.field (sym+4) 1
  -- STB_GLOBAL or STB_WEAK, STT_FUNC, STV_DEFAULT.
  guard (slot != 0 && (info == 0x12 || info == 0x22) && f.field (sym+5) 1 == some 0)
  let offset ← f.field sym 4
  guard (0 < offset && offset + name.length < strings.len)
  guard (f.slice (strings.off+offset) (name.length+1) == name ++ [0])
  return sym

def matchesEntry (client provider : File) (text : Mapping) (r : Row) : Bool := Option.isSome do
  guard (client.field 18 2 == some 62 && provider.field 18 2 == some 62 &&
    provider.field 16 2 == some 3)
  guard (!r.name.isEmpty && !r.name.contains 0 && (r.kind == 6 || r.kind == 7))
  let relas ← sectionAt client r.rela 4
  guard (client.field (relas.header+40) 4 == some r.consumerTable)
  let rel ← entry client relas r.index
  guard (client.field rel 8 == some r.site &&
    client.field (rel+8) 8 == some (r.source * 2^32 + r.kind) &&
    client.field (rel+16) 8 == some 0)
  let src ← functionAt client r.consumerTable r.source r.name
  guard (client.field (src+6) 2 == some 0)
  let dst ← functionAt provider r.providerTable r.target r.name
  guard (provider.field (dst+8) 8 == some r.pc && provider.field (dst+16) 8 == some r.size)
  let code ← sectionAt provider (← provider.field (dst+6) 2) 1
  let base ← provider.field (code.header+16) 8
  guard ((← provider.field (code.header+8) 8).testBit 2 && base ≤ r.pc &&
    r.pc + max 1 r.size ≤ base + code.len &&
    code.off + (r.pc-base) == text.off + (r.pc-text.base))
  return ()

/-- Even an unsized definition must have a file-backed entry byte. The
provider's initial memory contains the entire declared extent when nonempty. -/
def Receipt (client provider : File) (text : Mapping) (r : Row) : Prop :=
  matchesEntry client provider text r = true ∧
  (∃ img, parse client.bytes false = some img ∧
    ∃ g ∈ img.segments, g.write = true ∧ g.base ≤ r.site ∧ r.site + 8 ≤ g.base + g.size) ∧
  ∃ img, parse provider.bytes false = some img ∧ text.ok provider ∧ text.segment provider ∈ img.segments ∧
    text.base ≤ r.pc ∧ r.pc + max 1 r.size ≤ text.base + text.len ∧
    ∀ before, fetch (load img before) r.pc (max 1 r.size) =
      provider.slice (text.off + (r.pc-text.base)) (max 1 r.size)

theorem receipt {client provider : File} {c p : Image} {text : Mapping} {r : Row}
    {g : Segment}
    (consumer : parse client.bytes false = some c)
    (slot : g ∈ c.segments)
    (writable : g.write = true ∧ g.base ≤ r.site ∧ r.site + 8 ≤ g.base + g.size)
    (parsed : parse provider.bytes false = some p)
    (valid : text.ok provider) (mem : text.segment provider ∈ p.segments)
    (extent : text.base ≤ r.pc ∧ r.pc + max 1 r.size ≤ text.base + text.len)
    (checked : matchesEntry client provider text r = true) :
    Receipt client provider text r :=
  ⟨checked, ⟨c, consumer, g, slot, writable⟩, p, parsed, valid, mem, extent.1, extent.2, fun before =>
    fetch_slice valid mem (load_loaded (parse_check parsed) before) extent.1 extent.2⟩

end Solver.Binary.Import
