import Solver.Machine.Relocation
import Solver.ThirdParty.EDSL.ELF.Format

/-! Random access to large fixed-address ELF64 files during kernel reduction.
Pages are little-endian natural literals. The tree includes the entire input,
including non-loadable sections. Virtual addresses index the flat link view. -/
namespace Solver.Machine.Memory.Linked
open Solver.Core Solver.Machine EDSL.ELF

inductive Pages where
  | page (value : Nat)
  | fork (offset : Nat) (left right : Pages)

def pageBytes := 1024

def Pages.byte (i : Nat) : Pages → UInt8
  | .page x => UInt8.ofNat (x >>> (8 * (i % pageBytes)))
  | .fork n l r => if i < n then l.byte i else r.byte i

structure File where
  size : Nat
  pages : Pages

def File.field (f : File) (i n : Nat) : Nat :=
  Relocation.number ((List.range n).map fun j => f.pages.byte (i + j))

def File.segment (f : File) (i : Nat) : Segment :=
  ⟨f.field (i+8) 8, f.field (i+16) 8, f.field (i+32) 8, f.field (i+40) 8,
    f.field (i+4) 4, f.field (i+48) 8⟩

/-- The bounded user-space loader's low-address and size limits do not
apply to a high-half link. Retain file, alignment and non-overlap checks. -/
def fits (size : Nat) (g : Segment) : Bool :=
  decide (g.fileSize ≤ g.memorySize ∧ g.offset + g.fileSize ≤ size ∧
    g.virtualAddress + g.memorySize ≤ 2^64) &&
  (g.alignment == 0 || (powerOfTwo g.alignment &&
    g.offset % g.alignment == g.virtualAddress % g.alignment))

def File.layout (f : File) (machine : Nat) : Option (List Segment) := do
  guard (f.size ≥ 64 && f.field 0 4 == 0x464c457f && f.field 4 3 == 0x10102 &&
    f.field 16 2 == 2 && f.field 18 2 == machine && f.field 20 4 == 1 &&
    f.field 52 2 == 64)
  let start := f.field 32 8
  let stride := f.field 54 2
  let n := f.field 56 2
  guard (stride ≥ 56 && start + n * stride ≤ f.size)
  let headers := (List.range n).map fun j => start + stride * j
  let gs := (headers.filter fun i => f.field i 4 == 1).map f.segment
  guard (gs.all (fits f.size) && decide (gs.Pairwise fun g h =>
    g.virtualAddress + g.memorySize ≤ h.virtualAddress))
  return gs

def backed (gs : List Segment) (pc size : Nat) : Bool :=
  size != 0 && gs.any fun g => g.executable &&
    decide (g.virtualAddress ≤ pc ∧ pc + size ≤ g.virtualAddress + g.fileSize)

/-- Load all segments including zero fill, with no address slide or runtime fixups. -/
def load (f : File) (gs : List Segment) : PhysicalMemory := fun p =>
  let a := p.toNat
  match gs.find? (fun g => decide (g.virtualAddress ≤ a ∧ a < g.virtualAddress + g.memorySize)) with
  | none => 0
  | some g =>
    let delta := a - g.virtualAddress
    if delta < g.fileSize then f.pages.byte (g.offset + delta) else 0

end Solver.Machine.Memory.Linked
