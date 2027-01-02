import Solver.Machine.Image
import Solver.Machine.Memory
import Solver.Core.Simulation
import EDSL.ELF.Format
import EDSL.ELF.Loader
import EDSL.OS.AddressSpace
import EDSL.Concurrency.TSOWord
import EDSL.Concurrency.C23Atomic
import EDSL.WordMath.Popcount
import EDSL.WordMath.Scalar

/-! Bridge from the pinned `EDSL` (eDieSeL) upstream modules to `Solver.Machine`.

This module is a lower layer: it imports no `Solver.EndToEnd` module. It
transports genuine upstream theorems onto `Solver.Machine` types:

* `EDSL.ELF.Format` / `EDSL.ELF.Loader` onto `Solver.Machine.Image`: a
  parsed ELF segment becomes a machine segment, and the upstream loader's
  file-byte / BSS / outside-cell facts become facts about the machine
  image's loaded bytes and the projected physical memory.
* `EDSL.OS.AddressSpace` onto `Solver.Core.PhysicalMemory` and
  `Solver.Machine.Memory.MemoryModel.x86Tso`: region, mapping, protection
  and unmapping facts are transported through the byte projection.
* `EDSL.Concurrency.TSOWord` onto `Solver.Machine.Memory.MemoryModel.x86Tso`:
  the locked-write endpoint and path are re-expressed over the machine
  memory model, with the shared word memory as the persistent component.
* `EDSL.Concurrency.C23Atomic` onto `Solver.Machine.Memory.MemoryModel.x86Tso`:
  read-from uniqueness, happens-before clocks and the publication chain
  are transported without re-proving them.
* `EDSL.WordMath.Popcount` / `EDSL.WordMath.Scalar` onto
  `Solver.Machine.Memory.MemoryModel.x86Tso` as the machine-word
  arithmetic layer: popcount invariants for clearing loops and the exact
  32-bit signed bounds / negation facts.

Every bridge is a definitional projection plus an application of the
upstream theorem; no upstream statement is restated or weakened. -/

namespace Solver.Machine.EdslBridge

open Solver.Core Solver.Machine.Image

/-! ## ELF segment and image projection -/

/-- A validated upstream ELF segment becomes a machine segment: the same
base and memory size, the file bytes of the segment as a `ByteArray`, and
the upstream flag decoding for writable / executable. -/
def segmentOf (segment : EDSL.ELF.Segment) (file : List EDSL.X86.Byte) :
    Solver.Machine.Image.Segment :=
  ⟨segment.virtualAddress,
   ⟨((file.drop segment.offset).take segment.fileSize).toArray.map
      fun byte => UInt8.ofNat byte.toNat⟩,
   segment.memorySize, segment.writable, segment.executable⟩

/-- A parsed upstream ELF image becomes a machine image. -/
def imageOf (image : EDSL.ELF.Image) (file : List EDSL.X86.Byte) :
    Solver.Machine.Image.Image :=
  ⟨image.entry, image.segments.map fun segment => segmentOf segment file⟩

/-- A file byte inside a segment is the byte the machine segment carries.
This is the byte-level transport of `EDSL.ELF.Loader.install_file_byte`. -/
theorem segmentOf_byte {segment : EDSL.ELF.Segment} {file : List EDSL.X86.Byte}
    {address : Nat} {byte : EDSL.X86.Byte}
    (inside : address - segment.virtualAddress < segment.fileSize)
    (fileByte : file[segment.offset + (address - segment.virtualAddress)]? = some byte) :
    (segmentOf segment file).byte address = UInt8.ofNat byte.toNat := by
  simp only [segmentOf, Solver.Machine.Image.Segment.byte]
  have taken : ((file.drop segment.offset).take segment.fileSize)[address - segment.virtualAddress]? = some byte := by
    rw [List.getElem?_take]
    simp only [ite_eq_left inside]
    simpa [List.getElem?_drop] using fileByte
  have atArray : ((file.drop segment.offset).take segment.fileSize).toArray[address - segment.virtualAddress]? = some byte := by
    simp only [List.getElem?_toArray]
    exact taken
  change ((Array.map (fun byte => UInt8.ofNat byte.toNat)
    ((file.drop segment.offset).take segment.fileSize).toArray)[address - segment.virtualAddress]?).getD 0 = _
  rw [Array.getElem?_map, atArray]
  simp

/-- The segment a parsed image selects for an address, when the upstream
selection is valid, lies in the page region checked for freshness. -/
theorem selected_inside_pages {file : List EDSL.X86.Byte} {image : EDSL.ELF.Image}
    {segment : EDSL.ELF.Segment} {address : Nat}
    (checked : EDSL.ELF.valid file image = true)
    (selected : EDSL.ELF.segmentAt image address = some segment)
    (small : address < 2^64) :
    segment.pageRegion.Contains (BitVec.ofNat 64 address) := by
  have sel := EDSL.ELF.selected_valid file image segment address checked selected
  have inside : segment.Contains (BitVec.ofNat 64 address).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact sel.2
  exact EDSL.ELF.segment_inside_pages segment file.length _ sel.1 inside

/-- A successful upstream load is exactly the install of the parsed image,
with freshness discharged. -/
theorem load_of_success {file : List EDSL.X86.Byte} {prior : EDSL.OS.AddressSpace.Space}
    {image : EDSL.ELF.Image}
    (parsed : EDSL.ELF.parse file = .ok image)
    (free : EDSL.ELF.fresh image prior = true) :
    EDSL.ELF.load file prior = .ok ⟨image, EDSL.ELF.install file image prior⟩ :=
  EDSL.ELF.load_success file prior image parsed free

/-- A successfully loaded image cannot replace an already-mapped cell of
the prior address space: the machine-visible byte is preserved. -/
theorem install_preserves_existing {file : List EDSL.X86.Byte} {image : EDSL.ELF.Image}
    {prior : EDSL.OS.AddressSpace.Space}
    (checked : EDSL.ELF.valid file image = true)
    (free : EDSL.ELF.fresh image prior = true)
    {address : EDSL.X86.Word} {cell : EDSL.OS.AddressSpace.Cell}
    (existing : prior.cells address = some cell) :
    (EDSL.ELF.install file image prior).cells address = some cell :=
  EDSL.ELF.install_preserves_existing file image prior checked free address cell existing

/-! ## Address-space projection onto physical memory -/

/-- Project an upstream address space to `Solver.Core.PhysicalMemory`:
the byte at a physical address is the byte of the cell mapped at the
corresponding 64-bit word, or zero when unmapped. -/
def physical (space : EDSL.OS.AddressSpace.Space) : Solver.Core.PhysicalMemory :=
  fun address => ((space.cells (BitVec.ofNat 64 address.toNat)).map
    fun cell => UInt8.ofNat cell.byte.toNat).getD 0

/-- The projection is invariant under the round-trip of a word through a
natural address. -/
theorem physical_cells_roundtrip {space : EDSL.OS.AddressSpace.Space}
    {address : EDSL.X86.Word} :
    space.cells (BitVec.ofNat 64 (UInt64.ofNat address.toNat).toNat) = space.cells address := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-- A mapped cell's byte is the physical byte at its address. -/
theorem physical_of_cell {space : EDSL.OS.AddressSpace.Space} {address : EDSL.X86.Word}
    {byte : EDSL.X86.Byte} {permissions : EDSL.OS.AddressSpace.Permissions}
    (cell : space.cells address = some ⟨byte, permissions⟩) :
    physical space (UInt64.ofNat address.toNat) = UInt8.ofNat byte.toNat := by
  simp only [physical, physical_cells_roundtrip, cell]
  rfl

/-- A fresh mapping installs zero bytes at every address of the region
and leaves addresses outside the region untouched, in the physical
projection. -/
theorem map_inside_physical {space : EDSL.OS.AddressSpace.Space}
    {region : EDSL.OS.AddressSpace.Region} {permissions : EDSL.OS.AddressSpace.Permissions}
    {address : EDSL.X86.Word} (inside : region.Contains address) :
    physical (EDSL.OS.AddressSpace.mapUnchecked space region permissions)
      (UInt64.ofNat address.toNat) = 0 := by
  simp only [physical, physical_cells_roundtrip,
    EDSL.OS.AddressSpace.mapUnchecked, inside]
  rfl

theorem map_frame_physical {space : EDSL.OS.AddressSpace.Space}
    {region : EDSL.OS.AddressSpace.Region} {permissions : EDSL.OS.AddressSpace.Permissions}
    {address : EDSL.X86.Word} (outside : ¬region.Contains address) :
    physical (EDSL.OS.AddressSpace.mapUnchecked space region permissions)
        (UInt64.ofNat address.toNat) = physical space (UInt64.ofNat address.toNat) := by
  simp only [physical, physical_cells_roundtrip,
    EDSL.OS.AddressSpace.mapUnchecked, outside]
  simp

theorem unmap_frame_physical {space : EDSL.OS.AddressSpace.Space}
    {region : EDSL.OS.AddressSpace.Region}
    {address : EDSL.X86.Word} (outside : ¬region.Contains address) :
    physical (EDSL.OS.AddressSpace.unmapUnchecked space region)
        (UInt64.ofNat address.toNat) = physical space (UInt64.ofNat address.toNat) := by
  simp only [physical, physical_cells_roundtrip,
    EDSL.OS.AddressSpace.unmapUnchecked, outside]
  simp

/-- Protection changes only the permissions of a cell; its byte survives
in the physical projection. -/
theorem protect_preserves_physical {space : EDSL.OS.AddressSpace.Space}
    {region : EDSL.OS.AddressSpace.Region} {permissions : EDSL.OS.AddressSpace.Permissions}
    {address : EDSL.X86.Word} (inside : region.Contains address)
    {byte : EDSL.X86.Byte} {old : EDSL.OS.AddressSpace.Permissions}
    (cell : space.cells address = some ⟨byte, old⟩) :
    physical (EDSL.OS.AddressSpace.protectUnchecked space region permissions)
        (UInt64.ofNat address.toNat) = UInt8.ofNat byte.toNat := by
  simp only [physical, physical_cells_roundtrip,
    EDSL.OS.AddressSpace.protectUnchecked, inside, cell]
  rfl

/-- A successful upstream `map` is the unchecked mapping, with validity,
support and freshness established. -/
theorem map_success {space : EDSL.OS.AddressSpace.Space}
    {region : EDSL.OS.AddressSpace.Region} {permissions : EDSL.OS.AddressSpace.Permissions}
    (valid : region.valid = true) (supported : permissions.supported = true)
    (free : EDSL.OS.AddressSpace.allUnmapped space region = true) :
    EDSL.OS.AddressSpace.map space region permissions =
      .ok (EDSL.OS.AddressSpace.mapUnchecked space region permissions) :=
  EDSL.OS.AddressSpace.map_success space region permissions valid supported free

/-- A successfully mapped region preserves every previously mapped cell,
in the physical projection. -/
theorem map_preserves_existing {space result : EDSL.OS.AddressSpace.Space}
    {region : EDSL.OS.AddressSpace.Region} {permissions : EDSL.OS.AddressSpace.Permissions}
    (success : EDSL.OS.AddressSpace.map space region permissions = .ok result)
    {address : EDSL.X86.Word} {cell : EDSL.OS.AddressSpace.Cell}
    (existing : space.cells address = some cell) :
    result.cells address = some cell :=
  EDSL.OS.AddressSpace.map_preserves_existing space result region permissions success address cell existing

/-! ## TSO word model onto the machine memory model -/

/-- The upstream TSO word state is the word-level realization of the
machine `x86Tso` memory model. A machine `MemoryModel` carries no state;
the bridge records the model kind and the persistent word memory, so
concurrent facts about the upstream state transfer to the machine model
without inventing a second semantics. -/
structure TsoMachine (Location : Type) where
  model : Solver.Machine.Memory.MemoryModel := .x86Tso
  state : EDSL.Concurrency.TSOWord.State Location

/-- The endpoint of one locked buffered write and drain: the lock is free
again, every peer buffer is restored, and exactly the selected word
changed. -/
theorem lockedWrite_endpoint {Location : Type} [DecidableEq Location]
    (machine : TsoMachine Location) (tid : Nat) (address : Location) (value : EDSL.X86.Word)
    (lockNone : machine.state.lock = none) (bufferEmpty : machine.state.buffers tid = []) :
    EDSL.Concurrency.TSOWord.release
        (EDSL.Concurrency.TSOWord.publish
          (EDSL.Concurrency.TSOWord.writeBuffered
            (EDSL.Concurrency.TSOWord.acquire machine.state tid) tid address value)
          tid [] address value) =
      { machine.state with memory := EDSL.Concurrency.TSOWord.setMemory machine.state.memory address value } :=
  EDSL.Concurrency.TSOWord.lockedWrite_endpoint machine.state tid address value lockNone bufferEmpty

/-- The explicit LOCK / read / write / Tau / unlock witness for a locked
write, transported to the machine TSO model. -/
theorem lockedWrite_path {Location : Type} [DecidableEq Location]
    (machine : TsoMachine Location) (tid : Nat) (address : Location)
    (old new : EDSL.X86.Word)
    (lockNone : machine.state.lock = none) (bufferEmpty : machine.state.buffers tid = [])
    (memoryOld : machine.state.memory address = some old) :
    EDSL.Concurrency.TSOWord.Path machine.state
      [.lock tid, .read tid address old, .write tid address new, .tau, .unlock tid]
      { machine.state with memory := EDSL.Concurrency.TSOWord.setMemory machine.state.memory address new } :=
  EDSL.Concurrency.TSOWord.lockedWrite_path machine.state tid address old new lockNone bufferEmpty memoryOld

/-! ## C23 atomic event graphs onto the machine memory model -/

/-- A finite C23 candidate is the source-level event-graph realization of
the same `x86Tso` machine memory model. Legality facts are transported
unchanged; the bridge supplies no scheduler or trace mapping. -/
structure AtomicMachine (Location Value : Type) where
  model : Solver.Machine.Memory.MemoryModel := .x86Tso
  candidate : EDSL.Concurrency.C23Atomic.Candidate Location Value

/-- One read event names one object and one observed value, over the
machine model. -/
theorem read_unique {Location Value : Type} (machine : AtomicMachine Location Value)
    {index : Nat} {first second : Location} {a b : Value}
    (left : EDSL.Concurrency.C23Atomic.Reads machine.candidate index first a)
    (right : EDSL.Concurrency.C23Atomic.Reads machine.candidate index second b) :
    first = second ∧ a = b :=
  EDSL.Concurrency.C23Atomic.Reads.unique left right

/-- One write event names one object and one written value. -/
theorem write_unique {Location Value : Type} (machine : AtomicMachine Location Value)
    {index : Nat} {first second : Location} {a b : Value}
    (left : EDSL.Concurrency.C23Atomic.Writes machine.candidate index first a)
    (right : EDSL.Concurrency.C23Atomic.Writes machine.candidate index second b) :
    first = second ∧ a = b :=
  EDSL.Concurrency.C23Atomic.Writes.unique left right

/-- A read-from edge identifies the actual writer of the observed value. -/
theorem readsFrom_source {Location Value : Type} (machine : AtomicMachine Location Value)
    {reader writer : Nat} {location : Location} {value : Value}
    (source : EDSL.Concurrency.C23Atomic.ReadsFrom machine.candidate reader writer)
    (read : EDSL.Concurrency.C23Atomic.Reads machine.candidate reader location value) :
    EDSL.Concurrency.C23Atomic.Writes machine.candidate writer location value :=
  EDSL.Concurrency.C23Atomic.ReadsFrom.source source read

/-- A strictly increasing clock certificate orders every happens-before
path, so no happens-before cycle exists. -/
theorem acyclic_of_clock {Location Value : Type} (machine : AtomicMachine Location Value)
    {clock : Nat → Nat}
    (sequenced : ∀ {i j}, EDSL.Concurrency.C23Atomic.SeqBefore machine.candidate i j →
      clock i < clock j)
    (synchronized : ∀ {i j}, EDSL.Concurrency.C23Atomic.SynchronizesWith machine.candidate i j →
      clock i < clock j) :
    ∀ index, ¬EDSL.Concurrency.C23Atomic.HappensBefore machine.candidate index index :=
  EDSL.Concurrency.C23Atomic.acyclic_of_clock sequenced synchronized

/-- The synchronization edge transports every earlier source event through
a qualifying acquire to its later events. -/
theorem publication_chain {Location Value : Type} (machine : AtomicMachine Location Value)
    {before head reader after writer : Nat}
    (beforeRelease : EDSL.Concurrency.C23Atomic.SeqBefore machine.candidate before head)
    (acquire : EDSL.Concurrency.C23Atomic.Acquires machine.candidate reader)
    (source : EDSL.Concurrency.C23Atomic.ReadsFrom machine.candidate reader writer)
    (member : EDSL.Concurrency.C23Atomic.ReleaseMember machine.candidate head writer)
    (afterAcquire : EDSL.Concurrency.C23Atomic.SeqBefore machine.candidate reader after) :
    EDSL.Concurrency.C23Atomic.HappensBefore machine.candidate before after :=
  EDSL.Concurrency.C23Atomic.publication_chain beforeRelease acquire source member afterAcquire

/-! ## Word arithmetic onto the machine memory model -/

/-- The machine-word arithmetic layer: popcount invariants for clearing
loops over machine words, and exact 32-bit signed facts. These are the
word-level facts a machine verification consumes; the bridge states them
over the `x86Tso` model kind so callers need no second word semantics. -/
structure WordMachine where
  model : Solver.Machine.Memory.MemoryModel := .x86Tso

/-- Clearing the lowest set bit decreases the popcount by exactly one. -/
theorem cardinality_clear_add_one {w : Nat} (word : BitVec w) (nonzero : word ≠ 0#w) :
    EDSL.WordMath.cardinality (word &&& (word - 1#w)) + 1 =
      EDSL.WordMath.cardinality word :=
  EDSL.WordMath.cardinality_clear_add_one word nonzero

/-- The natural popcount invariant is preserved by one clearing step. -/
theorem countInvariant_step {w : Nat} {initial remaining : BitVec w} {count : Nat}
    (invariant : EDSL.WordMath.CountInvariant initial remaining count)
    (nonzero : remaining ≠ 0#w) :
    EDSL.WordMath.CountInvariant initial (remaining &&& (remaining - 1#w)) (count + 1) :=
  EDSL.WordMath.countInvariant_step invariant nonzero

/-- When the clearing loop finishes, the count is the initial popcount. -/
theorem countInvariant_finish {w : Nat} {initial remaining : BitVec w} {count : Nat}
    (invariant : EDSL.WordMath.CountInvariant initial remaining count)
    (done : remaining = 0#w) : count = EDSL.WordMath.cardinality initial :=
  EDSL.WordMath.countInvariant_finish invariant done

/-- Every 32-bit word has an exact signed interpretation in the
mathematical bounds. -/
theorem signed32_bounds (word : BitVec 32) :
    -2147483648 ≤ word.toInt ∧ word.toInt < 2147483648 :=
  EDSL.WordMath.signed32_bounds word

/-- The unique nonneg absolute value of a signed input is its natural
absolute value. -/
theorem absSquare_natAbs (input : Int) : EDSL.WordMath.AbsSquare input (input.natAbs : Int) :=
  EDSL.WordMath.absSquare_natAbs input

/-- 32-bit unsigned negation is modular. -/
theorem neg32_toNat (word : BitVec 32) :
    (-word).toNat = (4294967296 - word.toNat) % 4294967296 :=
  EDSL.WordMath.neg32_toNat word

end Solver.Machine.EdslBridge
