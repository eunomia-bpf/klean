import Solver.Llvm.Syntax

/-!
# Block-and-offset byte memory for the LLVM SSA evaluator

A small, zero-dependency memory: a finite map from block numbers to byte
arrays, allocated monotonically.  Multi-byte integers are little-endian and
masked to their declared width; out-of-bounds accesses return `none`.
-/
namespace Klean.Llvm

structure Data where
  bytes : List UInt8 := []
  /-- One bit per byte: `true` once the byte has been written.  Fresh
  allocations start uninitialised so loads from them are detected. -/
  init : List Bool := []
  poison : List Bool := []
  deriving Repr, Inhabited, BEq

structure Mem where
  next : Nat
  blocks : List (Nat × Data)
  deriving Repr, Inhabited, BEq

def Mem.empty : Mem := ⟨1, []⟩

/-- Allocate a fresh block of `size` bytes (all uninitialised). -/
def Mem.alloc (m : Mem) (size : Nat) : Mem × Nat :=
  let b := m.next
  let d : Data := ⟨List.replicate size 0, List.replicate size false, List.replicate size false⟩
  let m' : Mem := { m with next := m.next + 1, blocks := (b, d) :: m.blocks }
  (m', b)

def Mem.block? (m : Mem) (b : Nat) : Option Data :=
  (m.blocks.find? (fun x => x.1 == b)).map Prod.snd

/-- Total block lookup: a missing block reads as an empty byte list. -/
def Mem.bytesOf (m : Mem) (b : Nat) : List UInt8 :=
  match m.block? b with | none => [] | some blk => blk.bytes

/-- Bytes known to have been written. -/
def Mem.initOf (m : Mem) (b : Nat) : List Bool :=
  match m.block? b with | none => [] | some blk => blk.init

/-- Read a byte; `none` if the block is missing, the offset is out of
bounds, or the byte is still uninitialised. -/
def Mem.readByte (m : Mem) (b ofs : Nat) : Option UInt8 :=
  match m.block? b with
  | none => none
  | some blk =>
      if blk.init[ofs]? == some true then blk.bytes[ofs]? else none

/-- Write a byte (marking it initialised); `none` if out of bounds. -/
def Mem.writeByte (m : Mem) (b ofs : Nat) (v : UInt8) (poison := false) : Option Mem :=
  match m.block? b with
  | none => none
  | some blk =>
      match blk.bytes[ofs]? with
      | none => none
      | some _ =>
          let bytes := blk.bytes.set ofs v
          let init := blk.init.set ofs true
          some { m with blocks := m.blocks.map (fun x =>
            if x.1 == b then (b, { bytes, init, poison := blk.poison.set ofs poison }) else x) }

/-- Little-endian load of `w` bytes; `fuel` bounds the loop.
Uninitialised or out-of-bounds bytes give `none`. -/
def Mem.loadLE (m : Mem) (b ofs w : Nat) : Option Nat :=
  let rec go (fuel i acc : Nat) : Option Nat :=
    match fuel with
    | 0 => if i = w then some acc else none
    | fuel' + 1 =>
        if i = w then some acc
        else
          match m.readByte b (ofs + i) with
          | none => none
          | some byte => go fuel' (i + 1) (acc + byte.toNat * 2 ^ (8 * i))
  go (w + 1) 0 0

/-- Little-endian store of the low `w` bytes of `v`. -/
def Mem.storeLE (m : Mem) (b ofs w : Nat) (v : Nat) (poison := false) : Option Mem :=
  let rec go (fuel i : Nat) (acc : Mem) : Option Mem :=
    match fuel with
    | 0 => if i = w then some acc else none
    | fuel' + 1 =>
        if i = w then some acc
        else
          let byte : UInt8 := UInt8.ofNat ((v / 2 ^ (8 * i)) % 256)
          match acc.writeByte b (ofs + i) byte poison with
          | none => none
          | some acc' => go fuel' (i + 1) acc'
  go (w + 1) 0 m

/-- A scalar load overlapping even one poisoned byte is poisoned. -/
def Mem.hasPoison (m : Mem) (b ofs w : Nat) : Bool :=
  match m.block? b with
  | some blk => ((blk.poison.drop ofs).take w).any id
  | none => false

/-- Make every byte of block `b` unwritten again, as in a fresh allocation.
The size is unchanged, and a missing block stays missing. -/
def Mem.forget (m : Mem) (b : Nat) : Mem :=
  { m with blocks := m.blocks.map (fun x =>
    if x.1 == b then (x.1, { x.2 with
      init := List.replicate x.2.init.length false,
      poison := List.replicate x.2.poison.length false }) else x) }

/-- Nesting depth of a type's aggregate/array structure (termination measure). -/
def tyDepth (t : Ty) : Nat :=
  match t with
  | .void => 0
  | .i _ => 0
  | .ptr => 0
  | .arr _ elem => tyDepth elem + 1
  | .agg fields => tyDepthList fields + 1
where
  tyDepthList : List Ty → Nat
  | [] => 0
  | f :: rest => Nat.max (tyDepth f) (tyDepthList rest)

/-- Round `x` up to a multiple of `a` (identity for `a = 0`). -/
def alignTo (x a : Nat) : Nat :=
  if a = 0 then x else ((x + a - 1) / a) * a

/-- ABI alignment of an integer stored in `bytes` bytes under the x86-64 data
layout: the next power of two, at most 16. -/
def intAlign (bytes : Nat) : Nat :=
  if bytes ≤ 1 then 1 else if bytes ≤ 2 then 2 else if bytes ≤ 4 then 4
  else if bytes ≤ 8 then 8 else 16

/-- Byte size and alignment of a type under the x86-64 System V layout
(pointers 8 bytes, structures padded to their largest member alignment).
Total: recursion is bounded by the type's nesting depth. -/
def layoutAux (fuel : Nat) (t : Ty) : Nat × Nat :=
  match fuel with
  | 0 => (0, 1)
  | fuel' + 1 =>
    match t with
    | .void => (0, 1)
    | .i 0 => (0, 1)
    | .i w => ((w + 7) / 8, intAlign ((w + 7) / 8))
    | .ptr => (8, 8)
    | .arr len elem =>
        let (s, a) := layoutAux fuel' elem
        (len * alignTo s a, a)
    | .agg [] => (0, 1)
    | .agg fields =>
        let (sz, a) := layoutFields fuel' fields 0 1
        (alignTo sz a, a)
where
  layoutFields (fuel' : Nat) (fs : List Ty) (off maxA : Nat) : Nat × Nat :=
    match fs with
    | [] => (off, maxA)
    | f :: rest =>
        let (s, a) := layoutAux fuel' f
        layoutFields fuel' rest (alignTo off a + alignTo s a) (Nat.max maxA a)

def layout (t : Ty) : Nat × Nat := layoutAux (tyDepth t + 1) t

def typeSize (t : Ty) : Nat := (layout t).1
def typeAlign (t : Ty) : Nat := (layout t).2
/-- Distance between adjacent objects of this type. `typeSize` is the number of
bytes a load or store accesses, which is smaller for `i24`, `i40`, `i48`, `i56`. -/
def allocSize (t : Ty) : Nat := alignTo (typeSize t) (typeAlign t)

/-- Byte offset of field `idx` inside a struct type (0 for non-aggregates). -/
def fieldOffsetList (t : Ty) (i : Nat) (fs : List Ty) (off : Nat) : Nat :=
  match fs with
  | [] => off
  | f :: rest =>
      let (s, a) := layout f
      let start := alignTo off a
      if i == 0 then start else fieldOffsetList t (i - 1) rest (start + alignTo s a)

def fieldOffset (t : Ty) (idx : Nat) : Nat :=
  match t with
  | .agg fields => fieldOffsetList t idx fields 0
  | _ => 0

/-- Element type of an array (or the type itself). -/
def elemTy (t : Ty) : Ty :=
  match t with | .arr _ e => e | _ => t

end Klean.Llvm
