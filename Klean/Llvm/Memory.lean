import Klean.Llvm.Syntax

/-!
# Block-and-offset byte memory for the LLVM SSA evaluator

A small, zero-dependency memory: a finite map from block numbers to byte
arrays, allocated monotonically.  Multi-byte integers are little-endian and
masked to their declared width; out-of-bounds accesses return `none`.
-/
namespace Klean.Llvm

structure Data where
  bytes : List UInt8
  deriving Repr, Inhabited, BEq

structure Mem where
  next : Nat
  blocks : List (Nat × Data)
  deriving Repr, Inhabited, BEq

def Mem.empty : Mem := ⟨1, []⟩

def Mem.alloc (m : Mem) (size : Nat) : Mem × Nat :=
  let b := m.next
  ({ m with next := m.next + 1, blocks := (b, ⟨List.replicate size (0 : UInt8)⟩) :: m.blocks }, b)

def Mem.block? (m : Mem) (b : Nat) : Option Data :=
  (m.blocks.find? (fun x => x.1 == b)).map Prod.snd

def Mem.readByte (m : Mem) (b ofs : Nat) : Option UInt8 :=
  match m.block? b with
  | none => none
  | some blk => blk.bytes[ofs]?

def Mem.writeByte (m : Mem) (b ofs : Nat) (v : UInt8) : Option Mem :=
  match m.block? b with
  | none => none
  | some blk =>
      match blk.bytes[ofs]? with
      | none => none
      | some _ =>
          let bytes := blk.bytes.set ofs v
          some { m with blocks := m.blocks.map (fun x =>
            if x.1 == b then (b, { bytes := bytes }) else x) }

/-- Little-endian load of `w` bytes; `fuel` bounds the loop. -/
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
def Mem.storeLE (m : Mem) (b ofs w : Nat) (v : Nat) : Option Mem :=
  let rec go (fuel i : Nat) (acc : Mem) : Option Mem :=
    match fuel with
    | 0 => if i = w then some acc else none
    | fuel' + 1 =>
        if i = w then some acc
        else
          let byte : UInt8 := UInt8.ofNat ((v / 2 ^ (8 * i)) % 256)
          match acc.writeByte b (ofs + i) byte with
          | none => none
          | some acc' => go fuel' (i + 1) acc'
  go (w + 1) 0 m

/-- Round `x` up to a multiple of `a` (identity for `a = 0`). -/
def alignTo (x a : Nat) : Nat :=
  if a = 0 then x else ((x + a - 1) / a) * a

/-- Byte size and alignment of a type under the x86-64 System V layout
(pointers 8 bytes, structures padded to their largest member alignment). -/
partial def layout (t : Ty) : Nat × Nat :=
  match t with
  | .void => (0, 1)
  | .i 0 => (0, 1)
  | .i w => ((w + 7) / 8, alignTo ((w + 7) / 8) 1)
  | .ptr => (8, 8)
  | .arr len elem =>
      let (s, a) := layout elem
      (len * alignTo s a, a)
  | .agg [] => (0, 1)
  | .agg fields =>
      let rec go (fs : List Ty) (off maxA : Nat) : Nat × Nat :=
        match fs with
        | [] => (off, maxA)
        | f :: rest =>
            let (s, a) := layout f
            let off' := alignTo off a + s
            go rest off' (Nat.max maxA a)
      let (sz, a) := go fields 0 1
      (alignTo sz a, a)

def typeSize (t : Ty) : Nat := (layout t).1
def typeAlign (t : Ty) : Nat := (layout t).2

/-- Byte offset of field `idx` inside a struct type (0 for non-aggregates). -/
partial def fieldOffset (t : Ty) (idx : Nat) : Nat :=
  match t with
  | .agg fields =>
      let rec go (fs : List Ty) (i : Nat) (off : Nat) : Nat :=
        match fs with
        | [] => off
        | f :: rest =>
            if i == 0 then off
            else
              let (s, a) := layout f
              go rest (i - 1) (alignTo off a + s)
      go fields idx 0
  | _ => 0

/-- Element type of an array (or the type itself). -/
def elemTy (t : Ty) : Ty :=
  match t with | .arr _ e => e | _ => t

end Klean.Llvm
