import Solver.Isa.Jit.Leaf
import Solver.AxiomGate

/-! Replay one ELF snapshot. Reify all bytes as kernel literals, including
bytes outside the selected ranges. Only the search for candidates uses
the interpreter. The declarations below check the layout and every batch
again by kernel reduction. -/
open Lean Lean.Elab.Command Solver.Isa.Jit.Elf Solver.Isa.Jit.Elf.Leaf

inductive Pages where
  | page (data : Nat)
  | split (atPage : Nat) (left right : Pages)

def Pages.get (i : Nat) : Pages → Nat
  | .page data => data
  | .split pivot left right => if i < pivot then get i left else get i right

def snapshot (size : Nat) (pages : Pages) : File :=
  ⟨size, fun i => UInt8.ofNat (pages.get (i / 4096) >>> (8 * (i % 4096)))⟩

def packFile (bs : ByteArray) : Expr := Id.run do
  let mut nodes := #[]
  for start in [0:bs.size:4096] do
    let stop := min (start+4096) bs.size
    let mut v := 0
    for j in [0:(stop-start)%8] do
      v := (v <<< 8) + bs[stop-1-j]!.toNat
    for j in [0:(stop-start)/8] do
      let off := start + ((stop-start)/8-1-j)*8
      v := (v <<< 64) + (bs.extract off (off+8)).toUInt64LE!.toNat
    nodes := nodes.push (mkApp (mkConst ``Pages.page) (mkRawNatLit v))
  let mut width := 1
  for _ in [0:nodes.size.log2+1] do
    let mut next := #[]
    for j in [0:nodes.size:2] do
      next := next.push (if j+1 < nodes.size then mkApp3 (mkConst ``Pages.split)
        (mkRawNatLit ((j+1)*width)) nodes[j]! nodes[j+1]! else nodes[j]!)
    width := width * 2
    nodes := next
  return mkApp2 (mkConst ``snapshot) (mkRawNatLit bs.size) nodes[0]!

def literals (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (mkApp3 (mkConst ``List.cons [.zero]) ty) (mkApp (mkConst ``List.nil [.zero]) ty)

def literalLayout (l : File.Layout) : Expr :=
  let regions := l.loads.map fun r => mkApp6 (mkConst ``EDSL.ELF.Segment.mk)
    (mkRawNatLit r.offset) (mkRawNatLit r.virtualAddress) (mkRawNatLit r.fileSize)
    (mkRawNatLit r.memorySize) (mkRawNatLit r.flags) (mkRawNatLit r.alignment)
  mkApp2 (mkConst ``File.Layout.mk) (mkRawNatLit l.entry)
    (literals (mkConst ``EDSL.ELF.Segment) regions)

def literalRow (a : Range) : Expr :=
  mkApp6 (mkConst ``Range.mk) (mkRawNatLit a.pc) (mkRawNatLit a.size)
    (literals (mkConst ``Nat) (a.widths.map mkRawNatLit)) (mkRawNatLit a.table) (mkRawNatLit a.index)
    (literals (mkConst ``Nat) (a.writes.map mkRawNatLit))

def defineInput (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.defnDecl { name, type, value, levelParams := [], hints := .abbrev, safety := .safe })

set_option maxRecDepth 8192
set_option maxHeartbeats 0

run_cmd do
  let some path ← IO.getEnv "LEANCC_IMAGE" | throwError "missing ELF"
  let data ← IO.FS.readBinFile path
  let f : File := ⟨data.size, fun i => data[i]!⟩
  let some l := f.layout | throwError "expected a valid fixed-address x86-64 executable"
  defineInput `artifact (mkConst ``File) (packFile data)
  defineInput `plan (mkConst ``File.Layout) (literalLayout l)
  let input := mkIdent `artifact
  let layout := mkIdent `plan
  let checked := mkIdent `layoutChecked
  elabCommand (← `(theorem $checked : File.layout $input = some $layout := by decide +kernel))
  let some spans ← IO.getEnv "LEANCC_SPANS" | throwError "missing ranges"
  let mut rows := #[]
  for line in ← IO.FS.lines spans do
    let some (pc :: size :: table :: idx :: widths) := (line.splitOn " ").mapM String.toNat?
      | throwError "invalid range"
    let some region := l.loads.find? (fun r => r.executable && r.virtualAddress ≤ pc &&
        pc + size ≤ r.virtualAddress + r.fileSize) | continue
    let bytes := f.block region pc size
    if !checkBody widths bytes then continue
    let a : Range := ⟨pc, size, widths, table, idx, destinations widths bytes⟩
    if accepts f l a then rows := rows.push a
  for start in [0:rows.size:64] do
    let chunk := rows.extract start (start+64)
    let name := Name.mkSimple s!"ranges{start}"
    let proofName := Name.mkSimple s!"closed{start}"
    let ty := mkConst ``Range
    defineInput name (mkApp (mkConst ``List [.zero]) ty) (literals ty (chunk.toList.map literalRow))
    let id := mkIdent name
    elabCommand (← `(theorem $(mkIdent proofName) : ∀ a ∈ $id, Closed $input a :=
      batch $checked (by decide +kernel)))
    unless Klean.constantOk (← getEnv) proofName do throwError "axiom audit failed"
    for a in chunk do IO.println s!"closed {a.pc} {a.size} {a.writes}"
