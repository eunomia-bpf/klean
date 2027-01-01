import Solver.Binary
import Lean.Data.Json

open Solver.Binary X86

-- Width, REX extensions, SIB, RIP-relative and signed fields.
example : decode [0x4f, 0x8b, 0x54, 0xac, 0xf8] = some (.user
    ⟨.mov .q (.reg .r10) (.mem {base := some .r12, index := some .r13, scale := .s4, disp := -8}), 5⟩) := by decide +kernel
example : decode [0x8b, 0x05, 0xfc, 0xff, 0xff, 0xff] = some (.user
    ⟨.mov .d (.reg .rax) (.mem {ripRel := true, disp := -4}), 6⟩) := by decide +kernel
example : decode [0x88, 0xe0] = some (.user ⟨.mov .b (.reg .rax) (.reg .rax true), 2⟩) :=
  by decide +kernel
example : decode [0x40, 0x88, 0xe0] = some (.user ⟨.mov .b (.reg .rax) (.reg .rsp), 3⟩) :=
  by decide +kernel

-- A memory frame alone would not distinguish these operand choices.
#guard decode [0x0f, 0x95, 0xc4] = some (.user ⟨.setcc .ne (.reg .rax true), 3⟩)
#guard decode [0x40, 0x0f, 0x95, 0xc4] = some (.user ⟨.setcc .ne (.reg .rsp), 4⟩)
#guard decode [0x4d, 0x0f, 0xbf, 0xc1] = some (.user ⟨.movx .sign .q .w .r8 (.reg .r9), 4⟩)
#guard decode [0x48, 0x6b, 0xc7, 0xfd] = some (.user ⟨.imulr .q .rax (.reg .rdi) (some (-3)), 4⟩)
#guard decode [0x48, 0xd3, 0xf8] = some (.user ⟨.shift .sar .q (.reg .rax) .cl, 3⟩)
#guard (decode [0x48, 0xd3, 0xf8, 1]).isNone
#guard (decode [0x48, 0xc1, 0xe0]).isNone

example : Certified 16 [[0x49, 0x89, 0xca], [0xb8, 7, 0, 0, 0], [15, 5]] :=
  certify (by decide +kernel)
example : Certified 8 [[0x4c, 0x8b, 0x44, 0x24, 8], [0x4c, 0x89, 0x44, 0x24, 16], [15, 5]] :=
  certify (by decide +kernel)
example : Certified 26 [[0x48, 0x83, 0xf8, 0xf0], [0x73, 1]] := certify (by decide +kernel)
example : Certified 32 [[0xc3]] := certify (by decide +kernel)
example : Certified 32 [[0xf3, 0xaa]] := certify (by decide +kernel)
example : Certified 32 [[0x66, 0xf3, 0xa5]] := certify (by decide +kernel)
example : Certified 32 [[0xf3, 0x66, 0xa5]] := certify (by decide +kernel)
example : Certified 32 [[0xf3, 0x48, 0xab]] := certify (by decide +kernel)
example : Certified 32 [[0xa4], [0xff, 0xca], [0x75, 0xfb]] := certify (by decide +kernel)
example : Certified 32 [[0x48, 0xab], [0x48, 0xff, 0xc9], [0x75, 0xf9]] :=
  certify (by decide +kernel)

-- Wrong boundaries, incomplete ModRM/SIB, unsupported prefix, wrong back
-- edge, and counter/pointer aliasing must not earn a certificate.
#guard (lift (layout 0 [[0xf3], [0xa4]])).isNone
#guard (lift (layout 0 [[0x0f, 5, 0xc3]])).isNone
#guard (lift (layout (2^64 - 1) [[0x0f, 5]])).isNone
#guard (decode [0x48, 0x8b, 0x44, 0x24]).isNone
#guard (decode [0x48, 0x8b, 0x04]).isNone
#guard (decode [0xf0, 0xa5]).isNone
#guard (summarize 32 [[0xa4], [0xff, 0xca], [0x75, 0xfc]]).isNone
#guard (summarize 32 [[0xa4], [0xff, 0xcf], [0x75, 0xfb]]).isNone

private def overlap (back : Bool) : Transfer.Plan :=
  ⟨.copy, .b, back, if back then 3 else 2, if back then 2 else 1, 0⟩

private def seed := (Mem.empty.write 1 11).write 2 22
#guard (Transfer.run 2 (overlap true) seed).read 3 == 22
#guard (Transfer.run 2 (overlap false) seed).read 3 == 11
#guard Transfer.writes 2 (overlap true) == [3, 2]
#guard Transfer.writes 0 (overlap true) == []

/- Optional artifact replay. The command in extract_asm_regions.py emits
only numeric literals into Lean. Re-elaborate that output to kernel-check
the reported candidates. ELF I/O and the runtime comparison are outside
the kernel. bound_elf states the exact remaining image premise. -/

private structure Region where
  name : String
  pc : Nat
  offset : Nat
  linked : Bool
  chunks : List (List Nat)
  deriving Lean.FromJson

private def address (pc : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 pc)

private def emit (pc : Nat) (bs : Chunks) : IO Unit := do
  let some f := summarize pc bs | return
  let operation : Transfer.Kind → String := fun k => if k == .copy then "copy" else "fill"
  let kind := match f with
    | .entry [] => "trap"
    | .entry ms => s!"shuffle({ms.length})+trap"
    | .repeated k sz _ => s!"rep-{operation k}-{sz.bytes}"
    | .counted l => s!"counted-{operation l.kind}-{l.size.bytes}"
    | .branch _ => "result-branch"
    | .ret => "return"
  IO.eprintln s!"  {address pc} {kind} {bs.flatten.length} bytes"
  IO.println s!"example : Certified {pc} {bs} := certify (by decide +kernel)"

private def scan (r : Region) (bs : Chunks) : IO Unit := do
  let code := layout r.pc bs
  let valid := code.filter fun s => (decode s.bytes).isSome
  let full := !code.isEmpty && (lift code).isSome
  let n := (valid.flatMap Slice.bytes).length
  IO.eprintln s!"{r.name} {address r.pc} decoded={n}/{bs.flatten.length} full={full}"
  if full then
    IO.println s!"example : Lifted (layout {r.pc} {bs}) := lifted (by decide +kernel)"
  let mut moves := []
  let mut tail := bs
  for s in code do
    let rest := tail.drop 1
    let op := decode s.bytes
    match op with
    | some .trap =>
      let pre := moves.reverse
      emit (s.pc - pre.flatten.length) (pre ++ [s.bytes])
      if rest.head? == some [0xc3] then
        emit (s.pc + s.bytes.length) (rest.take 1)
      else if let some (.user ⟨.bin .cmp .., _⟩) := rest.head?.bind decode then
        emit (s.pc + s.bytes.length) (rest.take 2)
    | some (.user ⟨.repstrop .., _⟩) => emit s.pc [s.bytes]
    | some (.user ⟨.strop .., _⟩) => emit s.pc (tail.take 3)
    | _ => pure ()
    moves := if (op.bind move?).isSome then s.bytes :: moves else []
    tail := rest

open Solver.Machine.Image in
def main (args : List String) : IO Unit := do
  let [image, manifest] := args | throw (IO.userError "expected IMAGE REGIONS.jsonl")
  let file ← IO.FS.readBinFile image
  unless le file 18 2 == some 62 do throw (IO.userError "expected x86-64")
  let linked := le file 16 2 != some 1
  let img := parse file false
  IO.println "import Solver.Binary\nopen Solver.Binary\nset_option maxRecDepth 8192"
  for line in ← IO.FS.lines manifest do
    let r : Region ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
    let bs := r.chunks.map (·.map UInt8.ofNat)
    let raw := bs.flatten
    unless r.linked == linked && !raw.isEmpty && bs.map (·.map UInt8.toNat) == r.chunks &&
        (file.extract r.offset (r.offset + raw.length)).data.toList == raw do
      throw (IO.userError s!"invalid file slice at {address r.pc}")
    if linked then
      let some im := img | throw (IO.userError "invalid load segments")
      for s in layout r.pc bs do
        unless window im (fun addr => (find im addr).any (·.exec)) s.pc s.bytes.length == some s.bytes do
          throw (IO.userError s!"invalid executable window at {address s.pc}")
    scan r bs
