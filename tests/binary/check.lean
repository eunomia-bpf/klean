import Solver.Binary
import Lean.Data.Json

open Solver.Binary X86

-- SIMD mandatory prefixes select an operation and precision. Integer
-- register width for conversions remains independent of the XMM format.
example : decode [0xf2, 0x4d, 0x0f, 0x2a, 0xca] = some (.user
    ⟨.vcvtsi2 true true .x9 .r10, 5⟩) := by decide +kernel
example : decode [0xf3, 0x0f, 0x11, 0xca] = some (.user
    ⟨.vmovs .d .x2 .x1, 4⟩) := by decide +kernel
example : decode [0xf2, 0x0f, 0x59, 0x44, 0x88, 0xfc] = some (.user
    ⟨.varithm .mul .q .x0 {base := some .rax, index := some .rcx, scale := .s4, disp := -4}, 6⟩) :=
  by decide +kernel
example : decode [0x66, 0x45, 0x0f, 0x7f, 0x08] = some (.user
    ⟨.vstore .dqa {base := some .r8} .x9, 5⟩) := by decide +kernel
example : decode [0x66, 0x0f, 0x57, 0xc0] = some (.user
    ⟨.vbin .xorpd .x0 .x0, 4⟩) := by decide +kernel
example : decode [0xf3, 0x0f, 0x28, 0xc0] = none := by decide +kernel
example : decode [0xf2, 0xf3, 0x0f, 0x10, 0xc0] = none := by decide +kernel
example : decode [0xf2, 0x0f, 0x59, 0x44, 0x88] = none := by decide +kernel
example : decode [0x0f, 0x57, 0xc0, 0xc3] = none := by decide +kernel

-- One-source and two-source shuffles use the same addressing fields.
example : decode [0x66, 0x45, 0x0f, 0x70, 0xca, 0x93] = some (.user
    ⟨.vshuf .d .x9 .x10 0x93, 6⟩) := by decide +kernel
example : decode [0xf2, 0x0f, 0x70, 0xc1, 0x1b] = some (.user
    ⟨.vshuf .lw .x0 .x1 0x1b, 5⟩) := by decide +kernel
example : decode [0xf3, 0x0f, 0x70, 0x44, 0x88, 0xfc, 0x1b] = some (.user
    ⟨.vshufm .hw .x0 {base := some .rax, index := some .rcx, scale := .s4, disp := -4} 0x1b, 7⟩) :=
  by decide +kernel
example : decode [0x0f, 0xc6, 0xca, 0x41] = some (.user
    ⟨.vshufp .ps .x1 .x2 0x41, 4⟩) := by decide +kernel
example : decode [0x66, 0x0f, 0xc6, 0x05, 0xfc, 0xff, 0xff, 0xff, 0xfe] = some (.user
    ⟨.vshufpm .pd .x0 {ripRel := true, disp := -4} 0xfe, 9⟩) := by decide +kernel
example : decode [0x66, 0x0f, 0x6d, 0xd1] = some (.user
    ⟨.vbin .unpckhq .x2 .x1, 4⟩) := by decide +kernel
example : decode [0x0f, 0x14, 0x18] = some (.user
    ⟨.vbinm .unpcklps .x3 {base := some .rax}, 3⟩) := by decide +kernel
example : decode [0x66, 0x0f, 0x38, 0, 0xc1] = some (.user
    ⟨.vshufb .x0 .x1, 5⟩) := by decide +kernel
example : decode [0x66, 0x41, 0x0f, 0x38, 0, 0x11] = some (.user
    ⟨.vshufbm .x2 {base := some .r9}, 6⟩) := by decide +kernel
example : decode [0x0f, 0x38, 0, 0xc1] = none := by decide +kernel
example : decode [0x66, 0x0f, 0x38, 1, 0xc1] = none := by decide +kernel
example : decode [0x66, 0x0f, 0x38, 0, 0xc1, 0] = none := by decide +kernel
example : decode [0x0f, 0x70, 0xc0, 0x01] = none := by decide +kernel
example : decode [0x0f, 0x62, 0xc0] = none := by decide +kernel
example : decode [0xf2, 0x0f, 0xc6, 0xc0, 0x01] = none := by decide +kernel
example : decode [0xf3, 0x0f, 0x14, 0xc0] = none := by decide +kernel
example : decode [0x66, 0x0f, 0x70, 0x44, 0x88, 0xfc] = none := by decide +kernel
example : decode [0x0f, 0xc6, 0xc0, 0x01, 0xc3] = none := by decide +kernel

private def permute : Chunks :=
  [[0x0f, 0xc6, 0xc1, 0x13], [0x66, 0x0f, 0x70, 0x04, 0x24, 0xe4], [0x0f, 0x14, 0xd1], [0xc3]]
example : Control.Closed 16 14 permute := Control.closed (by decide +kernel)
example : Direction.Closed 16 14 permute := Direction.closed (by decide +kernel)
example : Control.accept 16 16 ([0x74, 3] :: permute) = false := by decide +kernel
example : Control.Closed (2^64 - 14) 14 permute := Control.closed (by decide +kernel)
example : Control.Range.cut ⟨0, 2^64, [(2^64-1, .trap)]⟩ (-1) = true := by decide +kernel

-- RET ends the leaf. The following bytes only supply fetch lookahead.
private def lookahead : List UInt8 := List.replicate 14 0xcc
example : Refinement.Aligned [[0x48, 0x83, 0xc0, 0xff], [0xc3]] lookahead :=
  Refinement.aligned (by decide +kernel)
example : Refinement.agrees lookahead [[0x48, 0x83, 0xc0], [0xff, 0xc3]] = false :=
  by decide +kernel
example : Refinement.agrees lookahead [[0xc3], [0xc3]] = false := by decide +kernel
example : Refinement.agrees [] [[0xc3]] = false := by decide +kernel

-- DF can be set across REP restarts, never across an exit or system entry.
example : Direction.Closed 16 5
    [[0xfd], [0xf3, 0xa4], [0xfc], [0xc3]] :=
  Direction.closed (by decide +kernel)
example : Direction.Closed 32 7 [[0xfd], [0xf3, 0x48, 0xab], [0xfc], [15, 5]] :=
  Direction.closed (by decide +kernel)
example : Direction.Closed 16 6 [[0xf2, 0x0f, 0x58, 0xc1], [0xff, 0xd0]] :=
  Direction.closed (by decide +kernel)
example : Direction.accept 16 5 [[0xfd], [0xf3, 0xa4], [0x90], [0xc3]] = false := by decide +kernel
example : Direction.accept 16 3 [[0xfd], [0xf3, 0xa4]] = false := by decide +kernel
example : Direction.accept 16 3 [[0xfd], [15, 5]] = false := by decide +kernel
example : Direction.accept 16 3 [[0xfd], [0xff, 0xe0]] = false := by decide +kernel
example : Direction.accept 16 2 [[0xfc], [0xc3], [0xfd]] = false := by decide +kernel

-- Width, REX extensions, SIB, RIP-relative and signed fields.
example : decode [0x4f, 0x8b, 0x54, 0xac, 0xf8] = some (.user
    ⟨.mov .q (.reg .r10) (.mem {base := some .r12, index := some .r13, scale := .s4, disp := -8}), 5⟩) := by decide +kernel
example : decode [0x8b, 0x05, 0xfc, 0xff, 0xff, 0xff] = some (.user
    ⟨.mov .d (.reg .rax) (.mem {ripRel := true, disp := -4}), 6⟩) := by decide +kernel
example : decode [0x88, 0xe0] = some (.user ⟨.mov .b (.reg .rax) (.reg .rax true), 2⟩) :=
  by decide +kernel
example : decode [0x40, 0x88, 0xe0] = some (.user ⟨.mov .b (.reg .rax) (.reg .rsp), 3⟩) :=
  by decide +kernel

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

example : Control.Closed 32 9 [[0xf2, 0x0f, 0x58, 0xc1], [0x0f, 0x57, 0xc0], [0x90], [0xc3]] :=
  Control.closed (by decide +kernel)
example : Control.accept 32 4 [[0xf2, 0x0f, 0x58, 0xc1]] = false := by decide +kernel

-- Both successors must be valid. A displacement into an immediate,
-- an unsupported suffix after RET, or an indirect call breaks closure.
example : Control.Closed 32 8 [[0x74, 5], [0xb8, 1, 2, 3, 4], [0xc3]] :=
  Control.closed (by decide +kernel)
example : Control.Closed 32 5 [[0xf3, 0xa4], [0x75, 0xfc], [0xc3]] :=
  Control.closed (by decide +kernel)
example : Control.Closed 32 4 [[0x90], [0x0f, 5], [0xc3]] :=
  Control.closed (by decide +kernel)
example : Control.accept 32 8 [[0x74, 4], [0xb8, 1, 2, 3, 4], [0xc3]] = false := by decide +kernel
example : Control.accept 32 2 [[0xc3], [0x0f]] = false := by decide +kernel
example : Control.accept 32 3 [[0xff, 0xd0], [0xc3]] = false := by decide +kernel
example : Control.accept 32 2 [[0x75, 0xfe]] = false := by decide +kernel
example : Control.accept 32 1 [[0xc3], [0xc3]] = false := by decide +kernel
example : Control.accept (2^64-1) 2 [[0x90], [0xc3]] = false := by decide +kernel
example : decode [0x48, 0x63, 0xc6] = some (.user
    ⟨.movx .sign .q .d .rax (.reg .rsi), 3⟩) := by decide +kernel
example : decode [0x0f, 0x94, 0xc4] = some (.user
    ⟨.setcc .e (.reg .rax true), 3⟩) := by decide +kernel
example : decode [0x48, 0xd3, 0xf8] = some (.user
    ⟨.shift .sar .q (.reg .rax) .cl, 3⟩) := by decide +kernel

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

namespace Fixture
open Solver.Machine.Image Solver.Binary.Artifact

-- ELF64 ET_DYN, one RX PT_LOAD at file offset 120 and link address 4096.
private def file (last : Nat) : File :=
  let elf := 0x00010102464c457f + (3 <<< 128) + (62 <<< 144) + (1 <<< 160) +
    (4096 <<< 192) + (64 <<< 256) + (64 <<< 416) + (56 <<< 432) + (1 <<< 448)
  let ph := 1 + (5 <<< 32) + (120 <<< 64) + (4096 <<< 128) +
    (2 <<< 256) + (2 <<< 320) + (1 <<< 384)
  ⟨122, .leaf (elf + (ph <<< 512) + (0x90 <<< 960) + (last <<< 968))⟩

private def text : Mapping := ⟨120, 2, 4096, 2, false⟩
private def img : Image := ⟨4096, [text.segment (file 0xc3)]⟩

private theorem parsed : parse (file 0xc3).bytes false = some img := by
  unfold img
  apply File.parsed (off := 64) (stride := 56) (count := 1)
  · decide +kernel
  · simp only [headers, header, File.le_eq, File.length] <;> rfl
  · simp only [check, List.all_cons, List.all_nil, text, Mapping.segment, File.segment_size] <;> rfl

example : Linked (file 0xc3) 4096 2 [[0x90], [0xc3]] :=
  linked (r := text) parsed (by decide +kernel) (.head _) (by decide +kernel)
    (by decide +kernel) (Control.closed (by decide +kernel))

example : (file 0xcc).slice 120 2 ≠ [0x90, 0xc3] := by decide +kernel
example : (file 0xc3).slice 119 2 ≠ [0x90, 0xc3] := by decide +kernel
example : ¬({text with len := 3}).ok (file 0xc3) := by decide +kernel

example : LinkedDirection (file 0xc3) 4096 2 [[0x90], [0xc3]] :=
  linkedDirection (r := text) parsed (by decide +kernel) (.head _) (by decide +kernel)
    (by decide +kernel) (Direction.closed (by decide +kernel))

end Fixture

/- Optional artifact replay. The command in extract_asm_regions.py emits
numeric literals for kernel replay. --whole checks control flow and --direction
checks the direction flag. Both modes include the complete
file, program headers, exact instruction windows and optional symbol slots.
The default mode only checks fragments, with file binding at runtime. -/

private structure Region where
  name : String
  pc : Nat
  size : Option Nat
  symbol : Option (Nat × Nat)
  offset : Nat
  linked : Bool
  chunks : List (List Nat)
  deriving Lean.FromJson

private def address (pc : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 pc)

-- Report obligations independently. A fully decoded range can still need
-- indirect targets, and a local control receipt does not execute a handler.
private def inventory (pc : Nat) (bs : Chunks) : IO Unit := do
  for s in layout pc bs do
    let kind := match lift [s] with
      | none => some "unsupported"
      | some [(_, .trap)] => some "syscall-enablement-and-handler"
      | some [(_, .user ⟨.call (.indirect _), _⟩)]
      | some [(_, .user ⟨.jmp (.indirect _), _⟩)] => some "indirect-target"
      | _ => none
    if let some debt := kind then
      IO.eprintln s!"obligation {address pc} {address s.pc} {debt} {s.bytes}"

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

open Solver.Machine.Image

-- The literal is balanced so one instruction fetch reduces only a
-- logarithmic path, even for multi-megabyte files.
private def tree (file : ByteArray) (start len : Nat) : String :=
  if len ≤ 1024 then Id.run do
    let mut bits := 0
    for j in [:len] do
      bits := bits * 256 + file[start + len - 1 - j]!.toNat
    return s!"(.leaf {bits})"
  else
    let n := len / 2
    s!"(.node {n} {tree file start n} {tree file (start+n) (len-n)})"
termination_by len

private def emitFile (file : ByteArray) (img : Image) : IO (Array (Nat × Nat)) := do
  let some off := le file 32 8 | throw (IO.userError "missing program table")
  let some stride := le file 54 2 | throw (IO.userError "missing program stride")
  let some count := le file 56 2 | throw (IO.userError "missing program count")
  IO.println "open Solver.Machine.Image Solver.Binary.Artifact"
  IO.println "noncomputable section"
  IO.println "set_option maxHeartbeats 4000000"
  IO.println s!"def binary : File := ⟨{file.size}, {tree file 0 file.size}⟩"
  let mut segments := #[]
  let mut exec := #[]
  for i in [:count] do
    let pos := off + i * stride
    let some (some seg) := header file false pos | continue
    let some start := le file (pos + 8) 8 | throw (IO.userError "missing segment offset")
    let fields := s!"{start} {seg.data.size} {seg.base} {seg.size} {seg.write}"
    segments := segments.push s!"binary.segment {fields} {seg.exec}"
    if seg.exec then exec := exec.push (seg.base, seg.base + seg.data.size, fields)
  IO.println s!"def segments : List Segment := [{String.intercalate ", " segments.toList}]"
  IO.println s!"theorem parsed : parse binary.bytes false = some ⟨{img.entry}, segments⟩ := by"
  IO.println s!"  apply File.parsed (off := {off}) (stride := {stride}) (count := {count})"
  IO.println "  · decide +kernel"
  IO.println "  · simp only [headers, header, File.le_eq, File.length] <;> rfl"
  IO.println "  · simp only [check, segments, List.all_cons, List.all_nil, File.segment_size] <;> decide +kernel"
  for (base, _, fields) in exec do
    IO.println s!"def text{base} : Mapping := ⟨{fields.replace " " ", "}⟩"
    IO.println s!"theorem valid{base} : (text{base}).ok binary := by decide +kernel"
    IO.println s!"theorem mem{base} : (text{base}).segment binary ∈ segments := by"
    IO.println s!"  simp [segments, text{base}, Mapping.segment]"
  return exec.map fun (base, last, _) => (base, last)

def main (args : List String) : IO Unit := do
  let direction := args.head? == some "--direction"
  let whole := direction || args.head? == some "--whole"
  let accept := if direction then Direction.accept else Control.accept
  let [image, manifest] := (if whole then args.drop 1 else args)
    | throw (IO.userError "expected [--whole | --direction] IMAGE REGIONS.jsonl")
  let file ← IO.FS.readBinFile image
  unless le file 18 2 == some 62 do throw (IO.userError "expected x86-64")
  let linked := le file 16 2 != some 1
  if whole then
    unless [some 2, some 3].contains (le file 16 2) do
      throw (IO.userError "expected linked ELF64 executable or shared object")
  let img := parse file false
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut count := 0
  if whole then IO.println "import Solver.AxiomGate"
  IO.println "import Solver.Binary\nopen Solver.Binary\nset_option maxRecDepth 8192"
  let exec ← if whole then do
               let some im := img | throw (IO.userError "invalid load map")
               emitFile file im
             else pure #[]
  for line in ← IO.FS.lines manifest do
    let r : Region ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
    let bs := r.chunks.map (·.map UInt8.ofNat)
    let raw := bs.flatten
    let size := r.size.getD 0
    unless r.linked == linked && !raw.isEmpty && bs.map (·.map UInt8.toNat) == r.chunks &&
        (file.extract r.offset (r.offset + raw.length)).data.toList == raw do
      throw (IO.userError s!"invalid file slice at {address r.pc}")
    if linked then
      let some im := img | throw (IO.userError "invalid load segments")
      if whole then
        unless size == raw.length && r.pc < 2^64 &&
            Solver.Isa.Jit.Elf.backed im (BitVec.ofNat 64 r.pc) size &&
            !seen.contains (r.pc, size) do
          throw (IO.userError s!"invalid or duplicate extent at {address r.pc}")
        seen := seen.insert (r.pc, size)
      for s in layout r.pc bs do
        unless window im (fun addr => (find im addr).any (·.exec)) s.pc s.bytes.length == some s.bytes do
          throw (IO.userError s!"invalid executable window at {address s.pc}")
    if whole then
      if !direction then inventory r.pc bs
      if accept r.pc size bs then
        IO.eprintln s!"candidate {address r.pc} {size} {r.name}"
        let some (base, stop) := exec.find? (fun (a,b) => a ≤ r.pc && r.pc + size ≤ b)
          | throw (IO.userError "missing executable segment")
        let (property, proof, close) := if direction then
          ("LinkedDirection", "linkedDirection", "Direction.closed")
        else ("Linked", "linked", "Control.closed")
        let goal := s!"{property} binary {r.pc} {size} {bs}"
        if let some (table, slot) := r.symbol then
          IO.println s!"theorem range{count} : binary.function {table} {slot} {r.pc} {size} = true ∧ {goal} :="
          IO.println "  And.intro (by decide +kernel) <|"
        else
          IO.println s!"theorem range{count} : {goal} :="
        IO.println s!"    {proof} parsed valid{base} mem{base} (by decide +kernel) (by decide +kernel)"
        IO.println s!"      ({close} (by decide +kernel))"
        IO.println s!"run_cmd unless Klean.constantOk (← Lean.getEnv) ``range{count} do throwError \"axiom audit failed\""
        if !direction && r.pc + size + 14 ≤ stop then
          let extra := (file.extract (r.offset + size) (r.offset + size + 14)).data.toList
          if Solver.Certificate.LinkedLeaf.check r.pc (raw ++ extra) bs.length then
            unless Refinement.agrees extra bs do
              throw (IO.userError s!"inconsistent leaf partition at {address r.pc}")
            let ref := if r.symbol.isSome then s!"range{count}.2" else s!"range{count}"
            IO.println s!"theorem leaf{count} : Refinement.Leaf binary {r.pc} {size} {bs} {extra} :="
            IO.println s!"  Refinement.leaf {ref} parsed valid{base} mem{base} (by decide +kernel)"
            IO.println "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)"
            IO.println s!"run_cmd unless Klean.constantOk (← Lean.getEnv) ``leaf{count} do throwError \"axiom audit failed\""
        count := count + 1
    else
      scan r bs
  if whole then
    IO.eprintln s!"ranges={seen.size} proposed={count} open={seen.size - count}"
