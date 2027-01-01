import Solver.Binary.Forward
import Solver.Certificate.RipLea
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

section
open Solver.Certificate.RipLea

-- A backward reference from R9, and both limits of the signed disp32 field.
example : Verified [0x4c, 0x8d, 0x0d, 0xf8, 0xff, 0xff, 0xff] .r9 0x1000 0xfff :=
  verified (by decide +kernel)
example : Verified [0x48, 0x8d, 5, 0, 0, 0, 0x80] .rax 0x80000000 7 :=
  verified (by decide +kernel)
example : Verified [0x48, 0x8d, 5, 0xff, 0xff, 0xff, 0x7f] .rax 0 0x80000006 :=
  verified (by decide +kernel)

-- Fetch a relocated instruction and observe the result on the issuing CPU.
namespace Slide
open Solver.Core Solver.Machine.Arch.X86

def base : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def bytes : List UInt8 := [0x4c, 0x8d, 0x0d, 0xf8, 0xff, 0xff, 0xff]

def start : MachineState (platform base) :=
  let a : State := ⟨{ rip := 0x30 }, .user, fun _ => 0, fun _ => 0, 0, false, []⟩
  ⟨fun _ => ⟨a, (), fun _ => none, ()⟩, fun addr => bytes[addr.toNat - 0x30]?.getD 0,
    (), fun _ => (), (), (), ()⟩

example : ∃ t, (machine base (fromBytes [⟨0x30, bytes⟩])).step start .tau t ∧
    ((t.cpus 0).arch : State).isa.regs.get .r9 = 0x2f ∧
    ((t.cpus 0).arch : State).isa.rip = 0x37 ∧ t.memory = start.memory := by
  have ok : Verified bytes .r9 0x10 0xf := verified (by decide +kernel)
  have step := ok.step (p := base) (code := [⟨0x30, bytes⟩]) 0 start 0x20
    (.head _) (by decide +kernel) rfl rfl
  exact ⟨_, step, rfl, rfl, rfl⟩
end Slide

-- Reject zero extension, a different allocation, truncation and extra bytes.
example : check [0x48, 0x8d, 5, 0, 0, 0, 0x80] .rax 0 0x80000007 = false := by decide +kernel
example : check [0x4c, 0x8d, 0x0d, 0xf8, 0xff, 0xff, 0xff] .rcx 0x1000 0xfff = false :=
  by decide +kernel
example : check [0x48, 0x8d, 5, 0, 0, 0] .rax 0 7 = false := by decide +kernel
example : check [0x48, 0x8d, 5, 0, 0, 0, 0, 0x90] .rax 0 7 = false := by decide +kernel
end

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

open Transfer.Backward in
private def backward? (pc : Nat) (xs : Chunks) : Option Nat := do
  let [_, rep, _] := xs | none
  guard (decide (lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) (ops rep.length))))
  return rep.length

example : backward? 16 [[0xfd], [0xf3, 0xa4], [0xfc]] = some 2 := by decide +kernel
example : backward? 16 [[0xfd], [0xf3, 0x40, 0xa4], [0xfc]] = some 3 := by decide +kernel
#guard (backward? 16 [[0xfd], [0xf3, 0xa4], [0x90]]).isNone
#guard (backward? 16 [[0xfc], [0xf3, 0xa4], [0xfc]]).isNone
#guard (backward? 16 [[0xfd], [0xf3, 0xa5], [0xfc]]).isNone
#guard (backward? 16 [[0xfd], [0xf3, 0xaa], [0xfc]]).isNone
#guard (backward? 16 [[0xfd, 0xf3], [0xa4], [0xfc]]).isNone
#guard (backward? (2^64 - 3) [[0xfd], [0xf3, 0xa4], [0xfc]]).isNone

open Transfer.GuardedCopy in
private def guardedCopy? (pc : Nat) (xs : Chunks) : Option (Val × Nat × Nat) := do
  let some (.user ⟨.jcc .ae disp, jumpLen⟩) := xs[3]?.bind decode | none
  let rep ← xs[8]?
  let expected := chain (BitVec.ofNat 64 pc) (ops disp jumpLen rep.length)
  guard (decide (lift (layout pc xs) = some expected))
  return (disp, jumpLen, rep.length)

-- The branch may use either displacement width. The backward path must
-- derive the pointers from the right inputs and return the original RDI.
private def guardedCode : Chunks :=
  [[0x48, 0x89, 0xf8], [0x48, 0x29, 0xf0], [0x48, 0x39, 0xd0], [0x73, 0x20],
   [0x48, 0x89, 0xd1], [0x48, 0x8d, 0x7c, 0x17, 0xff], [0x48, 0x8d, 0x74, 0x16, 0xff],
   [0xfd], [0xf3, 0xa4], [0xfc], [0x48, 0x8d, 0x47, 1], [0xc3]]

example : guardedCopy? 16 guardedCode = some (32, 2, 2) := by decide +kernel
example : guardedCopy? 16 (guardedCode.set 3 [15, 0x83, 0xff, 0xff, 0xff, 0xff]) =
    some (-1, 6, 2) := by decide +kernel
#guard (guardedCopy? 16 (guardedCode.set 2 [0x48, 0x39, 0xc2])).isNone
#guard (guardedCopy? 16 (guardedCode.set 3 [0x77, 0x20])).isNone
#guard (guardedCopy? 16 (guardedCode.set 4 [0x48, 0x89, 0xc1])).isNone
#guard (guardedCopy? 16 (guardedCode.set 5 [0x48, 0x8d, 0x7c, 0x17, 0])).isNone
#guard (guardedCopy? 16 (guardedCode.set 9 [0x90])).isNone
#guard (guardedCopy? 16 (guardedCode.set 10 [0x48, 0x8d, 0x46, 1])).isNone
#guard (guardedCopy? 16 (guardedCode.take 11)).isNone
#guard (guardedCopy? (2^64 - 32) guardedCode).isNone

namespace GuardedExample
open Solver.Machine.Arch.X86 Transfer.GuardedCopy

-- The destination starts one byte into the source. The return slot can
-- abut the destination, but even its last byte must stay outside it.
private def start (sp : Val) : State :=
  ⟨{ regs := {rdi := 10, rsi := 9, rdx := 2, rsp := sp} },
    .user, fun _ => 0, fun _ => 0, 0, false, []⟩

example : Inputs (start 2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro j hj
  left
  change ((2 : Val) + BitVec.ofNat 64 j).toNat < 10
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

example : ¬ Inputs (start 3) := by
  intro h
  exact (by decide +kernel : ¬ ((10 : Nat) < 10 ∨ 10 + 2 ≤ 10)) (h.slot 7 (by decide))
end GuardedExample

namespace Fixture
open Solver.Machine.Image Solver.Binary.Artifact

-- ELF64 ET_DYN, one RX PT_LOAD at file offset 120 and link address 4096.
private def file (second : Nat) : File :=
  let elf := 0x00010102464c457f + (3 <<< 128) + (62 <<< 144) + (1 <<< 160) +
    (4096 <<< 192) + (64 <<< 256) + (64 <<< 416) + (56 <<< 432) + (1 <<< 448)
  let ph := 1 + (5 <<< 32) + (120 <<< 64) + (4096 <<< 128) +
    (6 <<< 256) + (6 <<< 320) + (1 <<< 384)
  ⟨126, .leaf (elf + (ph <<< 512) + (0x90 <<< 960) + (second <<< 968) + (0xfca4f3fd <<< 976))⟩

private def text : Mapping := ⟨120, 6, 4096, 6, false⟩
private def img : Image := ⟨4096, [text.segment (file 0xc3)]⟩

private theorem parsed : parse (file 0xc3).bytes false = some img := by
  unfold img
  apply File.parsed (off := 64) (stride := 56) (count := 1)
  · decide +kernel
  · simp only [headers, header, File.le_eq, File.length] <;> rfl
  · simp only [check, List.all_cons, List.all_nil, text, Mapping.segment, File.segment_size]
    decide +kernel

example : Linked (file 0xc3) 4096 2 [[0x90], [0xc3]] :=
  linked (r := text) parsed (by decide +kernel) (.head _) (by decide +kernel)
    (by decide +kernel) (Control.closed (by decide +kernel))

example : (file 0xcc).slice 120 2 ≠ [0x90, 0xc3] := by decide +kernel
example : (file 0xc3).slice 119 2 ≠ [0x90, 0xc3] := by decide +kernel
example : ¬({text with len := 7}).ok (file 0xc3) := by decide +kernel

example : LinkedDirection (file 0xc3) 4096 2 [[0x90], [0xc3]] :=
  linkedDirection (r := text) parsed (by decide +kernel) (.head _) (by decide +kernel)
    (by decide +kernel) (Direction.closed (by decide +kernel))

example : Transfer.Backward.Linked (file 0xc3) 4098 2 [[0xfd], [0xf3, 0xa4], [0xfc]] :=
  Transfer.Backward.linked (r := text) parsed (by decide +kernel) (.head _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Fixture

/- Optional artifact replay. The command in extract_asm_regions.py emits
numeric literals for kernel replay. --whole checks control flow and --direction
checks the direction flag. Both modes include the complete
file, program headers, exact instruction windows and optional symbol slots.
--backward checks descending copy fragments and guarded paths through RET
against the complete file. --forward checks REP and counted transfers under
a clear DF premise. The default checks fragments with file binding at runtime. -/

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

-- Emit the operation and width as part of the proposition. The kernel
-- rechecks the full slice sequence, including the counted back edge.
private def forward (pc : Nat) (bs : Chunks) (exec : Array (Nat × Nat))
    (seen : Std.HashSet Nat) : IO (Std.HashSet Nat) := do
  let mut sites := seen
  let mut tail := bs
  for s in layout pc bs do
    let here := tail
    tail := tail.drop 1
    if sites.contains s.pc then continue
    let xs ← match decode s.bytes with
      | some (.user ⟨.repstrop .., _⟩) => pure [s.bytes]
      | some (.user ⟨.strop .., _⟩) => pure (here.take 3)
      | _ => continue
    let some f := summarize s.pc xs | continue
    let term ← match f with
      | .repeated k sz len => pure s!"(.repeated {repr k} {repr sz} {len})"
      | .counted l =>
        pure (s!"(.counted ⟨{repr l.kind}, {repr l.size}, {repr l.counter}, " ++
          s!"{repr l.width}, {l.bodyLen}, {l.decLen}, {l.jumpLen}⟩)")
      | _ => continue
    let some (base, _) := exec.find? (fun (a,b) => a ≤ s.pc && s.pc + xs.flatten.length ≤ b)
      | throw (IO.userError "missing executable segment")
    IO.eprintln s!"candidate {address s.pc} {term}"
    IO.println s!"theorem site{s.pc} : Transfer.Forward.Linked binary {s.pc} {xs} {term} :="
    IO.println s!"  Transfer.Forward.linked parsed valid{base} mem{base} (by decide +kernel)"
    IO.println "    (by decide +kernel) (Transfer.Forward.verified (by rfl) rfl)"
    IO.println s!"run_cmd unless Klean.constantOk (← Lean.getEnv) ``site{s.pc} do throwError \"axiom audit failed\""
    sites := sites.insert s.pc
  return sites

private def emitCopy (exec : Array (Nat × Nat)) (r : Region) (pc : Nat) (xs : Chunks)
    (label name family args : String) : IO Unit := do
  let size := xs.flatten.length
  let some (base, _) := exec.find? (fun (a,b) => a ≤ pc && pc + size ≤ b)
    | throw (IO.userError "missing executable segment")
  IO.eprintln s!"{label} {address pc} {size} bytes {r.name}"
  IO.println s!"theorem {name}{pc} : Transfer.{family}.Linked binary {pc} {args} :="
  IO.println s!"  Transfer.{family}.linked parsed valid{base} mem{base}"
  IO.println "    (by decide +kernel) (by decide +kernel) (by decide +kernel)"
  IO.println s!"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name}{pc} do throwError \"axiom audit failed\""

def main (args : List String) : IO Unit := do
  let direction := args.head? == some "--direction"
  let backward := args.head? == some "--backward"
  let transfers := args.head? == some "--forward"
  let bindFile := transfers || backward || direction || args.head? == some "--whole"
  let accept := if direction then Direction.accept else Control.accept
  let [image, manifest] := (if bindFile then args.drop 1 else args)
    | throw (IO.userError "expected [--whole | --direction | --backward | --forward] IMAGE REGIONS.jsonl")
  let file ← IO.FS.readBinFile image
  unless le file 18 2 == some 62 do throw (IO.userError "expected x86-64")
  let linked := le file 16 2 != some 1
  if bindFile then
    unless [some 2, some 3].contains (le file 16 2) do
      throw (IO.userError "expected linked ELF64 executable or shared object")
  let img := parse file false
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut copies : Std.HashSet Nat := {}
  let mut returns : Std.HashSet Nat := {}
  let mut count := 0
  if bindFile then IO.println "import Solver.AxiomGate"
  IO.println (if transfers then "import Solver.Binary.Forward" else "import Solver.Binary")
  IO.println "open Solver.Binary\nset_option maxRecDepth 8192"
  let exec ← if bindFile then do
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
      if bindFile then
        unless size == raw.length && r.pc < 2^64 &&
            Solver.Isa.Jit.Elf.backed im (BitVec.ofNat 64 r.pc) size &&
            !seen.contains (r.pc, size) do
          throw (IO.userError s!"invalid or duplicate extent at {address r.pc}")
        seen := seen.insert (r.pc, size)
      for s in layout r.pc bs do
        unless window im (fun addr => (find im addr).any (·.exec)) s.pc s.bytes.length == some s.bytes do
          throw (IO.userError s!"invalid executable window at {address s.pc}")
    if transfers then
      copies ← forward r.pc bs exec copies
    else if backward then
      let mut tail := bs
      let mut pos := r.pc
      for chunk in bs do
        let pc := pos
        let rest := tail
        tail := tail.drop 1
        pos := pos + chunk.length
        match decode chunk with
        | some (.user ⟨.mov .q (.reg .rax false) (.reg .rdi false), _⟩) =>
          let xs := rest.take 12
          let some (disp, jumpLen, repLen) := guardedCopy? pc xs | continue
          if returns.contains pc then continue
          returns := returns.insert pc
          emitCopy exec r pc xs "guarded copy through return" "guarded" "GuardedCopy"
            s!"{xs} {disp.toNat} {jumpLen} {repLen}"
        | some (.user ⟨.flagop .std, _⟩) =>
          let xs := rest.take 3
          let some len := backward? pc xs | continue
          if copies.contains pc then continue
          copies := copies.insert pc
          emitCopy exec r pc xs "backward copy" "copy" "Backward" s!"{len} {xs}"
        | _ => continue
    else if bindFile then
      if accept r.pc size bs then
        IO.eprintln s!"candidate {address r.pc} {size} {r.name}"
        let some (base, _) := exec.find? (fun (a,b) => a ≤ r.pc && r.pc + size ≤ b)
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
        count := count + 1
    else
      scan r bs
  if transfers then
    IO.eprintln s!"regions={seen.size} proposedForward={copies.size}"
  else if backward then
    IO.eprintln s!"regions={seen.size} proposedCopies={copies.size} proposedReturns={returns.size}"
  else if bindFile then
    IO.eprintln s!"ranges={seen.size} proposed={count} open={seen.size - count}"
