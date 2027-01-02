import Solver.Certificate.CutpointTV

/-! Index-based LLVM reduction against a pointer walk. The companion test
checks both definitions against fresh compiler output and installs the
whole function from the linked file. -/
open Klean.Llvm Solver.Certificate.LinkedValue Solver.Certificate.Translation
open Solver.Certificate.Translation.Symbolic Solver.Certificate.CutpointTV
namespace Reduction
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def indexLoop : Fn where
  name := "sum"
  params := [("0", .ptr), ("1", .i 64)]
  ret := .i 64
  blocks := [
    ⟨"entry", [⟨some "3", .icmp .eq 64 (.reg "1") (.int 64 0)⟩], .cbr (.reg "3") "4" "6"⟩,
    ⟨"4", [⟨some "5", .phi (.i 64) [(.int 64 0, "entry"), (.reg "11", "6")]⟩],
      .ret (some (.reg "5"))⟩,
    ⟨"6", [
      ⟨some "7", .phi (.i 64) [(.reg "12", "6"), (.int 64 0, "entry")]⟩,
      ⟨some "8", .phi (.i 64) [(.reg "11", "6"), (.int 64 0, "entry")]⟩,
      ⟨some "9", .gep (.i 64) (.reg "0") [⟨.i 64, .reg "7"⟩]⟩,
      ⟨some "10", .load (.i 64) (.reg "9") 0⟩,
      ⟨some "11", .binop .add {} 64 (.reg "10") (.reg "8")⟩,
      ⟨some "12", .binop .add { nuw := true } 64 (.reg "7") (.int 64 1)⟩,
      ⟨some "13", .icmp .eq 64 (.reg "12") (.reg "1")⟩], .cbr (.reg "13") "4" "6"⟩]

def code : Chunks :=
  [[49,192], [72,133,246], [116,21], [102,15,31,132,0,0,0,0,0],
   [72,3,7], [72,131,199,8], [72,255,206], [117,244], [195]]

def graph : Solver.Binary.Graph := [
  (0x401000, .user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
  (0x401002, .user ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩),
  (0x401005, .user ⟨.jcc .e 21, 2⟩),
  (0x401007, .user ⟨.nop (some (.mem { base := some .rax, index := some .rax })), 9⟩),
  (0x401010, .user ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi }), 3⟩),
  (0x401013, .user ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩),
  (0x401017, .user ⟨.un .dec .q (.reg .rsi), 3⟩),
  (0x40101a, .user ⟨.jcc .ne 0xfffffffffffffff4, 2⟩),
  (0x40101c, .user ⟨.ret, 1⟩)]

theorem decoded : Solver.Binary.lift (Solver.Binary.layout 0x401000 code) = some graph := by
  decide +kernel

def old (r : Rt) (n : String) := ((r.get n).bind Scalar.concrete).getD 0
def remaining (a : X86.Cpu) := (a.regs.get .rsi).toNat

/-- At a backedge, rdi = base + 8*i, rsi = len - i, rax = sum.
The guard discharges the unsigned no-wrap flag on the index increment. -/
def plan : Plan where
  pc := 0x401010
  header := indexLoop.blocks[2]!
  latch := "6"
  countdown := some remaining
  guard a r := decide (0 < remaining a) && decide (old r "12" + remaining a < 2^64)
  regs a r :=
    let i := old r "12"
    [("13", .word (old r "13")), ("12", .word i), ("11", .word (a.regs.get .rax).toNat),
     ("10", .word (old r "10")), ("9", .word (old r "9")), ("8", .word (old r "8")),
     ("7", .word (old r "7")), ("3", .word (old r "3")),
     ("0", .word (Load.external (a.regs.get .rdi - BitVec.ofNat 64 i * 8))),
     ("1", .word (i + remaining a))]

theorem establish : Entry indexLoop 0x401000 graph plan := by
  intro a
  tv_reduce
  all_goals cutpoint_arith

theorem preserve : Back indexLoop graph plan := by
  intro a r
  tv_reduce
  all_goals cutpoint_arith

theorem linked {file} (link : Installed file indexLoop 0x401000 code) :
    Universal file indexLoop 0x401000 code false (some remaining) :=
  validate (p := plan) link decoded establish preserve

/-- All byte arrays, base addresses and machine-word lengths, including zero.
The countdown excludes a divergent prefix. The return includes the fetched
RET and the complete shared-load SSA execution. -/
def AllArrays (file : Solver.Binary.Artifact.File) : Prop :=
    ∃ img, Solver.Machine.Image.parse file.bytes false = some img ∧
    ∀ (arr : X86.Mem) (len base : X86.Val) (cpu : X86.Cpu),
    let a := { start cpu 0x401000 with
      mem := arr, regs := (cpu.regs.set .rdi base).set .rsi len }
    X86.canonical (Modular.dst a) = true →
    ∃ x, Effect.enter indexLoop [Load.external base, len.toNat] { mem := Mem.empty } = some x ∧
      ∀ before, ∃ b y nb ns, Path (Solver.Machine.Image.load img before) a x b y nb ns ∧
        Post a 64 b y ∧ Refines (Solver.Machine.Image.load img before) a x 64

theorem reduction {file} (link : Installed file indexLoop 0x401000 code) : AllArrays file := by
  obtain ⟨_, img, parsed, run⟩ := linked link
  refine ⟨img, parsed, fun arr len base cpu => ?_⟩
  intro a canon
  obtain ⟨x, enter, all⟩ := run a rfl rfl canon
  have args : Solver.Certificate.CutpointTV.inputs false indexLoop a = [Load.external base, len.toNat] := by
    change [Load.external (BitVec.ofNat 64 base.toNat), maskU 64 len.toNat] = _
    simp [maskU, wordMod]
  rw [args] at enter
  refine ⟨x, enter, fun before => ?_⟩
  obtain ⟨b, y, nb, ns, path, result⟩ := all before (len.toNat + 1)
  refine ⟨b, y, nb, ns, path, result.resolve_right fun h => ?_⟩
  have bad : remaining b + (len.toNat + 1) = len.toNat := h.2.2.2 remaining rfl
  omega

#print axioms reduction
end Reduction
