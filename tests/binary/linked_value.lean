import Solver.Certificate.LinkedOperand

open Solver.Certificate.LinkedValue

-- Check signed displacements in both encodings, including a high load address.
example : check 0xffff800000001000 none [[0xeb, 0xf6]] =
    some (.tail 0xffff800000000ff8) := by decide +kernel
example : check 0x1000 none [[0x48, 0x63, 0xff], [0xe9, 0xf0, 0xff, 0xff, 0xff]] =
    some (.tail 0xff8) := by decide +kernel
example : check 0x7ffffffffff0 none [[0xeb, 0x20]] = none := by decide +kernel

-- Width and byte mutations must not certify a truncated or shifted event.
example : check 0 none [[0xb8, 1, 0, 0], [0x0f, 5]] = none := by decide +kernel
example : check 0 none [[0xb8, 1, 0, 0, 0], [0x0f, 5, 0xc3]] = none := by decide +kernel
example : check 0 none [[0x31, 0xc0], [0x0f, 5]] = some (.enter 0 4) := by decide +kernel
example : check 0 none [[0x31, 0xc0], [0x48, 0x89, 0xfc], [0xc3]] = none := by decide +kernel
example : check 0 none [[0x31, 0xc0], [0xb0, 1], [0xc3]] = none := by decide +kernel
example : check 0 none [[0x31, 0xc0], [0xc3], [0xc3]] = none := by decide +kernel

namespace NumberCheck
open Klean.Llvm

private def site : EnvSpec.Asm.Site where
  block := "entry"
  index := 0
  result := some "%r"
  callbr := false
  successors := []
  triple := "x86_64-linux-gnu"
  kind := .unknown
  text := "syscall"
  flags := ["sideeffect"]
  constraints := "={rax},{di},{rax},~{rcx},~{r11}"
  clobbers := ["rcx", "r11"]
  signature := "i64"
  operands := ["i64 6", "i64 7"]

private def layout : Solver.Isa.Syscall.Layout := ⟨"={rax}", [("{di}", "i64"), ("{rax}", "i64")]⟩

private def body (args : List Val) : Fn :=
  let call : Call := ⟨.asm "syscall" true, args, some (.i 64), false⟩
  ⟨"f", [], .i 64, [⟨"entry", [⟨some "r", .call call⟩], .ret (some (.reg "r"))⟩], false⟩

private def f := body [.int 64 6, .int 64 7]
private def code : Chunks := [[0xb8, 7, 0, 0, 0], [0x0f, 5]]

private theorem bound : PairedNumber f "f" site layout 1 0x1000 0 code 7 0x1007 :=
  pairedNumber (by decide +kernel)

-- The first argument has a perfectly good constant but does not supply RAX.
example : layout.check 0 = false := by decide +kernel
example : numberInput f { site with constraints := "={rax},{rax},{di},~{rcx},~{r11}" }
    layout 1 = none := by decide +kernel
example : numberInput f { site with operands := ["i64 6", "i64 8"] } layout 1 = none := by decide +kernel
example : numberInput f { site with index := 1 } layout 1 = none := by decide +kernel
example : numberInput f { site with clobbers := ["rcx"] } layout 1 = none := by decide +kernel
example : numberInput (body [.int 64 6, .int 32 7]) site layout 1 = none := by decide +kernel
example : numberInput (body [.int 64 6, .poison]) site layout 1 = none := by decide +kernel
example : numberInput (body [.int 64 6, .int 64 7, .undef]) site layout 1 = none := by decide +kernel
example : (Solver.Isa.Syscall.Layout.mk "={ax}" [("0", "i64"), ("{rax}", "i64")]).check 1 =
    false := by decide +kernel

open Solver.Certificate Solver.Machine.Image

-- Load the two instructions in an executable ELF64 segment with no relocations.
private def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

private def elf : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 62 ++ word 4 1 ++ word 8 0x1000 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 5 ++ word 8 120 ++ word 8 0x1000 ++ word 8 0x1000 ++
    word 8 7 ++ word 8 7 ++ word 8 1 ++
    code.flatten : List UInt8).toArray⟩

private def imageLayout : LinkedImage.Layout := ⟨LinkedLeaf.region 0x1000 code.flatten, []⟩

-- `rfl` would first evaluate the parser in the elaborator, which takes several
-- GiB. With decidable equality, only the kernel evaluates it.
deriving instance DecidableEq for Segment, Solver.Machine.Image.Image

private theorem raw : parse elf false = some imageLayout.img := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem parsed : LinkedImage.layout elf 0 = some imageLayout := by
  unfold LinkedImage.layout
  simp only [raw, Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private def cpu : Solver.Machine.Arch.X86.State :=
  ⟨{ rip := 0x1000 }, .user, fun _ => 0, fun _ => 1, 0, false, []⟩

private def initial : System :=
  ⟨fun _ => ⟨cpu, [], fun _ => none, ()⟩, fun _ => 0, (), fun _ => (), (), (), ()⟩

private def start : System :=
  put { initial with memory := load imageLayout.img initial.memory } (arch initial) [5, 2]

set_option maxRecDepth 20000 in
example : ∃ z, Entry [.tau] 7 start z ∧ (Result.enter 7 0x1007).post (arch initial) (arch z) := by
  obtain ⟨_, _, _, _, _, run⟩ := bound
  exact (run elf imageLayout parsed (by decide +kernel) ⟨rfl, rfl, trivial⟩
    (fun _ => 0) initial rfl rfl rfl).2

end NumberCheck
