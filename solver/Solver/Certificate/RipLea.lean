import Solver.Binary.BlockLift
import Solver.Isa.AsmDischarge

/-! Relocation of a seven-byte RIP-relative LEA. The caller supplies the
link-time PC and resolved symbol value. Neither the name-to-address map nor
compiler register allocation is inferred from an inline assembly template. -/
namespace Solver.Certificate.RipLea
open Solver.Core Solver.Binary Solver.Machine.Arch.X86 _root_.X86

def instr (dst : GPR) (disp : Val) : Instr :=
  ⟨.lea .q dst { ripRel := true, disp }, 7⟩

/-- A resolved byte slice must decode in full, including the destination and
the signed displacement relative to the *next* PC. -/
def check (bs : List UInt8) (dst : GPR) (pc symbol : Val) : Bool :=
  decide (decode bs = some (.user (instr dst (symbol - (pc + 7)))))

/-- Moving the instruction and symbol by any common bias preserves the
reference. Addresses here use the ISA's 64-bit modular arithmetic. -/
def Verified (bs : List UInt8) (dst : GPR) (pc symbol : Val) : Prop :=
  ∃ u, decode bs = some (.user u) ∧
    ∀ (bias : Val) (s : Cpu), s.stopped = false → s.rip = pc + bias →
      X86.step u s = (s.setReg .q dst (symbol + bias)).advance 7

theorem verified {bs : List UInt8} {dst : GPR} {pc symbol : Val}
    (ok : check bs dst pc symbol = true) : Verified bs dst pc symbol := by
  refine ⟨_, of_decide_eq_true ok, ?_⟩
  intro bias s live rip
  have addr : s.rip + 7 + (symbol - (pc + 7)) = symbol + bias := by
    rw [rip, BitVec.add_comm pc bias, BitVec.add_assoc bias pc,
      BitVec.add_assoc bias, BitVec.add_comm (pc + 7), BitVec.sub_add_cancel, BitVec.add_comm]
  have h := (Klean.Isa.IsaDischarge.ripLea dst (symbol - (pc + 7)) 7 s live).1
  change X86.step (instr dst (symbol - (pc + 7))) s =
    (s.setReg .q dst (s.rip + 7 + (symbol - (pc + 7)))).setRip (s.rip + 7) at h
  rw [addr] at h
  exact h

/-- A verified slice at the selected boundary of a larger image supplies
an actual sequential byte-machine step, with no change to physical memory. -/
theorem Verified.step {bs : List UInt8} {dst : GPR} {pc symbol : Val}
    (ok : Verified bs dst pc symbol) {p : Platform} {code : List Slice}
    (i : CpuId) (s : MachineState (platform p)) (bias : Val)
    (member : ⟨(pc + bias).toNat, bs⟩ ∈ code)
    (fetch : Solver.Machine.Image.fetch s.memory (pc + bias).toNat bs.length = bs)
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (rip : ((s.cpus i).arch : State).isa.rip = pc + bias) :
    let c := s.cpus i
    let a : State := c.arch
    (machine p (fromBytes code)).step s .tau (replaceCpu s i
      { c with arch := retire a ((a.isa.setReg .q dst (symbol + bias)).advance 7) }) := by
  obtain ⟨u, dec, run⟩ := ok
  refine ⟨i, .user u, ⟨_, member, ?_, ?_⟩, ⟨live, by simp⟩, rfl, ?_⟩
  · simp [rip]
  · simpa only [fetch] using dec
  · simp only [effect, run bias _ live rip]

def disp32 (a b c d : UInt8) : Val :=
  (BitVec.ofNat 32 (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)))).signExtend 64

/-- Check the header once, leaving all four relocation bytes arbitrary. -/
def Encodes (header : List UInt8) (dst : GPR) : Prop :=
  ∀ a b c d, decode (header ++ [a, b, c, d]) = some (.user (instr dst (disp32 a b c d)))

theorem relocated {header : List UInt8} {dst : GPR} (enc : Encodes header dst)
    (a b c d : UInt8) (pc symbol : Val) (resolved : disp32 a b c d = symbol - (pc + 7)) :
    Verified (header ++ [a, b, c, d]) dst pc symbol := by
  apply verified
  exact decide_eq_true (by rw [enc a b c d, resolved])

end Solver.Certificate.RipLea
