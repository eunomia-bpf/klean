import Solver.Machine.Arch.X86
import Solver.Machine.MMU

/-! Effective long-mode instruction mappings. SYSCALL and SYSRET change
privilege without writing CR3 or switching stacks. The two views below
use the same root. User permission must apply to hits as well as walks.
Descriptor validity and the source of those permissions are external. -/
namespace Solver.Machine.Privilege
open Solver.Core Arch.X86 _root_.X86

structure Space where
  kernel : PageTable
  permitted : CpuVA → Bool

def Space.restrict (s : Space) (entries : CpuVA → Option PhysAddr) : CpuVA → Option PhysAddr :=
  fun v => if s.permitted v then entries v else none

def Space.user (s : Space) : PageTable := s.restrict s.kernel

/-- Include stale user aliases in the separation obligation. -/
def Separate (s : Space) (cache : Solver.Machine.Tlb) (privatePA : Region) : Prop :=
  ∀ v pa, s.permitted v = true → (s.kernel v = some pa ∨ cache v = some pa) →
    privatePA pa = false

def userRead (s : Space) (cache : Solver.Machine.Tlb) (m : PhysicalMemory) (v : CpuVA) :=
  (MMU.translate s.user (s.restrict cache) v).1.map m

/-- Arbitrary changes confined to supervisor storage are invisible through
the user translation view, including on a warm cache. -/
theorem isolated {s : Space} {cache : Solver.Machine.Tlb} {privatePA : Region}
    (sep : Separate s cache privatePA) {m n : PhysicalMemory}
    (same : ∀ pa, privatePA pa = false → m pa = n pa) :
    userRead s cache m = userRead s cache n := by
  funext v
  by_cases ok : s.permitted v = true
  · cases hit : cache v with
    | some pa => simp [userRead, MMU.translate, Space.restrict, ok, hit, same pa (sep v pa ok (.inr hit))]
    | none =>
      cases walk : s.kernel v with
      | none => simp [userRead, MMU.translate, MMU.walk, Space.user, Space.restrict, ok, hit, walk]
      | some pa =>
        simp [userRead, MMU.translate, MMU.walk, Space.user, Space.restrict, ok, hit, walk,
          same pa (sep v pa ok (.inl walk))]
  · simp [userRead, MMU.translate, MMU.walk, Space.user, Space.restrict, ok]

/-- The handler may supply a result. The return address, saved flags and
remaining registers must come from the trap frame. -/
def Saved (trap exit : State) : Prop :=
  ∀ r, r ≠ GPR.rax → exit.isa.regs.get r = (syscall trap).isa.regs.get r

theorem resume {trap exit : State} (saved : Saved trap exit) :
    let u := sysret exit
    u.mode = .user ∧ u.isa.rip = trap.isa.rip + 2 ∧ irqEnabled u = irqEnabled trap ∧
    u.isa.regs.get .rax = exit.isa.regs.get .rax ∧ u.isa.mem = exit.isa.mem ∧
    ∀ r, r ≠ GPR.rax → r ≠ GPR.rcx → r ≠ GPR.r11 → u.isa.regs.get r = trap.isa.regs.get r := by
  refine ⟨rfl, saved .rcx (by decide), ?_, rfl, rfl, ?_⟩
  · rw [← (syscall_return trap).2.2.2.2]
    simp only [irqEnabled, sysret, restore, saved .r11 (by decide)]
  · intro r ra rc rt
    change exit.isa.regs.get r = _
    rw [saved r ra]
    simp [syscall, restore, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Ne.symm rt, Ne.symm rc]

end Solver.Machine.Privilege
