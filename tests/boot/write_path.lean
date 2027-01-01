import Solver.EndToEnd.WritePath

namespace WritePathCheck
open Solver.Core Solver.Machine Solver.Machine.Privilege Solver.EndToEnd Solver.EndToEnd.WritePath
open Solver.EndToEnd.TranslatedPort (Live Sink Calls cache output)

def data : List UInt8 := [104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 10]

-- The user buffer crosses a page boundary between two nonadjacent frames.
def pages : PageTable := fun v =>
  if v.addr < 0x1000 then some (v.addr - 0x700)
  else if v.addr < 0x2000 then some (v.addr - 0xb00)
  else some (v.addr - 0x1900)

def space : Privilege.Space := ⟨pages, fun v => decide (0xffa ≤ v.addr ∧ v.addr < 0x1006)⟩

-- The supervisor frame which receives the copy.
def priv : Region := fun a => decide (0x700 ≤ a ∧ a < 0x800)

def dst : UserCopy.Window := ⟨0x2000, pages, fun _ => none, fun _ _ => true⟩

def trap : Solver.Machine.Arch.X86.State :=
  ⟨{ regs := (({} : _root_.X86.Regs).set .rsi 0xffa).set .rdx 12 }, .user, fun _ => 0, fun _ => 0,
    0, false, []⟩

def memory : PhysicalMemory := fun a =>
  if a = 0x100 then 0xf3
  else if a = 0x101 then 0xa4
  else if a = 0x200 then 0xee
  else if 32 ≤ a ∧ a < 44 then
    [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0][a.toNat - 32]?.getD 0
  else if 0x8fa ≤ a ∧ a < 0x900 then data[a.toNat - 0x8fa]?.getD 0
  else if 0x500 ≤ a ∧ a < 0x506 then data[a.toNat - 0x500 + 6]?.getD 0
  else 0

def site : UserCopy.Site := ⟨16, 0x100, 32, 32, 5, 44, 1, 0, 0⟩

theorem separate : Separate space (fun _ => none) priv := by
  intro v pa ok hit
  simp only [space, decide_eq_true_eq] at ok
  obtain ⟨lo, hi⟩ := ok
  have walk : pages v = some pa := by
    rcases hit with h | h
    · exact h
    · cases h
  have lo' : 0xffa ≤ v.addr.toNat := UInt64.le_iff_toNat_le.mp lo
  have hi' : v.addr.toNat < 0x1006 := UInt64.lt_iff_toNat_lt.mp hi
  have all : ∀ j < 12, ∀ b, pages ⟨(0xffa + j).toUInt64⟩ = some b → priv b = false := by
    decide +kernel
  refine all (v.addr.toNat - 0xffa) (by omega) pa ?_
  rw [show 0xffa + (v.addr.toNat - 0xffa) = v.addr.toNat by omega]
  simpa using walk

theorem buffers : Buffers space (fun _ => none) priv trap dst := by
  have len : count trap = 12 := by decide +kernel
  have owned : ∀ j < 12, ∀ d, dst.resolve j = some d → priv d = true := by decide +kernel
  have distinct : ∀ j < 12, ∀ i < j, ∀ d, dst.resolve i = some d → dst.resolve j ≠ some d := by
    decide +kernel
  have mapped : ∀ j < 12, ((userWindow space (fun _ => none) trap).resolve j).isSome ∧
      (dst.resolve j).isSome := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · rw [len]; exact mapped
  · rw [len]; exact owned
  · intro i j d lt hj
    exact distinct j (len ▸ hj) i lt d

theorem checked : ∃ bs, Sent 0x7000 0x200 space (fun _ => none) memory trap dst bs :=
  sent (site := site) (UserCopy.verified (by rfl) (by decide +kernel) (by decide)) (by decide)
    (by decide +kernel) separate buffers (by unfold UserCopy.Protected; decide +kernel)
    (by unfold UserCopy.Protected; decide +kernel) (by unfold UserCopy.Protected; decide +kernel)

-- The bytes named by the trap registers are the ones sent.
example : ∀ bs, Sent 0x7000 0x200 space (fun _ => none) memory trap dst bs → bs = data := by
  intro bs sent
  exact Option.some.inj (sent.1.symm.trans
    (show buffer space (fun _ => none) memory trap = some data by decide +kernel))

-- A destination which user code can reach violates the handler obligations.
example : ¬ Buffers space (fun _ => none) priv trap { dst with base := 0xffa } := by
  intro b
  have := b.owned 0 (by decide +kernel) 0x8fa (by decide +kernel)
  revert this
  decide +kernel

#guard buffer space (fun _ => none) memory trap == some data

end WritePathCheck
