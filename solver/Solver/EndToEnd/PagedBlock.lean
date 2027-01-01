import Solver.Machine.PageWalk
import Solver.EndToEnd.TranslatedBlock

/-! Instruction fetch under the page tables held in the same physical memory
as the code. A block must stay inside one 4 KiB page; its data and stack
operands are not translated here. -/
namespace Solver.EndToEnd.PagedBlock
open Solver.Core Solver.Machine Solver.Machine.PageWalk

theorem span_page (level : Nat) : span level = 4096 * 2 ^ (9 * level) := by
  rw [span, Nat.pow_add]

/-- A permitted leaf maps the rest of its first 4 KiB page contiguously from a
cold cache. -/
theorem maps {c : Control} {m : PhysicalMemory} {cr3 pc n : Nat} {user : Bool} {a : Access}
    {l : Leaf} (found : walk m c.nxe cr3 pc = some l) (ok : permits c user a l.rights = true)
    (page : pc % 4096 + n ≤ 4096) (fit : pc + n ≤ 2 ^ 64) :
    TranslatedBlock.Maps (table c m cr3 user a) (fun _ => none) pc
      (l.base + pc % span l.level) n := by
  intro j hj
  have addr : (pc + j).toUInt64.toNat = pc + j := by
    simp [Nat.mod_eq_of_lt (show pc + j < 2 ^ 64 by omega)]
  have same : walk m c.nxe cr3 (pc + j) = some l :=
    (walk_page (by omega)).trans found
  have off : (pc + j) % span l.level = pc % span l.level + j := by
    have split := Nat.div_add_mod (pc % span l.level) 4096
    have low : pc % span l.level % 4096 = pc % 4096 := by
      rw [span_page, Nat.mod_mul_right_mod]
    have below : pc % span l.level < span l.level := Nat.mod_lt _ (Nat.two_pow_pos _)
    have size := span_page l.level
    have inside : pc % span l.level + j < span l.level := by
      have q : pc % span l.level / 4096 < 2 ^ (9 * l.level) := by
        apply Nat.div_lt_of_lt_mul
        omega
      have := Nat.mul_le_mul_left 4096 (Nat.succ_le_of_lt q)
      omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show j < span l.level by omega), Nat.mod_eq_of_lt inside]
  simp only [MMU.translate, MMU.walk, table, addr, same, Option.bind_eq_bind, Option.bind_some,
    ok, ↓reduceIte, physical, off, Nat.add_assoc]

/-- A checked linked block runs under the tables found in the same memory that
holds its bytes. -/
theorem runs {c : Control} {m : PhysicalMemory} {cr3 pc : Nat} {user : Bool} {l : Leaf}
    {xs : LinkedBlock.Block} (found : walk m c.nxe cr3 pc = some l)
    (ok : permits c user .fetch l.rights = true)
    (page : pc % 4096 + xs.flatten.length ≤ 4096) (accepted : LinkedBlock.accept pc xs = true)
    (small : pc < 2 ^ 64)
    (bytes : (Image.fetch m (l.base + pc % span l.level) xs.flatten.length).map UInt8.toBitVec
      = xs.flatten) (p : Platform) (s : LinkedBlock.State p) (i : CpuId) :
    let pt := table c m cr3 user .fetch
    let init := TranslatedBlock.start s i pc xs (fun _ => none) m
    ContractSatisfied (TranslatedBlock.machine p pt i) init (TranslatedBlock.contract p pt i) ∧
      TranslatedBlock.Prefixes pt init i pc (l.base + pc % span l.level) xs := by
  have fit : pc + xs.flatten.length ≤ 2 ^ 64 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  have h := TranslatedBlock.runs accepted small bytes _ _ (maps found ok page fit) p s i
  exact ⟨h.1, h.2.1⟩

end Solver.EndToEnd.PagedBlock
