import Solver.Binary.MemLoop
import Solver.Binary.Artifact

/-! Descending byte copies on the sequential byte machine. The initial
pointers name the last bytes. The destination may overlap the source. -/
namespace Solver.Binary.Transfer.Backward
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

def lastByte (base : Val) (n : Nat) := base + BitVec.ofNat 64 n - 1

def copyPlan (dst src v : Val) (n : Nat) : Plan :=
  ⟨.copy, .b, true, lastByte dst n, lastByte src n, v⟩

private theorem last_succ (a : Val) (n : Nat) :
    lastByte a (n+1) = a + BitVec.ofNat 64 n := by
  simp [lastByte, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem next (dst src v : Val) (n : Nat) :
    (copyPlan dst src v (n+1)).next = copyPlan dst src v n := by
  simp only [Plan.next, copyPlan, last_succ, ↓reduceIte]
  change Plan.mk _ _ _ (_ + -(1 : Val)) (_ + -(1 : Val)) _ = _
  rw [BitVec.add_neg_eq_sub, BitVec.add_neg_eq_sub]
  rfl

theorem pointers (dst src v : Val) (n : Nat) :
    (copyPlan dst src v n).after n = copyPlan dst src v 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Plan.after, next, ih]

private theorem put (dst src v : Val) (n : Nat) (m : Mem) :
    (copyPlan dst src v (n+1)).put m m =
      m.write (dst + BitVec.ofNat 64 n) (m.read (src + BitVec.ofNat 64 n)) := by
  simp [Plan.put, copyPlan, last_succ, Mem.writeSize, Mem.readSize, Size.bytes,
    Mem.writeN, Mem.readN]

/-- The postcondition refers to the original memory even for overlapping
buffers. The half-open destination interval is the only permitted change. -/
def Copied (dst src : Val) (n : Nat) (before after : Mem) : Prop :=
  (∀ j < n, after.read (dst + BitVec.ofNat 64 j) = before.read (src + BitVec.ofNat 64 j)) ∧
  ∀ q : Val, q.toNat < dst.toNat ∨ dst.toNat + n ≤ q.toNat → after.read q = before.read q

private theorem offset (a : Val) (j : Nat) (h : a.toNat + j < 2^64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt h]

/-- When the destination starts at or above the source, the first write
cannot disturb any remaining read. No disjointness premise is needed. -/
theorem copy (dst src v : Val) (n : Nat) (m : Mem)
    (order : src.toNat ≤ dst.toNat) (bound : dst.toNat + n ≤ 2^64) :
    Copied dst src n m (run n (copyPlan dst src v n) m) := by
  induction n generalizing m with
  | zero => exact ⟨by simp, fun _ _ => rfl⟩
  | succ n ih =>
    rw [run, next, put]
    have top := offset dst n (by omega)
    obtain ⟨bytes, frame⟩ := ih (m.write (dst + BitVec.ofNat 64 n)
      (m.read (src + BitVec.ofNat 64 n))) (by omega)
    constructor
    · intro j hj
      by_cases eq : j = n
      · subst j
        rw [frame _ (.inr (by omega)), Mem.read_write_same]
      · have lower := offset src j (by omega)
        rw [bytes j (by omega), Mem.read_write_ne]
        exact fun h => by have := congrArg BitVec.toNat h; omega
    · intro q outside
      rw [frame q (by omega), Mem.read_write_ne]
      exact fun h => by have := congrArg BitVec.toNat h; omega

def ops (len : Nat) : List Insn :=
  [.user ⟨.flagop .std, 1⟩, repOp .copy .b len, .user ⟨.flagop .cld, 1⟩]

structure Inputs (a : State) (dst src : Val) (n : Nat) : Prop where
  count : (a.isa.regs.get .rcx).toNat = n
  di : a.isa.regs.get .rdi = lastByte dst n
  si : a.isa.regs.get .rsi = lastByte src n
  order : src.toNat ≤ dst.toNat
  bound : dst.toNat + n ≤ 2^64

structure Result (a z : State) (len : Nat) (dst src : Val) (n : Nat) : Prop where
  copied : Copied dst src n a.isa.mem z.isa.mem
  live : z.isa.stopped = false
  pc : z.isa.rip = a.isa.rip + 1 + BitVec.ofNat 64 len + 1
  clear : z.isa.flags.df = false
  empty : z.isa.regs.get .rcx = 0
  di : z.isa.regs.get .rdi = dst - 1
  si : z.isa.regs.get .rsi = src - 1
  regs : ∀ r, r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → z.isa.regs.get r = a.isa.regs.get r

private def setDF (a : State) (df : Bool) :=
  retire a ((a.isa.setFlags {a.isa.flags with df}).advance 1)

private theorem append {g : Graph} {i : CpuId} {a b c : State} {tr tr' : Trace}
    (h : Path g i a tr b) (tail : Path g i b tr' c) : Path g i a (tr ++ tr') c := by
  induction h with
  | done => exact tail
  | next hit live eq _ ih => exact .next hit live eq (ih tail)

/-- STD and CLD bracket all iterations including the zero-count REP exit.
Both flag instructions execute on the same path as the data transfer. -/
theorem execute {g : Graph} (len i : Nat) (a : State)
    (hit : chain a.isa.rip (ops len) ⊆ g) (live : a.isa.stopped = false)
    (dst src : Val) (n : Nat) (input : Inputs a dst src n) :
    ∃ z, Path g i a (List.replicate (n+3) .tau) z ∧ Result a z len dst src n := by
  let b := setDF a true
  have start : Path g i a [.tau] b := by
    refine .next (op := .user ⟨.flagop .std, 1⟩) (hit (.head _)) ⟨live, by simp⟩ ?_ (.done _)
    simp [effect, step, live, b, setDF, Cpu.advance, Cpu.setRip, Cpu.setFlags]
  have mid : (b.isa.rip.toNat, repOp .copy .b len) ∈ g := hit (.tail _ (.head _))
  obtain ⟨u, path, mem, empty, pc, active, final, regs⟩ :=
    repeated_state .copy .b len i b mid live n input.count
  have finish : Path g i u [.tau] (setDF u false) := by
    refine .next (op := .user ⟨.flagop .cld, 1⟩) ?_ ⟨active, by simp⟩ ?_ (.done _)
    · rw [pc]
      exact hit (.tail _ (.tail _ (.head _)))
    · simp [effect, step, active, setDF, Cpu.advance, Cpu.setRip, Cpu.setFlags]
  let v := a.isa.getReg .b .rax
  have init : plan .copy .b b.isa = copyPlan dst src v n := by
    unfold copyPlan
    rw [← input.di, ← input.si]
    rfl
  rw [init, pointers] at final
  rw [init] at mem
  refine ⟨setDF u false, ?_, ?_, active, ?_, rfl, empty, ?_, ?_, regs⟩
  · rw [List.replicate_succ, List.replicate_succ']
    exact append start (append path finish)
  · change Copied dst src n a.isa.mem u.isa.mem
    rw [mem]
    exact copy dst src v n _ input.order input.bound
  · exact congrArg (· + 1) pc
  · simpa [setDF, retire, Cpu.advance, plan, copyPlan, lastByte] using congrArg Plan.dst final
  · simpa [setDF, retire, Cpu.advance, plan, copyPlan, lastByte] using congrArg Plan.src final

open Solver.Machine.Image Artifact

/-- A checked execution from the loaded bytes, starting at STD and ending
immediately after CLD. The instruction window is independent of symbols. -/
def Linked (f : File) (pc len : Nat) (xs : Control.Body) : Prop :=
  lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) (ops len)) ∧
  ∃ img, parse f.bytes false = some img ∧
    (∀ before, Bound (layout pc xs) (load img before)) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ (i : CpuId) (dst src : Val) (n : Nat),
      let a : State := (s.cpus i).arch
      a.isa.rip.toNat = pc → a.isa.stopped = false → Inputs a dst src n →
      ∃ t, Steps (machine p (fromBytes (layout pc xs))) s (List.replicate (n+3) .tau) t ∧
        Result a (t.cpus i).arch len dst src n

theorem linked {f : File} {img : Image} {r : Mapping} {pc len : Nat} {xs : Control.Body}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten)
    (decoded : lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) (ops len))) :
    Linked f pc len xs := by
  obtain ⟨im, parseEq, bound⟩ := installed parsed valid mem extent raw rfl
  refine ⟨decoded, im, parseEq, bound, ?_⟩
  intro before p s loadEq i dst src n a start live input
  have pcEq : a.isa.rip = BitVec.ofNat 64 pc := by simp [← start]
  obtain ⟨z, path, result⟩ := execute (g := chain (BitVec.ofNat 64 pc) (ops len)) len i a
    (by rw [pcEq]; exact List.Subset.refl _) live dst src n input
  obtain ⟨t, run, exitEq⟩ := path.steps decoded s (loadEq.symm ▸ bound before) rfl
  exact ⟨t, run, exitEq.symm ▸ result⟩

end Solver.Binary.Transfer.Backward
