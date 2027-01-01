import Solver.Binary.Backward
import Solver.Binary.SyscallStub

/-! A two-way byte copy. Unsigned subtraction selects a tail jump or a
descending copy through the caller's return. The jump displacement and
instruction lengths are recovered from the linked text. -/
namespace Solver.Binary.Transfer.Overlap
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

structure Layout where
  disp : Val
  jumpLen : Nat
  repLen : Nat

def Layout.target (l : Layout) (pc : Val) :=
  pc + 3 + 3 + 3 + BitVec.ofNat 64 l.jumpLen + l.disp

private def lastAddr (r : GPR) : Ea :=
  {base := some r, index := some .rdx, disp := -1}

def Layout.ops (l : Layout) : List Insn :=
  [.user ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
   .user ⟨.bin .sub .q (.reg .rax) (.reg .rsi), 3⟩,
   .user ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩,
   .user ⟨.jcc .ae l.disp, l.jumpLen⟩,
   .user ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩,
   .user ⟨.lea .q .rdi (lastAddr .rdi), 5⟩,
   .user ⟨.lea .q .rsi (lastAddr .rsi), 5⟩] ++
  Backward.ops l.repLen ++
  [.user ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩, .user ⟨.ret, 1⟩]

def Descend (dst src : Val) (n : Nat) : Prop :=
  src.toNat ≤ dst.toNat ∧ dst.toNat < src.toNat + n

/-- If dst is below src the wrapped difference cannot be less than the
count, even when the source ends exactly at the address-space limit. -/
theorem direction (dst src : Val) (n : Nat) (bound : src.toNat + n ≤ 2^64) :
    (dst - src).toNat < n ↔ Descend dst src n := by
  unfold Descend
  by_cases h : src.toNat ≤ dst.toNat
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]
    omega
  · rw [BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr (Nat.lt_of_not_ge h))]
    omega

private def difference (a : State) : State :=
  let d := a.isa.regs.get .rdi
  let s := a.isa.regs.get .rsi
  retire a ((((a.isa.setReg .q .rax (d - s)).setFlags
    (Flags.sub .q d s a.isa.flags)).advance 3).advance 3)

private def compared (a : State) : State :=
  let b := difference a
  retire b ((b.isa.setFlags (Flags.sub .q (b.isa.regs.get .rax)
    (b.isa.regs.get .rdx) b.isa.flags)).advance 3)

private theorem comparePath {g : Graph} (l : Layout) (i : CpuId) (a : State)
    (hit : chain a.isa.rip l.ops ⊆ g) (live : a.isa.stopped = false) :
    Path g i a [.tau, .tau, .tau] (compared a) := by
  let b := retire a ((a.isa.setReg .q .rax (a.isa.regs.get .rdi)).advance 3)
  refine .next (hit (.head _)) ⟨live, by simp⟩ (b := b) ?_ ?_
  · simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.advance, Cpu.setRip, b]
  have active : b.isa.stopped = false := live
  refine .next (hit (.tail _ (.head _))) ⟨active, by simp⟩ (b := difference a) ?_ ?_
  · simp [effect, step, active, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Flags.subResult]
    rfl
  have running : (difference a).isa.stopped = false := live
  refine .next (hit (.tail _ (.tail _ (.head _)))) ⟨running, by simp⟩ ?_ (.done _)
  simp [effect, step, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, compared, Cpu.advance, Cpu.setRip]

private theorem carry (a : State) :
    (compared a).isa.flags.cf =
      decide ((a.isa.regs.get .rdi - a.isa.regs.get .rsi).toNat < (a.isa.regs.get .rdx).toNat) := by
  simp [compared, difference, retire, Cpu.setFlags, Cpu.advance, Cpu.setReg,
    Flags.sub, Flags.subCF, Value.uval, Regs.get_set_ne _ .rax .rdx _ (by decide)]

def dst (a : State) := a.isa.regs.get .rdi
def src (a : State) := a.isa.regs.get .rsi
def count (a : State) := (a.isa.regs.get .rdx).toNat
def saved (a : State) := a.isa.readMem .q (a.isa.regs.get .rsp)

private def setup (l : Layout) (a : State) : State :=
  let b := (compared a).isa.advance l.jumpLen
  let c := (b.setReg .q .rcx (a.isa.regs.get .rdx)).advance 3
  let d := (c.setReg .q .rdi (Backward.lastByte (dst a) (count a))).advance 5
  retire a ((d.setReg .q .rsi (Backward.lastByte (src a) (count a))).advance 5)

private theorem last_offset (r : GPR) (c : Cpu) (pc : Val) :
    (lastAddr r).offset c pc = Backward.lastByte (c.regs.get r) (c.regs.get .rdx).toNat := by
  change c.regs.get r + c.regs.get .rdx * 1#64 + -(1 : Val) = _
  rw [BitVec.mul_one, BitVec.add_neg_eq_sub]
  simp [Backward.lastByte]

private theorem setupPath {g : Graph} (l : Layout) (i : CpuId) (a : State)
    (hit : chain a.isa.rip l.ops ⊆ g) (live : a.isa.stopped = false)
    (below : (dst a - src a).toNat < count a) :
    Path g i a (List.replicate 7 .tau) (setup l a) := by
  let b := retire a ((compared a).isa.advance l.jumpLen)
  let c := retire b ((b.isa.setReg .q .rcx (b.isa.regs.get .rdx)).advance 3)
  let d := retire c ((c.isa.setReg .q .rdi (Backward.lastByte (dst a) (count a))).advance 5)
  have active : (compared a).isa.stopped = false := live
  have flag : (compared a).isa.flags.cf = true := (carry a).trans (decide_eq_true below)
  refine (comparePath l i a hit live).append (tr' := [.tau, .tau, .tau, .tau]) ?_
  simp only [Layout.ops, List.cons_append, List.nil_append, chain, List.cons_subset] at hit
  obtain ⟨_, _, _, jump, mov, di, si, _⟩ := hit
  refine .next jump ⟨active, by simp⟩ (b := b) ?_ ?_
  · simp [effect, step, active, Cc.eval, flag, b, Cpu.setRip, Cpu.advance]
    rfl
  have hb : b.isa.stopped = false := live
  refine .next mov ⟨hb, by simp⟩ (b := c) ?_ ?_
  · simp [effect, step, hb, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.advance, Cpu.setRip, c]
  have hc : c.isa.stopped = false := live
  refine .next di ⟨hc, by simp⟩ (b := d) ?_ ?_
  · simp [effect, step, hc, last_offset]
    rfl
  have hd : d.isa.stopped = false := live
  refine .next si ⟨hd, by simp⟩ ?_ (.done _)
  simp [effect, step, hd, last_offset]
  rfl

/-- The caller's return slot may alias the source but must lie outside
the destination. The bytewise check also handles a wrapping stack slot. -/
def Protected (a : State) : Prop :=
  ∀ q ∈ Mem.span .q (a.isa.regs.get .rsp),
    q.toNat < (dst a).toNat ∨ (dst a).toNat + count a ≤ q.toNat

structure Returned (a z : State) : Prop where
  copied : Backward.Copied (dst a) (src a) (count a) a.isa.mem z.isa.mem
  live : z.isa.stopped = false
  pc : z.isa.rip = saved a
  sp : z.isa.regs.get .rsp = a.isa.regs.get .rsp + 8
  value : z.isa.regs.get .rax = dst a
  clear : z.isa.flags.df = false
  empty : z.isa.regs.get .rcx = 0
  di : z.isa.regs.get .rdi = dst a - 1
  si : z.isa.regs.get .rsi = src a - 1
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → r ≠ .rsp →
    z.isa.regs.get r = a.isa.regs.get r

private theorem finish {g : Graph} {l : Layout} {i : CpuId} {a b : State}
    (hit : chain a.isa.rip l.ops ⊆ g)
    (result : Backward.Result (setup l a) b l.repLen (dst a) (src a) (count a))
    (safe : Protected a) (valid : canonical (saved a) = true) :
    ∃ z, Path g i b [.tau, .tau] z ∧ Returned a z := by
  have sp : b.isa.regs.get .rsp = a.isa.regs.get .rsp :=
    result.regs .rsp (by decide) (by decide) (by decide)
  have target : saved b = saved a := by
    unfold saved
    rw [sp]
    apply Mem.readN_congr
    intro j hj
    exact result.copied.2 _ (safe _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  let c := retire b ((b.isa.setReg .q .rax (dst a)).advance 4)
  refine ⟨Stub.popReturn c, ?_, result.copied, result.live, target, ?_, rfl, result.clear,
    result.empty, result.di, result.si, ?_⟩
  · simp only [Layout.ops, Backward.ops, List.cons_append, List.nil_append, chain,
      List.cons_subset] at hit
    obtain ⟨_, _, _, _, _, _, _, _, _, _, lea, ret, _⟩ := hit
    have endHit : chain b.isa.rip
        [.user ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩, .user ⟨.ret, 1⟩] ⊆ g := by
      rw [result.pc]
      exact List.cons_subset.mpr ⟨lea, List.cons_subset.mpr ⟨ret, List.nil_subset _⟩⟩
    refine .next (endHit (.head _)) ⟨result.live, by simp⟩ (b := c) ?_
      (Stub.leafReturn i c (endHit (.tail _ (.head _))) result.live ?_)
    · simp [effect, step, result.live, Ea.offset, result.di, BitVec.sub_add_cancel,
        c, Cpu.setRip, Cpu.advance]
    · change canonical (saved b) = true
      rwa [target]
  · exact congrArg (· + 8) sp
  · intro r ax cx di si rsp
    have eq := result.regs r cx di si
    cases r <;> first | contradiction | exact eq


theorem backward {g : Graph} (l : Layout) (i : CpuId) (a : State)
    (hit : chain a.isa.rip l.ops ⊆ g) (live : a.isa.stopped = false)
    (overlap : Descend (dst a) (src a) (count a))
    (bound : (dst a).toNat + count a ≤ 2^64)
    (safe : Protected a) (valid : canonical (saved a) = true) :
    ∃ z, Path g i a (List.replicate (count a + 12) .tau) z ∧ Returned a z := by
  have source : (src a).toNat + count a ≤ 2^64 :=
    Nat.le_trans (Nat.add_le_add_right overlap.1 _) bound
  have start := setupPath l i a hit live ((direction _ _ _ source).mpr overlap)
  have mid : chain (setup l a).isa.rip (Backward.ops l.repLen) ⊆ g := by
    simp only [Layout.ops, Backward.ops, List.cons_append, List.nil_append, chain,
      List.cons_subset] at hit ⊢
    obtain ⟨_, _, _, _, _, _, _, std, rep, cld, _⟩ := hit
    exact ⟨std, rep, cld, List.nil_subset _⟩
  obtain ⟨b, loop, result⟩ := Backward.execute l.repLen i (setup l a) mid live
    (dst a) (src a) (count a) ⟨rfl, rfl, rfl, overlap.1, bound⟩
  obtain ⟨z, tail, post⟩ := finish (i := i) hit result safe valid
  refine ⟨z, ?_, post⟩
  change Path g i b (List.replicate 2 .tau) z at tail
  have path := start.append (loop.append tail)
  rw [List.replicate_append_replicate, List.replicate_append_replicate,
    show 7 + (count a + 3 + 2) = count a + 12 by omega] at path
  exact path

structure Jumped (l : Layout) (a z : State) : Prop where
  live : z.isa.stopped = false
  pc : z.isa.rip = l.target a.isa.rip
  memory : z.isa.mem = a.isa.mem
  df : z.isa.flags.df = a.isa.flags.df
  regs : ∀ r, r ≠ .rax → z.isa.regs.get r = a.isa.regs.get r

theorem forward {g : Graph} (l : Layout) (i : CpuId) (a : State)
    (hit : chain a.isa.rip l.ops ⊆ g) (live : a.isa.stopped = false)
    (other : ¬ Descend (dst a) (src a) (count a))
    (bound : (src a).toNat + count a ≤ 2^64)
    (valid : canonical (l.target a.isa.rip) = true) :
    ∃ z, Path g i a (List.replicate 4 .tau) z ∧ Jumped l a z := by
  have flag : (compared a).isa.flags.cf = false :=
    (carry a).trans (decide_eq_false (fun h => other ((direction _ _ _ bound).mp h)))
  have active : (compared a).isa.stopped = false := live
  let z := retire a ((compared a).isa.setRip (l.target a.isa.rip))
  refine ⟨z, (comparePath l i a hit live).append (tr' := [.tau]) ?_, live, rfl, rfl, rfl, ?_⟩
  · refine .next (hit (.tail _ (.tail _ (.tail _ (.head _))))) ⟨active, by simp⟩ ?_ (.done _)
    change canonical ((compared a).isa.rip + BitVec.ofNat 64 l.jumpLen + l.disp) = true at valid
    simp [effect, step, active, Cc.eval, flag, Cpu.setRipChecked, valid]
    rfl
  · intro r h
    cases r <;> first | contradiction | rfl

open Solver.Machine.Image Artifact

/-- Match the full decoded chain, including both sides of the direction
test. The tail target is an observation, not an assumption about its code. -/
def propose (pc : Nat) (xs : Control.Body) : Option Layout := do
  let g ← lift (layout pc xs)
  let some (_, Insn.user ⟨.jcc .ae disp, jumpLen⟩) := g[3]? | none
  let some (_, Insn.user ⟨.repstrop .., repLen⟩) := g[8]? | none
  let l : Layout := ⟨disp, jumpLen, repLen⟩
  guard (decide (g = chain (BitVec.ofNat 64 pc) l.ops))
  return l

def Linked (f : File) (pc : Nat) (l : Layout) (xs : Control.Body) : Prop :=
  lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) l.ops) ∧
  ∃ img, parse f.bytes false = some img ∧
    (∀ before, Bound (layout pc xs) (load img before)) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ (i : CpuId),
      let a : State := (s.cpus i).arch
      let m := machine p (fromBytes (layout pc xs))
      a.isa.rip.toNat = pc → a.isa.stopped = false →
      (Descend (dst a) (src a) (count a) → (dst a).toNat + count a ≤ 2^64 →
        Protected a → canonical (saved a) = true →
        ∃ t, Steps m s (List.replicate (count a + 12) .tau) t ∧ Returned a (t.cpus i).arch) ∧
      (¬ Descend (dst a) (src a) (count a) → (src a).toNat + count a ≤ 2^64 →
        canonical (l.target a.isa.rip) = true →
        ∃ t, Steps m s (List.replicate 4 .tau) t ∧ Jumped l a (t.cpus i).arch)

theorem linked {f : File} {img : Image} {r : Mapping} {pc : Nat} {l : Layout} {xs : Control.Body}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten)
    (decoded : lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) l.ops)) :
    Linked f pc l xs := by
  obtain ⟨im, parseEq, bound⟩ := installed parsed valid mem extent raw rfl
  refine ⟨decoded, im, parseEq, bound, ?_⟩
  intro before p s loadEq i a m start live
  have hit : chain a.isa.rip l.ops ⊆ chain (BitVec.ofNat 64 pc) l.ops := by
    simp [← start]
  constructor
  · intro overlap fits safe canon
    obtain ⟨z, path, result⟩ := backward l i a hit live overlap fits safe canon
    obtain ⟨t, run, eq⟩ := path.steps decoded s (loadEq.symm ▸ bound before) rfl
    exact ⟨t, run, eq.symm ▸ result⟩
  · intro other fits canon
    obtain ⟨z, path, result⟩ := forward l i a hit live other fits canon
    obtain ⟨t, run, eq⟩ := path.steps decoded s (loadEq.symm ▸ bound before) rfl
    exact ⟨t, run, eq.symm ▸ result⟩

end Solver.Binary.Transfer.Overlap
