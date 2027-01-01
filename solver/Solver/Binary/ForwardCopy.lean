import Solver.Binary.Forward

/-! Composition of forward copies with different element sizes. Each stage
reads the remaining source in the memory left by the previous stage. -/
namespace Solver.Binary.Transfer.Forward
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

structure Ready (a : State) (d s : Nat) : Prop where
  live : a.isa.stopped = false
  df : a.isa.flags.df = false
  di : a.isa.regs.get .rdi = addr d
  si : a.isa.regs.get .rsi = addr s

def Keeps (a z : State) : Prop :=
  ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rcx → r ≠ .rdx → z.isa.regs.get r = a.isa.regs.get r

structure Copied (a z : State) (d s n : Nat) : Prop where
  ready : Ready z (d+n) (s+n)
  regs : Keeps a z
  data : ∀ j < n, z.isa.mem.read (addr (d+j)) = a.isa.mem.read (addr (s+j))
  frame : ∀ q : Val, q.toNat < d ∨ d+n ≤ q.toNat → z.isa.mem.read q = a.isa.mem.read q

variable {a b z : State} {d s n m : Nat}

private theorem bounds (safe : Safe .copy d s n) :
    d+n ≤ 2^64 ∧ s+n ≤ 2^64 ∧ (d ≤ s ∨ s+n ≤ d) :=
  ⟨safe.1, safe.2 rfl⟩

private theorem split (safe : Safe .copy d s (n+m)) :
    Safe .copy d s n ∧ Safe .copy (d+n) (s+n) m := by
  obtain ⟨_, _, _⟩ := bounds safe
  constructor <;> exact ⟨by omega, fun _ => by omega⟩

theorem Copied.append (first : Copied a b d s n) (last : Copied b z (d+n) (s+n) m)
    (safe : Safe .copy d s (n+m)) : Copied a z d s (n+m) := by
  obtain ⟨_, _, _⟩ := bounds safe
  refine ⟨by simpa only [Nat.add_assoc] using last.ready,
    fun r hd hs hc hx => (last.regs r hd hs hc hx).trans (first.regs r hd hs hc hx), ?_, ?_⟩
  · intro j hj
    by_cases h : j < n
    · rw [last.frame _ (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        first.data j h]
    · rw [show d+j = d+n+(j-n) by omega, last.data _ (by omega),
        show s+n+(j-n) = s+j by omega]
      exact first.frame _ (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · intro q h
    rw [last.frame q (by omega), first.frame q (by omega)]

private theorem afterCopy (sz : Size) (v : Val) (d s n : Nat) :
    (Plan.mk .copy sz false (addr d) (addr s) v).after n =
      ⟨.copy, sz, false, addr (d+n*sz.bytes), addr (s+n*sz.bytes), v⟩ := by
  induction n generalizing d s with
  | zero => simp [Plan.after]
  | succ n ih =>
    rw [Plan.after, Nat.succ_mul, show d+(n*sz.bytes+sz.bytes) = d+sz.bytes+n*sz.bytes by omega,
      show s+(n*sz.bytes+sz.bytes) = s+sz.bytes+n*sz.bytes by omega,
      ← ih (d+sz.bytes) (s+sz.bytes)]
    simp [Plan.next, addr, BitVec.ofNat_add]

private theorem stage (sz : Size) (n : Nat) (start : Ready a d s)
    (safe : Safe .copy d s (n*sz.bytes)) (active : z.isa.stopped = false)
    (regs : Keeps a z)
    (final : plan .copy sz z.isa = (plan .copy sz a.isa).after n)
    (mem : z.isa.mem = run n (plan .copy sz a.isa) a.isa.mem) :
    Copied a z d s (n*sz.bytes) := by
  have h := bytes n (plan .copy sz a.isa) a.isa.mem d s start.df start.di (fun _ => start.si) safe
  simp only [plan, start.df, start.di, start.si, afterCopy, Plan.mk.injEq] at final
  rw [← mem] at h
  exact ⟨⟨active, final.2.2.1, final.2.2.2.1, final.2.2.2.2.1⟩, regs, h.1, h.2⟩

private theorem join {g : Graph} {i : CpuId}
    (head : Path g i a (List.replicate n .tau) b)
    (tail : Path g i b (List.replicate m .tau) z) :
    Path g i a (List.replicate (n+m) .tau) z := by
  rw [← List.replicate_append_replicate]
  exact head.append tail

private def setCount : Stub.Move := ⟨.q, .rcx, .reg .rdx, 3⟩

private def shift (a : State) :=
  let c := a.isa
  let v := c.regs.get .rcx
  let (cf, c) := c.undefBit
  let (ofl, c) := c.undefBit
  let (af, c) := c.undefBit
  let f := Flags.shiftFlags .shr .q v (v >>> 3) 3 cf ofl af c.flags
  retire a (((c.setFlags f).setReg .q .rcx (v >>> 3)).advance 4)

def bulkOps (len : Nat) : List Insn :=
  [setCount.insn, .user ⟨.shift .shr .q (.reg .rcx) (.imm8 3), 4⟩, repOp .copy .q len]

variable {g : Graph}

theorem bulk (len i : Nat) (atPC : chain a.isa.rip (bulkOps len) ⊆ g)
    (start : Ready a d s) (count : (a.isa.regs.get .rdx).toNat = n)
    (safe : Safe .copy d s (n/8*8)) :
    ∃ z, Path g i a (List.replicate (n/8+3) .tau) z ∧ Copied a z d s (n/8*8) ∧
      z.isa.rip = a.isa.rip + 3 + 4 + addr len ∧
      (z.isa.regs.get .rdx).toNat = n ∧ z.isa.regs.get .rcx = 0 := by
  let b := setCount.apply a
  let c := shift b
  have live : b.isa.stopped = false := start.live
  have setup : Path g i a [.tau, .tau] c := by
    refine .next (op := setCount.insn) (atPC (.head _)) ⟨start.live, by simp [setCount, Stub.Move.insn]⟩
      (setCount.correct i a start.live) (.next
        (op := .user ⟨.shift .shr .q (.reg .rcx) (.imm8 3), 4⟩)
        (atPC (.tail _ (.head _))) ⟨live, by simp⟩ ?_ (.done _))
    change effect _ i b = _
    simp [effect, step, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      c, shift, Cpu.advance]
    <;> rfl
  have q : (c.isa.regs.get .rcx).toNat = n/8 := by
    simp [c, shift, b, setCount, Stub.Move.apply, retire, Cpu.setReg, Cpu.setFlags,
      Cpu.advance, Cpu.getReg, Cpu.undefBit, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, count]
  obtain ⟨z, h, mem, empty, pc, active, final, regs⟩ :=
    repeated_state .copy .q len i c (atPC (.tail _ (.tail _ (.head _)))) live (n/8) q
  have rc : Ready c d s := ⟨live, start.df, by
    simpa [c, shift, b, setCount, Stub.Move.apply, retire, Cpu.advance, Cpu.setReg, Cpu.setFlags,
      Cpu.undefBit] using start.di, by
    simpa [c, shift, b, setCount, Stub.Move.apply, retire, Cpu.advance, Cpu.setReg, Cpu.setFlags,
      Cpu.undefBit] using start.si⟩
  have same : ∀ r, r ≠ .rcx → c.isa.regs.get r = a.isa.regs.get r := by
    intro r hr
    simp [c, shift, b, setCount, Stub.Move.apply, retire, Cpu.advance, Cpu.setReg, Cpu.setFlags,
      Cpu.undefBit, Ne.symm hr]
  have part := stage .q (n/8) rc safe active (fun r hd hs hc _ => regs r hc hd hs) final mem
  refine ⟨z, ?_, ⟨part.ready, fun r hd hs hc hx => (part.regs r hd hs hc hx).trans
    (same r hc), part.data, part.frame⟩, pc, ?_, empty⟩
  · rw [show n/8+3 = 2+(n/8+1) by omega]
    exact join (n := 2) setup h
  · rw [regs .rdx (by decide) (by decide) (by decide), same .rdx (by decide), count]

private def low (v : Val) := Value.trunc .d (Value.trunc .d v &&& Value.trunc .d 7)

private theorem low_nat (v : Val) : (low v).toNat = v.toNat % 8 := by
  rw [low, Value.trunc, show Value.trunc .d 7 = 7 by decide, Value.trunc,
    BitVec.and_assoc, BitVec.and_assoc, show 7 &&& Size.d.mask = 7 by decide,
    show Size.d.mask &&& 7 = 7 by decide, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

private def maskCount (a : State) :=
  let v := low (a.isa.regs.get .rdx)
  let (af, c) := a.isa.undefBit
  retire a (((c.setFlags (Flags.logic .d v af c.flags)).setReg .d .rdx v).advance 3)

private theorem low_zero (v : Val) :
    Value.isZero .d (low v) = true ↔ v.toNat % 8 = 0 := by
  rw [← low_nat, Value.isZero, low, Value.trunc_trunc, beq_iff_eq, ← BitVec.toNat_inj]
  rfl

/-- Take a conditional transfer only to a canonical destination. -/
private theorem branch {cc : Cc} {disp : Val} {len : Nat} {take : Prop} [Decidable take]
    (i : CpuId) (hit : (a.isa.rip.toNat, Insn.user ⟨.jcc cc disp, len⟩) ∈ g)
    (live : a.isa.stopped = false) (test : cc.eval a.isa.flags = true ↔ take)
    {dest : Val} (target : a.isa.rip + addr len + disp = dest) (valid : canonical dest = true) :
    Path g i a [.tau] (retire a (a.isa.setRip (if take then dest else a.isa.rip + addr len))) := by
  refine .next hit ⟨live, by simp⟩ ?_ (.done _)
  unfold addr at *
  simp [effect, step, live, test, Cpu.setRipChecked, target, valid]
  split <;> rfl

def tailLoop (j : Nat) : Loop := ⟨.copy, .b, .rdx, .d, 1, 2, j⟩

def tailOps (j : Nat) : List Insn :=
  .user ⟨.bin .and .d (.reg .rdx) (.imm 7), 3⟩ ::
    .user ⟨.jcc .e ((tailLoop j).exitPC 0), 2⟩ :: (tailLoop j).ops

/-- AND writes EDX and sets ZF. A zero remainder bypasses the counted
loop, which would otherwise decrement zero and wrap. -/
theorem remainder (j i : Nat) (hit : chain a.isa.rip (tailOps j) ⊆ g)
    (start : Ready a d s) (count : (a.isa.regs.get .rdx).toNat = n)
    (safe : Safe .copy d s (n%8))
    (back : canonical (a.isa.rip + 3 + 2) = true)
    (skip : canonical ((tailLoop j).exitPC (a.isa.rip + 3 + 2)) = true) :
    ∃ z, Path g i a (List.replicate (2 + n%8*3) .tau) z ∧ Copied a z d s (n%8) ∧
      z.isa.rip = (tailLoop j).exitPC (a.isa.rip + 3 + 2) ∧
      z.isa.regs.get .rcx = a.isa.regs.get .rcx := by
  let l := tailLoop j
  let b := maskCount a
  let pc := a.isa.rip + 3 + 2
  let c := retire b (b.isa.setRip (if n%8 = 0 then l.exitPC pc else pc))
  have live : b.isa.stopped = false := start.live
  have path : Path g i a [.tau, .tau] c := by
    refine .next (op := .user ⟨.bin .and .d (.reg .rdx) (.imm 7), 3⟩)
      (hit (.head _)) ⟨start.live, by simp⟩ (b := b) ?_
      (branch (a := b) (cc := .e) (disp := l.exitPC 0) (len := 2) (take := n%8 = 0) i
        (hit (.tail _ (.head _))) live ?_ ?_ skip)
    · simp [effect, step, start.live, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, b, maskCount, low, Cpu.advance] <;> rfl
    · exact count ▸ low_zero (a.isa.regs.get .rdx)
    · change pc + l.exitPC 0 = l.exitPC pc
      simp [Loop.exitPC, BitVec.add_assoc]
  have same : ∀ r, r ≠ .rdx → c.isa.regs.get r = a.isa.regs.get r := by
    intro r h
    simp [c, b, maskCount, retire, Cpu.setRip, Cpu.advance, Cpu.setReg, Cpu.setFlags,
      Cpu.undefBit, Ne.symm h]
  have rc : Ready c d s := ⟨live, start.df, (same .rdi (by decide)).trans start.di,
    (same .rsi (by decide)).trans start.si⟩
  have cnt : (l.count c).toNat = n%8 := by
    change (Value.trunc .d (Value.trunc .d (low (a.isa.regs.get .rdx)))).toNat = _
    rw [Value.trunc_trunc, low, Value.trunc_trunc, ← count, ← low_nat]
    rfl
  cases h : n%8 with
  | zero =>
    refine ⟨c, path, ⟨rc, fun r _ _ _ hx => same r hx, by simp, fun _ _ => rfl⟩, ?_,
      same .rcx (by decide)⟩
    change (if n%8 = 0 then l.exitPC pc else pc) = _
    rw [ite_eq_left h]
  | succ m =>
    have here : c.isa.rip = pc := ite_eq_right (by omega : ¬ n%8 = 0)
    obtain ⟨z, runLoop, mem, _, exit, active, final, regs⟩ :=
      l.counted_state (g := g) i c (by simp [Loop.valid, l, tailLoop])
        (by rw [here]; exact fun _ h => hit (.tail _ (.tail _ h)))
        (by rw [here]; exact back) live m (cnt.trans h)
    rw [h] at safe
    have part := stage .b (m+1) rc (by simpa [Size.bytes]) active (fun r hd hs _ hx => regs r hx hd hs) final mem
    simp only [Size.bytes, Nat.mul_one] at part
    exact ⟨z, join (n := 2) path runLoop,
      ⟨part.ready, fun r hd hs hc hx => (part.regs r hd hs hc hx).trans (same r hx),
       part.data, part.frame⟩, by rw [exit, here],
      (regs .rcx (by simp [l, tailLoop]) (by decide) (by decide)).trans (same .rcx (by decide))⟩

private def testDI (a : State) :=
  let (af, c) := a.isa.undefBit
  retire a ((c.setFlags (Flags.logic .d (low (a.isa.regs.get .rdi)) af c.flags)).advance 6)

private theorem test_zero (start : Ready a d s) :
    (testDI a).isa.flags.zf = true ↔ d%8 = 0 := by
  change Value.isZero .d (low (a.isa.regs.get .rdi)) = true ↔ _
  rw [low_zero, start.di, addr, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]

private def checkDI : Insn := .user ⟨.bin .test .d (.reg .rdi) (.imm 7), 6⟩

private theorem test_step (i : CpuId)
    (live : a.isa.stopped = false) : effect checkDI i a = (.tau, testDI a) := by
  simp [checkDI, effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, testDI, low, Cpu.advance] <;> rfl

private def peel : Loop := ⟨.copy, .b, .rdx, .q, 1, 3, 2⟩

def alignOps : List Insn :=
  [peel.body, peel.dec, checkDI, .user ⟨.jcc .ne (-12), 2⟩]

private theorem align_step (i : CpuId) (hit : chain a.isa.rip alignOps ⊆ g)
    (canon : canonical a.isa.rip = true) (start : Ready a d s)
    (count : (a.isa.regs.get .rdx).toNat = n) (pos : 0 < n)
    (safe : Safe .copy d s 1) :
    ∃ z, Path g i a [.tau, .tau, .tau, .tau] z ∧ Copied a z d s 1 ∧
      (z.isa.regs.get .rdx).toNat = n-1 ∧
      z.isa.rip = if (d+1)%8 ≠ 0 then a.isa.rip else a.isa.rip + 12 := by
  let b := peel.moved a
  let c := peel.decreased b
  let t := testDI c
  have active : b.isa.stopped = false := start.live
  have ok : peel.valid := by simp [peel, Loop.valid]
  have iter := peel.iteration a ok
  have regs : Keeps a c := by
    intro r hd hs _ hx
    simp [c, b, peel, Loop.decreased, Loop.moved, retire, Cpu.advance,
      Cpu.setFlags, Cpu.setReg, Kind.op, stringIter, Cpu.writeMem,
      Ne.symm hd, Ne.symm hs, Ne.symm hx]
  have part : Copied a c d s 1 := stage .b 1 start safe active regs iter.1 iter.2
  have test : Cc.ne.eval t.isa.flags = true ↔ (d+1)%8 ≠ 0 := by
    simp [Cc.eval, t, ← test_zero part.ready]
  have next : t.isa.rip + addr 2 = a.isa.rip + 12 := by
    change a.isa.rip + 1 + 3 + 6 + 2 = _
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have br := branch (a := t) (cc := .ne) (len := 2) (disp := -12) (g := g) i
    (hit (.tail _ (.tail _ (.tail _ (.head _))))) active test
    (by rw [next, BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]) canon
  let z := retire t (t.isa.setRip (if (d+1)%8 ≠ 0 then a.isa.rip else t.isa.rip + addr 2))
  have pc : z.isa.rip = if (d+1)%8 ≠ 0 then a.isa.rip else a.isa.rip + 12 := by
    rw [← next]; rfl
  have cnt : (peel.count a).toNat = n := by simp [peel, Loop.count, Cpu.getReg, count]
  have left := (peel.rank a ok (by omega)).1
  rw [cnt] at left
  have finish : peel.count (peel.finish a) = z.isa.regs.get .rdx := by
    change Value.trunc .q (z.isa.regs.get .rdx) = _
    simp
  rw [finish] at left
  refine ⟨z, .next (op := peel.body) (hit (.head _)) ⟨start.live, by simp [Loop.body]⟩
    (b := b) ?_ (.next (op := peel.dec) (hit (.tail _ (.head _)))
      ⟨active, by simp [Loop.dec]⟩ (b := c) ?_
      (.next (op := checkDI) (hit (.tail _ (.tail _ (.head _)))) ⟨active, by simp [checkDI]⟩
        (test_step i (a := c) active) br)),
    ⟨⟨active, part.ready.df, part.ready.di, part.ready.si⟩, part.regs, part.data, part.frame⟩, left, pc⟩
  · simp [Loop.body, effect, step, start.live, b, Loop.moved, Cpu.advance] <;> rfl
  · simp [Loop.dec, effect, step, active, c, Loop.decreased, Loop.count, Cpu.readOperand,
      Cpu.writeOperand, Cpu.advance] <;> rfl

/-- The distance to the next aligned destination is a decreasing rank.
It is used only after the size guard has established enough bytes. -/
theorem align (i : CpuId) (hit : chain a.isa.rip alignOps ⊆ g)
    (canon : canonical a.isa.rip = true) (start : Ready a d s)
    (count : (a.isa.regs.get .rdx).toNat = n)
    (k : Nat) (rank : d%8 + (k+1) = 8) (enough : k+1 ≤ n)
    (safe : Safe .copy d s (k+1)) :
    ∃ z, Path g i a (List.replicate ((k+1)*4) .tau) z ∧ Copied a z d s (k+1) ∧
      (z.isa.regs.get .rdx).toNat = n-(k+1) ∧ z.isa.rip = a.isa.rip + 12 := by
  induction k generalizing a d s n with
  | zero =>
    obtain ⟨z, path, part, cnt, exit⟩ := align_step i hit canon start count enough safe
    rw [ite_eq_right (by omega)] at exit
    exact ⟨z, path, part, cnt, exit⟩
  | succ k ih =>
    rw [show k+1+1 = 1+(k+1) by omega] at safe
    obtain ⟨first, rest⟩ := split safe
    obtain ⟨b, path, part, cnt, exit⟩ := align_step i hit canon start count (by omega) first
    rw [ite_eq_left (by omega)] at exit
    obtain ⟨z, path', part', left, last⟩ :=
      ih (by rw [exit]; exact hit) (by rw [exit]; exact canon) part.ready cnt
        (by omega) (by omega) rest
    rw [show k+1+1 = 1+(k+1) by omega, Nat.add_mul]
    exact ⟨z, join (n := 1*4) path path', part.append part' safe, by omega, by rw [last, exit]⟩

private def saveDst : Stub.Move := ⟨.q, .rax, .reg .rdi, 3⟩

private def compareSize (a : State) :=
  let c := a.isa
  retire a ((c.setFlags (Flags.sub .q (c.regs.get .rdx) 8 c.flags)).advance 4)

def entryOps : List Insn :=
  [saveDst.insn, .user ⟨.bin .cmp .q (.reg .rdx) (.imm 8), 4⟩, .user ⟨.jcc .b 20, 2⟩,
   checkDI, .user ⟨.jcc .e 12, 2⟩] ++ alignOps

def lead (d n : Nat) := if n < 8 then 0 else (8 - d%8)%8

def entryCost (d n : Nat) := if n < 8 then 3 else 5 + lead d n * 4

theorem entry (i : CpuId) (hit : chain a.isa.rip entryOps ⊆ g)
    (back : canonical (a.isa.rip + 17) = true)
    (skip : canonical (a.isa.rip + 29) = true)
    (start : Ready a d s) (count : (a.isa.regs.get .rdx).toNat = n)
    (safe : Safe .copy d s (lead d n)) :
    ∃ z, Path g i a (List.replicate (entryCost d n) .tau) z ∧
      Copied (saveDst.apply a) z d s (lead d n) ∧
      (z.isa.regs.get .rdx).toNat = n-lead d n ∧ z.isa.rip = a.isa.rip + 29 := by
  let b := saveDst.apply a
  let c := compareSize b
  let t := retire c (c.isa.setRip (if n < 8 then a.isa.rip + 29 else c.isa.rip + addr 2))
  have live : b.isa.stopped = false := start.live
  have same : ∀ r, r ≠ .rax → b.isa.regs.get r = a.isa.regs.get r := by
    intro r hr
    simp [b, saveDst, Stub.Move.apply, retire, Cpu.advance, Cpu.setReg, Ne.symm hr]
  have rt : Ready t d s := ⟨live, start.df, (same .rdi (by decide)).trans start.di,
    (same .rsi (by decide)).trans start.si⟩
  have cnt : (t.isa.regs.get .rdx).toNat = n :=
    (congrArg BitVec.toNat (same .rdx (by decide))).trans count
  have small : Cc.b.eval c.isa.flags = true ↔ n < 8 := by
    change Flags.subCF .q (b.isa.regs.get .rdx) 8 = true ↔ _
    simp [Flags.subCF, Value.uval, same .rdx (by decide), count]
  have pc : c.isa.rip + addr 2 = a.isa.rip + 9 := by
    change a.isa.rip + 3 + 4 + 2 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have first : Path g i a [.tau, .tau, .tau] t := by
    refine .next (op := saveDst.insn) (hit (.head _)) ⟨start.live, by simp [saveDst, Stub.Move.insn]⟩
      (saveDst.correct i a start.live) (.next
        (op := .user ⟨.bin .cmp .q (.reg .rdx) (.imm 8), 4⟩) (hit (.tail _ (.head _)))
        ⟨live, by simp⟩ (b := c) ?_
        (branch (a := c) (cc := .b) (disp := 20) (len := 2) i (hit (.tail _ (.tail _ (.head _))))
          live small (by rw [pc, BitVec.add_assoc]; rfl) skip))
    change effect _ i b = _
    simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      c, compareSize, Cpu.advance] <;> rfl
  by_cases h : n < 8
  · rw [entryCost, lead, ite_eq_left h, ite_eq_left h]
    exact ⟨t, first, ⟨rt, fun _ _ _ _ _ => rfl, by simp, fun _ _ => rfl⟩, cnt, ite_eq_left h⟩
  have here : t.isa.rip = c.isa.rip + addr 2 := ite_eq_right h
  let u := testDI t
  let v := retire u (u.isa.setRip (if d%8 = 0 then a.isa.rip + 29 else u.isa.rip + addr 2))
  have next : u.isa.rip + addr 2 = a.isa.rip + 17 := by
    change t.isa.rip + 6 + 2 = _
    rw [here, pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have second : Path g i t [.tau, .tau] v := by
    refine .next (op := checkDI) (by rw [here]; exact hit (.tail _ (.tail _ (.tail _ (.head _)))))
      ⟨live, by simp [checkDI]⟩ (test_step i rt.live) (branch (a := u) (cc := .e) (disp := 12)
        (len := 2) i ?_ live (test_zero rt) (by rw [next, BitVec.add_assoc]; rfl) skip)
    change ((t.isa.rip + 6).toNat, _) ∈ g
    rw [here]
    exact hit (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have path := join (n := 3) (m := 2) first second
  rw [entryCost, ite_eq_right h]
  by_cases aligned : d%8 = 0
  · rw [show lead d n = 0 by simp [lead, h, aligned]]
    exact ⟨v, path, ⟨⟨live, rt.df, rt.di, rt.si⟩, fun _ _ _ _ _ => rfl, by simp,
      fun _ _ => rfl⟩, cnt, ite_eq_left aligned⟩
  have beginLoop : v.isa.rip = u.isa.rip + addr 2 := ite_eq_right aligned
  have body : chain v.isa.rip alignOps ⊆ g := by
    rw [beginLoop]
    change chain (t.isa.rip + 6 + 2) _ ⊆ g
    rw [here]
    exact fun _ e => hit (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ e)))))
  have k : lead d n = 7-d%8+1 := by rw [lead, ite_eq_right h]; omega
  rw [k] at safe ⊢
  obtain ⟨z, runLoop, part, left, last⟩ := align i body (by rw [beginLoop, next]; exact back)
    (show Ready v d s from ⟨live, rt.df, rt.di, rt.si⟩) cnt (7-d%8) (by omega) (by omega) safe
  exact ⟨z, join path runLoop, ⟨part.ready, part.regs, part.data, part.frame⟩,
    left, by rw [last, beginLoop, next, BitVec.add_assoc]; rfl⟩

open Overlap

structure Layout where
  repLen : Nat
  jumpLen : Nat
  deriving Repr

def Layout.tailPC (l : Layout) (pc : Val) := pc + 29 + 3 + 4 + addr l.repLen
def Layout.retPC (l : Layout) (pc : Val) := (tailLoop l.jumpLen).exitPC (l.tailPC pc + 3 + 2)

def Layout.graph (l : Layout) (pc : Val) : Graph :=
  chain pc entryOps ++ chain (pc+29) (bulkOps l.repLen) ++
    chain (l.tailPC pc) (tailOps l.jumpLen) ++ [((l.retPC pc).toNat, .user ⟨.ret, 1⟩)]

def Layout.valid (l : Layout) (pc : Val) : Bool :=
  canonical (pc+17) && canonical (pc+29) && canonical (l.tailPC pc + 3 + 2) &&
    canonical (l.retPC pc)

def cost (d n : Nat) :=
  let left := n - lead d n
  entryCost d n + (left/8 + 3) + (2 + left%8 * 3) + 1

/-- Both directions have the same observable byte and call/return contract.
Only scratch registers and the two cursors are excluded from the frame. -/
structure Returned (a z : State) : Prop where
  copied : Backward.Copied (dst a) (src a) (count a) a.isa.mem z.isa.mem
  live : z.isa.stopped = false
  pc : z.isa.rip = saved a
  sp : z.isa.regs.get .rsp = a.isa.regs.get .rsp + 8
  value : z.isa.regs.get .rax = dst a
  clear : z.isa.flags.df = false
  empty : z.isa.regs.get .rcx = 0
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rsp →
    z.isa.regs.get r = a.isa.regs.get r

private theorem finish (i : CpuId)
    (hit : (b.isa.rip.toNat, Insn.user ⟨.ret, 1⟩) ∈ g)
    (part : Copied (saveDst.apply a) b (dst a).toNat (src a).toNat (count a))
    (empty : b.isa.regs.get .rcx = 0) (slot : Protected a) (canon : canonical (saved a) = true) :
    Path g i b [.tau] (Stub.popReturn b) ∧ Returned a (Stub.popReturn b) := by
  have sp : b.isa.regs.get .rsp = a.isa.regs.get .rsp :=
    part.regs .rsp (by decide) (by decide) (by decide) (by decide)
  have target : saved b = saved a := by
    unfold saved
    rw [sp]
    apply Mem.readN_congr
    intro j hj
    exact part.frame _ (slot _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have value : b.isa.regs.get .rax = dst a := by
    rw [part.regs .rax (by decide) (by decide) (by decide) (by decide)]
    simp [saveDst, Stub.Move.apply, retire, Cpu.advance, Cpu.setReg, Cpu.getReg, dst]
  refine ⟨Stub.leafReturn i b hit part.ready.live (show canonical (saved b) = true by rwa [target]),
    ⟨?_, part.frame⟩, part.ready.live, target, congrArg (· + 8) sp, value, part.ready.df, empty, ?_⟩
  · intro j hj
    simpa [addr, BitVec.ofNat_add, Stub.popReturn, Cpu.setRip, saveDst,
      Stub.Move.apply, retire, Cpu.advance, Cpu.setReg]
      using part.data j hj
  · intro r ax cx di si dx rsp
    have eq := part.regs r di si cx dx
    cases r <;> first | contradiction | exact eq

theorem execute (l : Layout) (i : CpuId) (a : State)
    (hit : l.graph a.isa.rip ⊆ g) (valid : l.valid a.isa.rip = true)
    (live : a.isa.stopped = false) (df : a.isa.flags.df = false)
    (safe : Safe .copy (dst a).toNat (src a).toNat (count a))
    (slot : Protected a) (canon : canonical (saved a) = true) :
    ∃ z, Path g i a (List.replicate (cost (dst a).toNat (count a)) .tau) z ∧ Returned a z := by
  simp only [Layout.graph, List.append_subset] at hit
  obtain ⟨⟨⟨head, mid⟩, tail⟩, ret⟩ := hit
  simp only [Layout.valid, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨back, skip⟩, loopPC⟩, retPC⟩ := valid
  let d := (dst a).toNat
  let s := (src a).toNat
  let n := count a
  let k := lead d n
  let m := n-k
  have rk : k ≤ n := by unfold k lead; split <;> omega
  have eq : n = k + (m/8*8 + m%8) := by unfold m; omega
  have spans : Safe .copy d s (k + (m/8*8 + m%8)) := by rw [← eq]; exact safe
  obtain ⟨front, rest⟩ := split spans
  obtain ⟨wide, narrow⟩ := split rest
  obtain ⟨b, path, first, left, pc⟩ := entry i head back skip
    (show Ready a d s from ⟨live, df, by simp [d, dst, addr], by simp [s, src, addr]⟩) rfl front
  obtain ⟨c, path', second, pc', left', empty⟩ :=
    bulk (g := g) l.repLen i (by rw [pc]; exact mid) first.ready left wide
  have base : c.isa.rip = l.tailPC a.isa.rip := by rw [pc', pc]; rfl
  obtain ⟨u, path'', third, last, zero⟩ := remainder (g := g) l.jumpLen i
    (by rw [base]; exact tail) second.ready left' narrow
    (by rw [base]; exact loopPC) (by rw [base]; exact retPC)
  have all : Copied (saveDst.apply a) u d s (k + (m/8*8 + m%8)) := first.append (second.append third rest) spans
  rw [← eq] at all
  obtain ⟨pop, result⟩ := finish (g := g) i (by rw [last, base]; exact ret (.head _))
    all (zero.trans empty) slot canon
  exact ⟨_, join (m := 1) (join (join path path') path'') pop, result⟩

open Solver.Machine.Image Artifact

/-- Only propose layouts whose complete instruction chain, lengths,
branch displacements and canonical branch targets replay. -/
def propose (pc : Nat) (xs : Chunks) : Option Layout := do
  let g ← lift (layout pc xs)
  let some (_, Insn.user ⟨.repstrop .., repLen⟩) := g[11]? | none
  let some (_, Insn.user ⟨.jcc .ne _, jumpLen⟩) := g[16]? | none
  let l : Layout := ⟨repLen, jumpLen⟩
  guard (l.valid (addr pc) && decide (g = l.graph (addr pc)))
  return l

def LinkedCopy (f : File) (pc : Nat) (l : Layout) (xs : Chunks) : Prop :=
  lift (layout pc xs) = some (l.graph (addr pc)) ∧ l.valid (addr pc) = true ∧
  ∃ img, parse f.bytes false = some img ∧
    (∀ before, Bound (layout pc xs) (load img before)) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ (i : CpuId),
      let a : State := (s.cpus i).arch
      a.isa.rip.toNat = pc → a.isa.stopped = false → a.isa.flags.df = false →
      Safe .copy (dst a).toNat (src a).toNat (count a) → Protected a → canonical (saved a) = true →
      ∃ t, Steps (machine p (fromBytes (layout pc xs))) s
        (List.replicate (cost (dst a).toNat (count a)) .tau) t ∧ Returned a (t.cpus i).arch

theorem linkedCopy {f : File} {img : Image} {r : Mapping} {pc : Nat} {l : Layout} {xs : Chunks}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten)
    (decoded : lift (layout pc xs) = some (l.graph (addr pc)))
    (targets : l.valid (addr pc) = true) : LinkedCopy f pc l xs := by
  obtain ⟨im, parseEq, bound⟩ := installed parsed valid mem extent raw rfl
  refine ⟨decoded, targets, im, parseEq, bound, ?_⟩
  intro before p s loadEq i a start live df safe slot canon
  have rip : a.isa.rip = addr pc := by simp [addr, ← start]
  obtain ⟨z, path, result⟩ := execute (g := l.graph (addr pc)) l i a
    (by rw [rip]; exact List.Subset.refl _) (by rwa [rip]) live df safe slot canon
  obtain ⟨t, run, eq⟩ := path.steps decoded s (loadEq.symm ▸ bound before) rfl
  exact ⟨t, run, eq.symm ▸ result⟩

end Solver.Binary.Transfer.Forward
