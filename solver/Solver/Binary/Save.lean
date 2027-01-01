import Solver.Binary.MemLoop
import Solver.Binary.SyscallStub
import Solver.Binary.Artifact

/-! Save a register record and a continuation, then return zero. Addresses
and field offsets are modular. The saved words may be unaligned. -/
namespace Solver.Binary.Save
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

abbrev Words := List (Val × Val)

def write (base : Val) (m : Mem) : Words → Mem
  | [] => m
  | (off, v) :: ws => write base (m.writeSize .q (base + off) v) ws

def Outside (base q : Val) (offsets : List Val) : Prop :=
  ∀ off ∈ offsets, q ∉ Mem.span .q (base + off)

/-- Test both modular distances to catch overlaps across address zero. -/
def Separate (x y : Val) : Prop := 8 ≤ (x - y).toNat ∧ 8 ≤ (y - x).toNat

private theorem disjoint {x y : Val} (h : Separate x y) {j k : Nat}
    (hj : j < 8) (hk : k < 8) :
    y + BitVec.ofNat 64 k ≠ x + BitVec.ofNat 64 j := by
  intro eq
  have dist (a b : Val) (u v : Nat) (small : u < 8) (le : v ≤ u)
      (same : a + BitVec.ofNat 64 u = b + BitVec.ofNat 64 v) :
      (b - a).toNat < 8 := by
    have delta : b = a + BitVec.ofNat 64 (u - v) := by
      apply (BitVec.add_left_inj (BitVec.ofNat 64 v)).mp
      rw [← same, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel le]
    rw [delta, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  rcases Nat.le_total j k with le | le
  · exact Nat.not_lt_of_le h.1 (dist y x k j hk le eq)
  · exact Nat.not_lt_of_le h.2 (dist x y j k hj le eq.symm)

instance (x y : Val) : Decidable (Separate x y) := by unfold Separate; infer_instance

theorem frame (base q : Val) (m : Mem) (ws : Words) (out : Outside base q (ws.map Prod.fst)) :
    (write base m ws).read q = m.read q := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [write, ih _ (fun x h => out x (.tail _ h))]
    apply Transfer.frame 1 ⟨.fill, .q, false, base + w.1, 0, w.2⟩ m
    simpa only [Transfer.writes, List.append_nil] using out w.1 (.head _)

theorem readWord (base : Val) (m : Mem) (ws : Words)
    (apart : (ws.map Prod.fst).Pairwise Separate) (w : Val × Val) (mem : w ∈ ws) :
    (write base m ws).readSize .q (base + w.1) = w.2 := by
  induction ws generalizing m with
  | nil => contradiction
  | cons hd ws ih =>
    rw [List.map_cons, List.pairwise_cons] at apart
    rw [write]
    rcases List.mem_cons.mp mem with rfl | h
    · refine Eq.trans ?_ (readBack m (base + w.1) w.2)
      apply Mem.readN_congr
      intro j hj
      apply frame
      intro x hx hit
      obtain ⟨k, hk, eq⟩ := List.mem_map.mp hit
      rw [BitVec.add_assoc, BitVec.add_assoc] at eq
      exact disjoint (apart.1 x hx) hj (List.mem_range.mp hk) ((BitVec.add_right_inj _).mp eq)
    · exact ih _ apart.2 h

structure Slot where
  off : Val
  len : Nat

abbrev Fields := List (GPR × Slot)

structure Layout where
  base : GPR
  tmp : GPR
  sp : Slot
  pc : Slot
  leaLen : Nat
  loadLen : Nat
  xorLen : Nat

def store (base r : GPR) (s : Slot) : Insn :=
  .user ⟨.mov .q (.mem {base := some base, disp := s.off}) (.reg r), s.len⟩

def Layout.ops (l : Layout) (fs : Fields) : List Insn :=
  fs.map (fun f => store l.base f.1 f.2) ++
  [.user ⟨.lea .q l.tmp {base := some .rsp, disp := 8}, l.leaLen⟩,
   store l.base l.tmp l.sp,
   .user ⟨.mov .q (.reg l.tmp) (.mem {base := some .rsp}), l.loadLen⟩,
   store l.base l.tmp l.pc,
   .user ⟨.bin .xor .d (.reg .rax) (.reg .rax), l.xorLen⟩,
   .user ⟨.ret, 1⟩]

def saved (a : State) := a.isa.readMem .q (a.isa.regs.get .rsp)

def Layout.words (l : Layout) (fs : Fields) (a : State) : Words :=
  fs.map (fun f => (f.2.off, a.isa.regs.get f.1)) ++
    [(l.sp.off, a.isa.regs.get .rsp + 8), (l.pc.off, saved a)]

def Layout.offsets (l : Layout) (fs : Fields) :=
  fs.map (fun f => f.2.off) ++ [l.sp.off, l.pc.off]

def Protected (l : Layout) (fs : Fields) (a : State) : Prop :=
  ∀ off ∈ l.offsets fs, Separate (a.isa.regs.get .rsp) (a.isa.regs.get l.base + off)

structure Returned (l : Layout) (a z : State) : Prop where
  live : z.isa.stopped = false
  pc : z.isa.rip = saved a
  sp : z.isa.regs.get .rsp = a.isa.regs.get .rsp + 8
  zero : z.isa.regs.get .rax = 0
  regs : ∀ r, l.tmp ≠ r → GPR.rax ≠ r → GPR.rsp ≠ r → z.isa.regs.get r = a.isa.regs.get r

private theorem preserved (m : Mem) (sp base off v : Val)
    (safe : Separate sp (base + off)) :
    (m.writeSize .q (base + off) v).readSize .q sp = m.readSize .q sp := by
  apply Mem.readN_congr
  intro j hj
  apply frame base _ m [(off, v)]
  simp only [Outside, List.map_cons, List.map_nil, List.mem_singleton, forall_eq]
  intro hit
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp hit
  exact disjoint safe hj (List.mem_range.mp hk) eq

private theorem put (base r : GPR) (s : Slot) (i : CpuId) (a : State)
    (live : a.isa.stopped = false) :
    effect (store base r s) i a = (.tau, retire a ((a.isa.writeMem .q
      (a.isa.regs.get base + s.off) (a.isa.regs.get r)).advance s.len)) := by
  simp [store, effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Ea.addr, Ea.offset, Cpu.advance, Cpu.setRip]

private theorem finish {g : Graph} (l : Layout) (i : CpuId) (a : State)
    (hit : chain a.isa.rip (l.ops []) ⊆ g) (live : a.isa.stopped = false)
    (base : l.tmp ≠ l.base) (stack : l.tmp ≠ .rsp)
    (safe : Protected l [] a) (valid : canonical (saved a) = true) :
    ∃ z, Path g i a (List.replicate 6 .tau) z ∧ Returned l a z ∧
      z.isa.mem = write (a.isa.regs.get l.base) a.isa.mem (l.words [] a) := by
  let ptr := a.isa.regs.get l.base
  let sp := a.isa.regs.get .rsp
  let b := retire a ((a.isa.setReg .q l.tmp (sp + 8)).advance l.leaLen)
  let c := retire b ((b.isa.writeMem .q (ptr + l.sp.off) (sp + 8)).advance l.sp.len)
  let d := retire c ((c.isa.setReg .q l.tmp (saved a)).advance l.loadLen)
  let e := retire d ((d.isa.writeMem .q (ptr + l.pc.off) (saved a)).advance l.pc.len)
  let u := e.isa.undefBit
  let logic := u.2.setFlags (Flags.logic .d 0 u.1 u.2.flags)
  let x := retire e ((logic.setReg .d .rax 0).advance l.xorLen)
  have hsp : b.isa.regs.get .rsp = sp := Regs.get_set_ne _ _ _ _ stack
  have hb : b.isa.regs.get l.base = ptr := Regs.get_set_ne _ _ _ _ base
  have hd : d.isa.regs.get l.base = ptr := (Regs.get_set_ne _ _ _ _ base).trans hb
  have hc : c.isa.mem.readSize .q sp = saved a :=
    preserved a.isa.mem sp ptr l.sp.off (sp + 8) (safe _ (.head _))
  have hx : x.isa.regs.get .rsp = sp := by
    change (d.isa.regs.set .rax 0).get .rsp = sp
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact (Regs.get_set_ne _ _ _ _ stack).trans hsp
  have ret : saved x = saved a := by
    unfold saved
    rw [hx]
    exact (preserved c.isa.mem sp ptr l.pc.off (saved a) (safe _ (.tail _ (.head _)))).trans hc
  refine ⟨Stub.popReturn x, ?_, ⟨live, ret, congrArg (· + 8) hx, rfl, ?_⟩, rfl⟩
  · simp only [Layout.ops, List.map_nil, List.nil_append, chain, List.cons_subset] at hit
    obtain ⟨lea, saveSP, load, savePC, zero, pop, _⟩ := hit
    refine .next lea ⟨live, by simp⟩ (b := b) ?_ ?_
    · simp [effect, step, live, Ea.offset, Cpu.advance, Cpu.setRip, b, sp]
    refine .next saveSP ⟨live, by simp [store]⟩ (b := c) ?_ ?_
    · rw [put _ _ _ _ b live, hb, show b.isa.regs.get l.tmp = sp + 8 from Regs.get_set_same ..]
    refine .next load ⟨live, by simp⟩ (b := d) ?_ ?_
    · have hs : c.isa.regs.get .rsp = sp := hsp
      have active : c.isa.stopped = false := live
      simp [effect, step, active, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
        Ea.addr, Ea.offset, Cpu.readMem, hs, hc, d, Cpu.advance, Cpu.setRip]
    refine .next savePC ⟨live, by simp [store]⟩ (b := e) ?_ ?_
    · rw [put _ _ _ _ d live, hd, show d.isa.regs.get l.tmp = saved a from Regs.get_set_same ..]
    refine .next zero ⟨live, by simp⟩ (b := x) ?_
      (Stub.leafReturn i x pop live (ret.symm ▸ valid : canonical (saved x) = true))
    have active : e.isa.stopped = false := live
    simp [effect, step, active, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Value.trunc, x, logic, u, Cpu.advance, Cpu.setRip]
  · intro r tmp ax rsp
    simp only [Stub.popReturn, retire, Cpu.setRip, Cpu.setReg, Regs.get_set_ne _ _ _ _ rsp,
      x, Cpu.advance, logic, Cpu.setFlags, u, Cpu.undefBit, Regs.get_set_ne _ _ _ _ ax, e, d,
      Cpu.writeMem, Regs.get_set_ne _ _ _ _ tmp, c, b]

theorem execute {g : Graph} (l : Layout) (fs : Fields) (i : CpuId) (a : State)
    (hit : chain a.isa.rip (l.ops fs) ⊆ g) (live : a.isa.stopped = false)
    (base : l.tmp ≠ l.base) (stack : l.tmp ≠ .rsp)
    (safe : Protected l fs a) (valid : canonical (saved a) = true) :
    ∃ z, Path g i a (List.replicate (fs.length + 6) .tau) z ∧ Returned l a z ∧
      z.isa.mem = write (a.isa.regs.get l.base) a.isa.mem (l.words fs a) := by
  induction fs generalizing a with
  | nil => exact finish l i a hit live base stack safe valid
  | cons f fs ih =>
    let b := retire a ((a.isa.writeMem .q (a.isa.regs.get l.base + f.2.off)
      (a.isa.regs.get f.1)).advance f.2.len)
    have h : saved b = saved a :=
      preserved a.isa.mem _ (a.isa.regs.get l.base) f.2.off (a.isa.regs.get f.1) (safe _ (.head _))
    have safe' : Protected l fs b := fun x hx => safe x (.tail _ hx)
    obtain ⟨z, path, post, mem⟩ := ih b (fun _ h => hit (.tail _ h)) live safe' (h.symm ▸ valid)
    rw [List.length_cons, Nat.succ_add, List.replicate_succ]
    refine ⟨z, .next (hit (.head _)) ⟨live, by simp [store]⟩ (put _ _ _ _ _ live) path,
      ⟨post.live, post.pc.trans h, post.sp, post.zero, post.regs⟩, ?_⟩
    rw [mem, Layout.words, h]
    rfl

def Valid (pc : Nat) (xs : Control.Body) (l : Layout) (fs : Fields) : Prop :=
  l.tmp ≠ l.base ∧ l.tmp ≠ .rsp ∧ (l.offsets fs).Pairwise Separate ∧
  lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) (l.ops fs))

instance (pc : Nat) (xs : Control.Body) (l : Layout) (fs : Fields) :
    Decidable (Valid pc xs l fs) := by unfold Valid; infer_instance

private def field (base : GPR) : Insn → Option (GPR × Slot)
  | .user ⟨.mov .q (.mem ea) (.reg r false), len⟩ => do
    guard (ea.base == some base)
    return (r, ⟨ea.disp, len⟩)
  | _ => none

/-- Recover operands and lengths from the proposal. Valid rechecks all
address components, including index, segment and signed displacement. -/
def propose (pc : Nat) (xs : Control.Body) : Option (Layout × Fields) := do
  let ops := (← lift (layout pc xs)).map Prod.snd
  let [_, .user ⟨_, xorLen⟩, .user ⟨.mov .q (.mem dst) _, pcLen⟩, .user ⟨_, loadLen⟩,
       .user ⟨.mov .q (.mem sp) _, spLen⟩, .user ⟨.lea .q tmp _, leaLen⟩] :=
    ops.reverse.take 6 | none
  let base ← dst.base
  let fs ← (ops.take (ops.length - 6)).mapM (field base)
  let l : Layout := ⟨base, tmp, ⟨sp.disp, spLen⟩, ⟨dst.disp, pcLen⟩, leaLen, loadLen, xorLen⟩
  guard (decide (Valid pc xs l fs))
  return (l, fs)

open Solver.Machine.Image Artifact

def Runs (pc : Nat) (xs : Control.Body) (l : Layout) (fs : Fields) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)),
      s.memory = m → ∀ (i : CpuId),
      let a : State := (s.cpus i).arch
      let ptr := a.isa.regs.get l.base
      a.isa.rip.toNat = pc → a.isa.stopped = false →
      Protected l fs a → canonical (saved a) = true →
      ∃ t, Steps (machine p (fromBytes (layout pc xs))) s (List.replicate (fs.length + 6) .tau) t ∧
        let z : State := (t.cpus i).arch
        Returned l a z ∧
        (∀ w ∈ l.words fs a, z.isa.mem.readSize .q (ptr + w.1) = w.2) ∧
        ∀ q, Outside ptr q (l.offsets fs) → z.isa.mem.read q = a.isa.mem.read q

theorem runs {pc xs l fs} (ok : Valid pc xs l fs) {m : PhysicalMemory}
    (bound : Bound (layout pc xs) m) : Runs pc xs l fs m := by
  intro p s loadEq i a ptr start live safe canon
  obtain ⟨base, stack, apart, decoded⟩ := ok
  have hit : chain a.isa.rip (l.ops fs) ⊆ chain (BitVec.ofNat 64 pc) (l.ops fs) := by
    simp [← start]
  obtain ⟨z, path, post, data⟩ := execute l fs i a hit live base stack safe canon
  obtain ⟨t, run, eq⟩ := path.steps decoded s (loadEq.symm ▸ bound) rfl
  refine ⟨t, run, ?_⟩
  have offsets : (l.words fs a).map Prod.fst = l.offsets fs := by
    simp [Layout.words, Layout.offsets, Function.comp_def]
  rw [eq]
  refine ⟨post, ?_, ?_⟩
  · rw [data]
    exact readWord ptr _ _ (offsets.symm ▸ apart)
  · rw [data, ← offsets]
    exact fun q => frame ptr q _ _

def Linked (f : File) (pc : Nat) (xs : Control.Body) (l : Layout) (fs : Fields) : Prop :=
  Valid pc xs l fs ∧
  ∃ img, parse f.bytes false = some img ∧
    (∀ before, Bound (layout pc xs) (load img before)) ∧
    ∀ before, Runs pc xs l fs (load img before)

theorem linked {f : File} {img : Image} {r : Mapping} {pc : Nat} {xs : Control.Body}
    {l : Layout} {fs : Fields}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten)
    (ok : Valid pc xs l fs) : Linked f pc xs l fs := by
  obtain ⟨im, parseEq, bound⟩ := installed parsed valid mem extent raw rfl
  exact ⟨ok, im, parseEq, bound, fun before => runs ok (bound before)⟩

end Solver.Binary.Save
