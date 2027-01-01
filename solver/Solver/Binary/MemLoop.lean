import Solver.Binary.BlockLift

/-! Sequential string transfers. Address arithmetic is modulo 2^64. The
footprint includes writes that leave the value unchanged. A snapshot copy
needs only that earlier writes miss later reads, allowing ordered overlap. -/
namespace Solver.Binary.Transfer
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

inductive Kind where
  | copy | fill
  deriving Repr, DecidableEq

def Kind.op : Kind → StringOp
  | .copy => .movs
  | .fill => .stos

structure Plan where
  kind : Kind
  size : Size
  back : Bool
  dst : Val
  src : Val
  value : Val

def plan (k : Kind) (sz : Size) (c : Cpu) : Plan :=
  ⟨k, sz, c.flags.df, c.regs.get .rdi, c.regs.get .rsi, c.getReg sz .rax⟩

def Plan.next (p : Plan) : Plan :=
  let width := BitVec.ofNat 64 p.size.bytes
  let d := if p.back then 0 - width else width
  { p with dst := p.dst + d, src := if p.kind = .copy then p.src + d else p.src }

def Plan.put (p : Plan) (source m : Mem) : Mem :=
  let v := match p.kind with
    | .copy => source.readSize p.size p.src
    | .fill => p.value
  m.writeSize p.size p.dst v

def run : Nat → Plan → Mem → Mem
  | 0, _, m => m
  | n+1, p, m => run n p.next (p.put m m)

def writes : Nat → Plan → List Val
  | 0, _ => []
  | n+1, p => Mem.span p.size p.dst ++ writes n p.next

def reads : Nat → Plan → List Val
  | 0, _ => []
  | n+1, p =>
    (if p.kind = .copy then Mem.span p.size p.src else []) ++ reads n p.next

theorem write_count (n : Nat) (p : Plan) : (writes n p).length = n * p.size.bytes := by
  induction n generalizing p with
  | zero => simp [writes]
  | succ n ih => simp [writes, ih, Plan.next, Nat.succ_mul, Nat.add_comm]

private theorem span_succ (a : Val) (n : Nat) :
    (List.range (n+1)).map (fun j => a + BitVec.ofNat 64 j) =
      a :: (List.range n).map (fun j => a + 1 + BitVec.ofNat 64 j) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Nat.succ_eq_add_one, BitVec.ofNat_add]
  ac_rfl

private theorem keys (n : Nat) (a v : Val) (m : Mem) :
    (m.writeN a v n).bytes.map Prod.fst =
      ((List.range n).map fun j => a + BitVec.ofNat 64 j).reverse ++ m.bytes.map Prod.fst := by
  induction n generalizing a v m with
  | zero => simp [Mem.writeN]
  | succ n ih =>
    rw [Mem.writeN, ih, span_succ]
    simp [Mem.write]

/-- Exact ordered destination ranges in the ISA memory write log. -/
theorem footprint (n : Nat) (p : Plan) (m : Mem) :
    (run n p m).bytes.map Prod.fst = (writes n p).reverse ++ m.bytes.map Prod.fst := by
  induction n generalizing p m with
  | zero => simp [run, writes]
  | succ n ih =>
    rw [run, ih]
    simp [Plan.put, Mem.writeSize, keys, writes, Mem.span]

private theorem frameN (n : Nat) (a v q : Val) (m : Mem)
    (outside : q ∉ (List.range n).map (fun j => a + BitVec.ofNat 64 j)) :
    (m.writeN a v n).read q = m.read q := by
  induction n generalizing a v m with
  | zero => rfl
  | succ n ih =>
    rw [span_succ, List.mem_cons, not_or] at outside
    rw [Mem.writeN, ih _ _ _ outside.2, Mem.read_write_ne _ _ _ _ outside.1]

theorem frame (n : Nat) (p : Plan) (m : Mem) (q : Val) (outside : q ∉ writes n p) :
    (run n p m).read q = m.read q := by
  induction n generalizing p m with
  | zero => rfl
  | succ n ih =>
    rw [writes, List.mem_append, not_or] at outside
    rw [run, ih _ _ outside.2]
    exact frameN _ _ _ _ _ outside.1

def Apart (xs ys : List Val) : Prop := ∀ ⦃a⦄, a ∈ xs → a ∈ ys → False

def Ordered : Nat → Plan → Prop
  | 0, _ => True
  | n+1, p => Apart (Mem.span p.size p.dst) (reads n p.next) ∧ Ordered n p.next

theorem disjoint_ordered (n : Nat) (p : Plan) (apart : Apart (writes n p) (reads n p)) :
    Ordered n p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    rw [writes, reads] at apart
    exact ⟨fun _ h k => apart (List.mem_append_left _ h) (List.mem_append_right _ k),
      ih _ (fun _ h k => apart (List.mem_append_right _ h) (List.mem_append_right _ k))⟩

def snapshot (initial : Mem) : Nat → Plan → Mem → Mem
  | 0, _, m => m
  | n+1, p, m => snapshot initial n p.next (p.put initial m)

theorem ordered_copy (n : Nat) (p : Plan) (m initial : Mem) (safe : Ordered n p)
    (same : ∀ q ∈ reads n p, m.read q = initial.read q) :
    run n p m = snapshot initial n p m := by
  induction n generalizing p m with
  | zero => rfl
  | succ n ih =>
    rw [reads] at same
    have eq : p.put m m = p.put initial m := by
      unfold Plan.put
      cases hk : p.kind with
      | fill => rfl
      | copy =>
        simp only [hk, ↓reduceIte] at same
        have rd : m.readSize p.size p.src = initial.readSize p.size p.src :=
          Mem.readN_congr _ _ _ _ fun j hj =>
            same _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
        rw [rd]
    rw [run, snapshot, eq]
    apply ih _ _ safe.2
    intro q hq
    refine Eq.trans ?_ (same _ (List.mem_append_right _ hq))
    exact frameN _ _ _ _ _ (fun h => safe.1 h hq)

def repOp (k : Kind) (sz : Size) (len : Nat) : Insn :=
  .user ⟨.repstrop .rep k.op sz, len⟩

def tick (k : Kind) (sz : Size) (c : Cpu) : Cpu :=
  (stringIter k.op sz c).setReg .q .rcx (c.regs.get .rcx - 1)

theorem progress (k : Kind) (sz : Size) (c : Cpu) (pos : 0 < (c.regs.get .rcx).toNat) :
    ((tick k sz c).regs.get .rcx).toNat = (c.regs.get .rcx).toNat - 1 :=
  BitVec.toNat_sub_of_le (show (1 : Val) ≤ c.regs.get .rcx from BitVec.le_def.mpr pos)

def Plan.after : Nat → Plan → Plan
  | 0, p => p
  | n+1, p => after n p.next

/-- Expose the live exit and pointer state so a subsequent instruction can
be proved from this same path, including when the initial count is zero. -/
theorem repeated_state {g : Graph} (k : Kind) (sz : Size) (len i : Nat) (a : State)
    (atPC : (a.isa.rip.toNat, repOp k sz len) ∈ g) (live : a.isa.stopped = false)
    (n : Nat) (count : (a.isa.regs.get .rcx).toNat = n) :
    ∃ z, Path g i a (List.replicate (n+1) .tau) z ∧
      z.isa.mem = run n (plan k sz a.isa) a.isa.mem ∧ z.isa.regs.get .rcx = 0 ∧
      z.isa.rip = a.isa.rip + BitVec.ofNat 64 len ∧ z.isa.stopped = false ∧
      plan k sz z.isa = (plan k sz a.isa).after n ∧
      ∀ r, r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → z.isa.regs.get r = a.isa.regs.get r := by
  induction n generalizing a with
  | zero =>
    have empty : a.isa.regs.get .rcx = 0 := BitVec.eq_of_toNat_eq count
    refine ⟨retire a (a.isa.advance len), .next atPC ⟨live, by simp [repOp]⟩ ?_ (.done _),
      rfl, empty, rfl, live, rfl, fun _ _ _ _ => rfl⟩
    cases k <;> simp [repOp, effect, step, live, Kind.op, repApplies, empty, Cpu.advance, Cpu.setRip] <;> rfl
  | succ n ih =>
    have nz : a.isa.regs.get .rcx ≠ 0#64 := fun e => by simp [e] at count
    let b := retire a (tick k sz a.isa)
    have pc : b.isa.rip = a.isa.rip := by cases k <;> rfl
    have active : b.isa.stopped = false := by cases k <;> exact live
    have smaller : (b.isa.regs.get .rcx).toNat = n := by
      rw [show b.isa = tick k sz a.isa from rfl, progress k sz _ (by omega), count]
      rfl
    obtain ⟨z, path, mem, empty, last, activeZ, final, regs⟩ := ih b (by rw [pc]; exact atPC) active smaller
    rw [List.replicate_succ]
    refine ⟨z, .next atPC ⟨live, by simp [repOp]⟩ ?_ path, ?_, empty, last.trans (by rw [pc]),
      activeZ, ?_, ?_⟩
    · have applies : repApplies .rep k.op = true := by cases k <;> rfl
      simp [b, tick, repOp, effect, step, live, applies, nz,
        RepPrefix.terminates, retire]
      cases k <;> rfl
    · rw [mem, run]
      cases k <;> rfl
    · rw [final, Plan.after]
      cases k <;> rfl
    · intro r hc hd hs
      rw [regs r hc hd hs]
      cases k <;> simp [b, retire, tick, stringIter, Kind.op, Cpu.setReg, Cpu.writeMem,
        Ne.symm hc, Ne.symm hd, Ne.symm hs]

theorem repeated {g : Graph} (k : Kind) (sz : Size) (len i : Nat) (a : State)
    (atPC : (a.isa.rip.toNat, repOp k sz len) ∈ g) (live : a.isa.stopped = false)
    (n : Nat) (count : (a.isa.regs.get .rcx).toNat = n) :
    ∃ z, Path g i a (List.replicate (n+1) .tau) z ∧
      z.isa.mem = run n (plan k sz a.isa) a.isa.mem ∧ z.isa.regs.get .rcx = 0 ∧
      z.isa.rip = a.isa.rip + BitVec.ofNat 64 len := by
  obtain ⟨z, path, mem, empty, last, _⟩ := repeated_state k sz len i a atPC live n count
  exact ⟨z, path, mem, empty, last⟩

/-- A string instruction increments or decrements the pointers. DEC/JNE
uses a separate counter. The back edge must target the first byte. -/
structure Loop where
  kind : Kind
  size : Size
  counter : GPR
  width : Size
  bodyLen : Nat
  decLen : Nat
  jumpLen : Nat
  deriving Repr

namespace Loop

def valid (l : Loop) : Prop :=
  l.counter ≠ .rsi ∧ l.counter ≠ .rdi ∧ l.counter ≠ .rax

def exitPC (l : Loop) (pc : Val) :=
  pc + BitVec.ofNat 64 l.bodyLen + BitVec.ofNat 64 l.decLen + BitVec.ofNat 64 l.jumpLen

def body (l : Loop) : Insn := .user ⟨.strop l.kind.op l.size, l.bodyLen⟩
def dec (l : Loop) : Insn := .user ⟨.un .dec l.width (.reg l.counter), l.decLen⟩
def jump (l : Loop) : Insn := .user ⟨.jcc .ne (-(l.exitPC 0)), l.jumpLen⟩
def ops (l : Loop) := [l.body, l.dec, l.jump]

def count (l : Loop) (a : State) := a.isa.getReg l.width l.counter

def moved (l : Loop) (a : State) :=
  retire a ((stringIter l.kind.op l.size a.isa).advance l.bodyLen)

def decreased (l : Loop) (a : State) :=
  let c := a.isa
  let v := l.count a
  let u := (c.setFlags (Flags.dec l.width v c.flags)).setReg l.width l.counter
    (Flags.subResult l.width v 1)
  retire a (u.advance l.decLen)

def finish (l : Loop) (a : State) :=
  let c := (l.decreased (l.moved a)).isa
  retire a (c.setRip (if c.flags.zf then l.exitPC a.isa.rip else a.isa.rip))

private theorem trunc_nat (sz : Size) (v : Val) :
    (Value.trunc sz v).toNat = v.toNat % 2^sz.bits := by
  rw [Value.trunc, BitVec.toNat_and, show sz.mask.toNat = 2^sz.bits - 1 by cases sz <;> decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem rank (l : Loop) (a : State) (ok : l.valid) (pos : 0 < (l.count a).toNat) :
    (l.count (l.finish a)).toNat = (l.count a).toNat - 1 ∧
    ((l.finish a).isa.flags.zf = true ↔ (l.count a).toNat = 1) := by
  have unchanged : l.count (l.moved a) = l.count a := by
    obtain ⟨hs, hd, _⟩ := ok
    unfold moved
    cases l.kind <;> simp [count, Kind.op, stringIter, Cpu.advance, retire,
      Cpu.getReg, Cpu.setReg, Ne.symm hs, Ne.symm hd]
  have less : (l.count a).toNat < 2^l.width.bits := by
    simp only [count, Cpu.getReg, Bool.false_eq_true, ↓reduceIte, trunc_nat]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have diff : (Flags.subResult l.width (l.count a) 1).toNat = (l.count a).toNat - 1 := by
    rw [Flags.subResult, trunc_nat, BitVec.toNat_sub_of_le (show (1 : Val) ≤ l.count a from BitVec.le_def.mpr pos)]
    apply Nat.mod_eq_of_lt
    omega
  constructor
  · have update : l.count (l.finish a) = Flags.subResult l.width (l.count (l.moved a)) 1 := by
      unfold finish decreased
      simp [count, retire, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.advance, Cpu.setFlags, Flags.subResult]
    rw [update, unchanged, diff]
  · change (Value.isZero l.width (Flags.subResult l.width (l.count (l.moved a)) 1) = true ↔ _)
    rw [unchanged, Value.isZero, Flags.subResult, Value.trunc_trunc, beq_iff_eq]
    rw [← BitVec.toNat_inj]
    change (Flags.subResult _ _ _).toNat = 0 ↔ _
    omega

theorem iteration (l : Loop) (a : State) (ok : l.valid) :
    plan l.kind l.size (l.finish a).isa = (plan l.kind l.size a.isa).next ∧
    (l.finish a).isa.mem = (plan l.kind l.size a.isa).put a.isa.mem a.isa.mem := by
  obtain ⟨hs, hd, ha⟩ := ok
  unfold finish decreased moved
  cases l.kind <;> simp [plan, Plan.next, Plan.put, Kind.op, stringIter, retire,
    Cpu.advance, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg, Cpu.writeMem, Cpu.readMem,
    Flags.dec, Flags.fromResult, hs, hd, ha, Value.writeView]

private theorem liveMoved (l : Loop) (a : State) :
    (l.moved a).isa.stopped = a.isa.stopped := by unfold moved; cases l.kind <;> rfl

private theorem backEdge (l : Loop) (pc : Val) : l.exitPC pc + -l.exitPC 0 = pc := by
  have e : l.exitPC pc = pc + l.exitPC 0 := by simp [exitPC, BitVec.add_assoc]
  rw [e, BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]

private theorem kept (l : Loop) (a : State) (r : GPR)
    (hc : r ≠ l.counter) (hd : r ≠ .rdi) (hs : r ≠ .rsi) :
    (l.finish a).isa.regs.get r = a.isa.regs.get r := by
  unfold finish decreased moved
  cases l.kind <;> simp [Kind.op, stringIter, retire, Cpu.setReg, Cpu.setFlags,
    Cpu.writeMem, Cpu.setRip, Cpu.advance, Ne.symm hc, Ne.symm hd, Ne.symm hs]

theorem counted_state {g : Graph} (l : Loop) (i : Nat) (a : State) (ok : l.valid)
    (atPC : chain a.isa.rip l.ops ⊆ g) (canon : canonical a.isa.rip = true)
    (live : a.isa.stopped = false) (n : Nat) (start : (l.count a).toNat = n+1) :
    ∃ z, Path g i a (List.replicate ((n+1)*3) .tau) z ∧
      z.isa.mem = run (n+1) (plan l.kind l.size a.isa) a.isa.mem ∧
      l.count z = 0 ∧ z.isa.rip = l.exitPC a.isa.rip ∧
      z.isa.stopped = false ∧ plan l.kind l.size z.isa = (plan l.kind l.size a.isa).after (n+1) ∧
      ∀ r, r ≠ l.counter → r ≠ .rdi → r ≠ .rsi → z.isa.regs.get r = a.isa.regs.get r := by
  suffices round : ∀ s : State, s.isa.rip = a.isa.rip → s.isa.stopped = false →
      ∀ {tr z}, Path g i (l.finish s) tr z → Path g i s (.tau :: .tau :: .tau :: tr) z by
    induction n generalizing a with
    | zero =>
      obtain ⟨left, last⟩ := rank l a ok (by omega)
      refine ⟨l.finish a, round a rfl live (.done _), (iteration l a ok).2,
        BitVec.eq_of_toNat_eq (left.trans (by rw [start]; rfl)), ?_, (l.liveMoved a).trans live,
        (iteration l a ok).1, l.kept a⟩
      change (if (l.finish a).isa.flags.zf then _ else _) = _
      rw [ite_eq_left (last.mpr start)]
    | succ n ih =>
      obtain ⟨left, last⟩ := rank l a ok (by omega)
      have pc : (l.finish a).isa.rip = a.isa.rip := by
        change (if (l.finish a).isa.flags.zf then _ else _) = _
        rw [ite_eq_right (fun h => by have := last.mp h; omega)]
      have active : (l.finish a).isa.stopped = false := (l.liveMoved a).trans live
      obtain ⟨z, path, mem, empty, exit, activeZ, final, regs⟩ := ih (l.finish a) (pc.symm ▸ atPC) (pc.symm ▸ canon)
        active (by omega) (by rw [pc]; exact round)
      rw [Nat.succ_mul, List.replicate_succ, List.replicate_succ, List.replicate_succ]
      refine ⟨z, round a rfl live path, ?_, empty, exit.trans (by rw [pc]), activeZ,
        final.trans (by rw [(iteration l a ok).1]; rfl),
        fun r hc hd hs => (regs r hc hd hs).trans (l.kept a r hc hd hs)⟩
      rw [mem, (iteration l a ok).1, (iteration l a ok).2]
      rfl
  intro s pc active tr z tail
  have p1 : (l.moved s).isa.rip = a.isa.rip + BitVec.ofNat 64 l.bodyLen := by
    rw [← pc]; unfold moved; cases l.kind <;> rfl
  have p2 : (l.decreased (l.moved s)).isa.rip =
      a.isa.rip + BitVec.ofNat 64 l.bodyLen + BitVec.ofNat 64 l.decLen :=
    congrArg (· + BitVec.ofNat 64 l.decLen) p1
  have h := (l.liveMoved s).trans active
  refine .next (op := l.body) (by rw [pc]; exact atPC (.head _)) ⟨active, by simp [body]⟩
    (b := l.moved s) ?_ ?_
  · simp [body, effect, step, active, moved, Cpu.setRip, Cpu.advance]
    cases l.kind <;> rfl
  refine .next (op := l.dec) (by rw [p1]; exact atPC (.tail _ (.head _))) ⟨h, by simp [dec]⟩
    (b := l.decreased (l.moved s)) ?_ ?_
  · simp [dec, effect, step, h, decreased, count, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.advance]
  refine .next (op := l.jump) (by rw [p2]; exact atPC (.tail _ (.tail _ (.head _))))
    ⟨h, by simp [jump]⟩ ?_ tail
  have h' : (l.decreased (l.moved s)).isa.stopped = false := h
  have target : (l.decreased (l.moved s)).isa.rip + BitVec.ofNat 64 l.jumpLen + -l.exitPC 0 =
      a.isa.rip := by rw [p2]; exact backEdge l _
  simp only [BitVec.ofNat_eq_ofNat] at target
  simp [jump, effect, step, h', Cc.eval, target, Cpu.setRipChecked, canon, finish, pc]
  cases hz : (l.decreased (l.moved s)).isa.flags.zf <;> simp [p2, exitPC, Cpu.setRip] <;> rfl

theorem counted {g : Graph} (l : Loop) (i : Nat) (a : State) (ok : l.valid)
    (atPC : chain a.isa.rip l.ops ⊆ g) (canon : canonical a.isa.rip = true)
    (live : a.isa.stopped = false) (n : Nat) (start : (l.count a).toNat = n+1) :
    ∃ z, Path g i a (List.replicate ((n+1)*3) .tau) z ∧
      z.isa.mem = run (n+1) (plan l.kind l.size a.isa) a.isa.mem ∧
      l.count z = 0 ∧ z.isa.rip = l.exitPC a.isa.rip := by
  obtain ⟨z, path, mem, empty, exit, _⟩ := l.counted_state i a ok atPC canon live n start
  exact ⟨z, path, mem, empty, exit⟩

end Loop
end Solver.Binary.Transfer
