import Solver.Certificate.LinkedStack

/-! SysV nonvolatile GPRs on the linked stack machine. Track the entry
value of each register in the register itself or in a saved quadword.
A nested save never replaces the original slot. -/
namespace Solver.Certificate.LinkedFrame
open Solver.Core Solver.Machine.Image Solver.Certificate.LinkedStack X86

def registers : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

abbrev Loc := Option Val

def holds (base : Val) (r : GPR) (v : Val) (a : Cpu) : Loc → Prop
  | none => a.regs.get r = v
  | some off => a.mem.readSize .q (base + off) = v

def save (r : GPR) (off : Val) (x : Operand) : Loc :=
  if x = .reg r false then some off else none

def move (r : GPR) (sp : Val) (loc : Loc) : Action → Loc
  | .push x => loc.or (save r (sp - 8) x)
  | .pop d => if d = r ∧ loc = some sp then none else loc
  | _ => loc

def clear (peak : Nat) (z : Size) (off : Val) : Loc → Bool
  | none => true
  | some p => writable peak [(p, 0)] z off

def safe (peak : Nat) (r : GPR) (sp : Val) (loc : Loc) : Action → Bool
  | .spillXmm k disp _ => k.safe peak (loc.toList.map (·, 0)) (sp + disp)
  | .vector v => loc.isSome || decide (v.dst ≠ some r)
  | .simple d _ | .pop d => loc.isSome || decide (d ≠ r)
  | .push _ | .call _ => clear peak .q (sp - 8) loc
  | .store z k _ => clear peak z (sp + k) loc
  | _ => true

private theorem untouched {peak : Nat} {base off p v : Val} {m : Mem} {z : Size}
    (w : Val) (ok : clear peak z off (some p) = true)
    (h : m.readSize .q (base + p) = v) :
    (m.writeSize z (base + off) w).readSize .q (base + p) = v := by
  have good : writable peak [(p, v)] z off = true := by
    simpa [writable, clear] using ok
  have keep : intact base m [(p, v)] := by simpa [intact]
  exact (spill w good keep).2 (p, v) (by simp)

private theorem pushed {peak : Nat} {base sp v : Val} {a : Cpu} {r : GPR} {loc : Loc}
    (w nr : Val) (ne : GPR.rsp ≠ r) (eq : a.regs.get .rsp = base + sp)
    (h : holds base r v a loc) (ok : clear peak .q (sp - 8) loc = true) :
    holds base r v ((a.push .q w).setRip nr) loc := by
  have addr : a.regs.get .rsp - 8 = base + (sp - 8) := by
    rw [eq, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  cases loc with
  | none => simpa [holds, Cpu.setRip, Cpu.push, Cpu.writeMem, Cpu.setReg, Regs.get_set_ne _ _ _ _ ne] using h
  | some p =>
    change (a.mem.writeSize .q (a.regs.get .rsp - 8) w).readSize .q (base + p) = v
    rw [addr]
    exact untouched w ok h

set_option maxHeartbeats 1000000 in
theorem step {peak : Nat} {base v : Val} {c : Ctx} {r : GPR} {loc : Loc}
    (a : Cpu) (i : Action) (n : Nat) (ne : GPR.rsp ≠ r) (live : a.stopped = false)
    (sp : a.regs.get .rsp = base + c.1) (h : holds base r v a loc)
    (legal : i.op.lockIllegal = false)
    (ok : allowed peak false c (a.rip + BitVec.ofNat 64 n) i = true)
    (pass : safe peak r c.1 loc i = true) :
    holds base r v (X86.step ⟨i.op, n⟩ a) (move r c.1 loc i) := by
  cases i with
  | syscall => contradiction
  | spillXmm k disp x =>
    obtain ⟨regs, _, writes⟩ := vectorSpill k disp x a n live sp legal
    cases loc with
    | none => simpa only [move, holds, Action.op, regs] using h
    | some p =>
      have good : k.safe peak [(p, v)] (c.1 + disp) = true := by
        cases k <;> simpa [safe, VectorStore.safe, writable] using pass
      have keep : intact base a.mem [(p, v)] := by simpa [intact, holds] using h
      exact (writes peak _ good keep).2 (p, v) (by simp)
  | vector vec =>
    obtain ⟨mem, reg, _⟩ := vec.frame n a live legal
    cases loc with
    | none =>
      have diff : vec.dst ≠ some r := by simpa [safe] using pass
      exact (reg r diff).trans h
    | some p => simpa only [move, holds, Action.op, mem] using h
  | simple d i =>
    obtain ⟨mem, _, _, reg⟩ := LinkedFlow.scalar_frame d i n a live legal
      (Bool.and_eq_true_iff.mp ok).1 r
    cases loc with
    | none =>
      have diff : d ≠ r := by simpa [safe] using pass
      exact (reg diff).trans h
    | some p => simpa only [move, holds, Action.op, mem] using h
  | push x =>
    simp only [Action.op] at legal
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Action.op, move]
    cases loc with
    | some p => exact pushed (peak := peak) (a.readOperand .q (a.rip + BitVec.ofNat 64 n) x) (a.rip + BitVec.ofNat 64 n) ne sp h pass
    | none =>
      by_cases eq : x = .reg r false
      · subst x
        have addr : a.regs.get .rsp - 8 = base + (c.1 - 8) := by
          rw [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
        simp only [Option.or, save, ↓reduceIte, Cpu.readOperand, Cpu.getReg, Bool.false_eq_true, Value.trunc_q]
        change (a.mem.writeSize .q (a.regs.get .rsp - 8) (a.regs.get r)).readSize .q
          (base + (c.1 - 8)) = v
        rw [addr, Solver.Machine.Arch.X86.readBack]
        exact h
      · simp only [save, eq, ↓reduceIte, Option.or]
        exact pushed (peak := peak) (a.readOperand .q (a.rip + BitVec.ofNat 64 n) x) (a.rip + BitVec.ofNat 64 n) ne sp h pass
  | call k =>
    have canon := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    simp only [Action.op] at legal
    simp only [Action.op, X86.step, legal, live, canon, ↓reduceIte, move]
    cases loc <;> exact pushed (peak := peak) (a.rip + BitVec.ofNat 64 n) (a.rip + BitVec.ofNat 64 n + k) ne sp h pass
  | store z k x =>
    have form : wellFormed2 (.mem {base := some .rsp, disp := k}) x = true :=
      (Bool.and_eq_true_iff.mp ok).1
    simp only [Action.op] at legal
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Action.op, form,
      Bool.not_true, Cpu.writeOperand, move]
    cases loc with
    | none => exact h
    | some p =>
      have ea : Ea.addr {base := some .rsp, disp := k} a (a.rip + BitVec.ofNat 64 n) =
          base + (c.1 + k) := by
        change a.regs.get .rsp + 0#64 + k = _
        rw [BitVec.add_zero, sp, BitVec.add_assoc]
      rw [ea]
      exact untouched _ pass h
  | pop d =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, move]
    simp only [Action.op]
    split
    · rename_i eq
      rw [eq.2] at h
      simp [holds, Cpu.popValue, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, eq.1, sp, Cpu.readMem]
      exact h
    · cases loc with
      | some p => exact h
      | none =>
        have diff : d ≠ r := by simpa [safe] using pass
        simpa [holds, Cpu.popValue, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
          Regs.get_set_ne _ _ _ _ diff, Regs.get_set_ne _ _ _ _ ne] using h
  | adjust sub v =>
    cases sub <;> cases loc <;>
      simp [Action.op, X86.step, live, move, holds, Cpu.setRip, Cpu.writeOperand,
        Cpu.setReg, Regs.get_set_ne _ _ _ _ ne, wellFormed2, Operand.isMem] <;> exact h
  | jump k =>
    simp only [allowed] at ok
    simp only [Action.op, X86.step, live, Cpu.setRipChecked, ok, ↓reduceIte, move]
    cases loc <;> exact h
  | branch cond k =>
    simp only [allowed] at ok
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    simp only [Action.op, Cpu.setRipChecked, ok, ↓reduceIte, move]
    split <;> cases loc <;> exact h
  | ret =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, move]
    simp only [Action.op]
    split <;> cases loc <;>
      simp [holds, Cpu.setReg, Cpu.halt, Regs.get_set_ne _ _ _ _ ne] <;> first | exact h | split <;> exact h

/-- This index is only a proposal for the invariant. Missing annotations
mean that the entry value must still be in the register. -/
abbrev Saves := List (Nat × Nat)
abbrev Plan := Key → Saves

def location (xs : Saves) (r : GPR) : Loc :=
  (xs.lookup r.index.val).map (BitVec.ofNat 64)

def table : Nat → List (Key × Saves) → Key → Option Saves
  | 0, rows, key => rows.lookup key
  | n+1, rows, key =>
    let mid := rows.length / 2
    if mid == 0 then rows.lookup key else
    let pc := rows[mid]?.map (·.1.1) |>.getD 0
    (if key.1 ≤ pc then table n (rows.take mid) key else none).or
      (if pc ≤ key.1 then table n (rows.drop mid) key else none)

def plan (g : Graph) (hints : List Saves) : Plan :=
  let rows := (g.map Prod.fst).zip hints
  fun key => (table (rows.length.log2 + 1) rows key).getD []

def checkRow (p : Plan) (peak : Nat) (k : Key) (bs : List UInt8) : Bool :=
  let nr := BitVec.ofNat 64 k.1 + BitVec.ofNat 64 bs.length
  (decode bs).any fun i => registers.all fun r =>
    let loc := location (p k) r
    let next := move r k.2.1 loc i
    safe peak r k.2.1 loc i &&
      match update k.2 nr i with
      | none => next.isNone
      | some _ => (targets k.2 nr i).all fun dst => location (p dst) r == next

def check (g : Graph) (peak entry : Nat) (p : Plan) : Bool :=
  (registers.all fun r => (location (p (entry, initial)) r).isNone) &&
  g.all fun (k, bs) => checkRow p peak k bs

/-- Search visits each context once. Replay checks all incoming edges,
including loop back edges, against the same chosen locations. -/
def propose (g : Graph) (entry : Nat) : List Saves := Id.run do
  let bytes := Std.HashMap.ofList g
  let mut seen : Std.HashMap Key Saves := ∅
  let mut todo : List (Key × Saves) := [((entry, initial), [])]
  for _ in [:2 * g.length + 1] do
    let (k, xs) :: rest := todo | break
    todo := rest
    if seen.contains k then continue
    seen := seen.insert k xs
    let some bs := bytes[k]? | continue
    let some i := decode bs | continue
    let nr := BitVec.ofNat 64 (k.1 + bs.length)
    let ys := registers.filterMap fun r =>
      (move r k.2.1 (location xs r) i).map fun off => (r.index.val, off.toNat)
    todo := (targets k.2 nr i).map (·, ys) ++ todo
  return g.map fun (k, _) => seen[k]?.getD []

/-- Apply the stack transition lemma to the local successor set. This
identifies the actual successor even when the graph has several rows at
the same PC with different return stacks. -/
private theorem destination {peak : Nat} {base : Val} {c d : Ctx}
    (a : Cpu) (i : Action) (n : Nat) (live : a.stopped = false)
    (sp : a.regs.get .rsp = base + c.1) (keep : intact base a.mem c.2)
    (run : i ≠ .syscall) (legal : i.op.lockIllegal = false)
    (ok : allowed peak false c (a.rip + BitVec.ofNat 64 n) i = true)
    (after : update c (a.rip + BitVec.ofNat 64 n) i = some d) :
    ((X86.step ⟨i.op, n⟩ a).rip.toNat, d) ∈ targets c (a.rip + BitVec.ofNat 64 n) i ∨
    (i.simd = true ∧ (X86.step ⟨i.op, n⟩ a).rip = a.rip) := by
  let keys := targets c (a.rip + BitVec.ofNat 64 n) i
  let localGraph : Graph := keys.map (·, [])
  have edges : linked localGraph c (a.rip + BitVec.ofNat 64 n) i = true := by
    apply List.all_eq_true.mpr
    intro k hk
    simp
    exact ⟨[], List.mem_map.mpr ⟨k, hk, rfl⟩⟩
  have h := (advanceFrom a i n live sp keep run legal ok edges).2
  rcases h with h | stop
  case inr => exact .inr ⟨stop.1, stop.2.2⟩
  left
  rw [after] at h
  have hit := h.2.1
  simp at hit
  obtain ⟨bs, mem⟩ := hit
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp mem
  rw [← (Prod.mk.inj eq).1]
  exact hk

def tracked (p : Plan) (base : Val) (r : GPR) (v : Val) (a : Cpu) (ctx : Option Ctx) : Prop :=
  holds base r v a (ctx.bind fun c => location (p (a.rip.toNat, c)) r)

theorem advance {p : Plan} {g : Graph} {peak entry : Nat} {base v : Val}
    {r : GPR} {s t : State} (hr : r ∈ registers)
    (stack : LinkedStack.check g peak false entry = true) (ok : check g peak entry p = true)
    (inv : invariant g base s) (h : tracked p base r v (cpu s) (context s))
    (edge : issue g s = some t) : tracked p base r v (cpu t) (context t) := by
  obtain ⟨bound, live⟩ := inv
  rcases live with live | stop
  case inr =>
    rw [stop.no_issue] at edge
    contradiction
  cases ctx : context s with
  | none => simp [issue, ctx] at edge
  | some c =>
    rw [ctx] at live h
    obtain ⟨bs, found⟩ := Option.isSome_iff_exists.mp live.2.1
    have row : (((cpu s).rip.toNat, c), bs) ∈ g := by
      obtain ⟨xs, ys, rfl, _⟩ := List.lookup_eq_some_iff.mp found
      simp
    have bytes : fetch s.memory (cpu s).rip.toNat bs.length = bs :=
      bound _ (List.mem_map.mpr ⟨_, row, rfl⟩)
    have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp stack).2 _ row
    simp only [LinkedStack.checkRow, Bool.and_eq_true, BitVec.ofNat_toNat, BitVec.setWidth_eq] at valid
    obtain ⟨i, dec, good⟩ := (Option.any_eq_true _ _).mp valid.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at good
    obtain ⟨⟨⟨_, legal⟩, permit⟩, _⟩ := good
    have run : i ≠ .syscall := by intro eq; subst i; contradiction
    have plain : bs ≠ [0x0f, 0x05] := by
      intro eq
      subst bs
      exact run (Option.some.inj (dec.symm.trans (by rfl)))
    have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ row
    simp only [checkRow, dec, Option.any_some, BitVec.ofNat_toNat, BitVec.setWidth_eq] at checked
    obtain ⟨pass, next⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)
    have ne : GPR.rsp ≠ r := by rintro rfl; simp [registers] at hr
    have result := step (cpu s) i bs.length ne live.1 live.2.2.1
      (loc := location (p ((cpu s).rip.toNat, c)) r) (v := v) h legal permit pass
    simp [issue, ctx, live.1, guard, found, bytes, plain, dec] at edge
    subst t
    change tracked p base r v (X86.step ⟨i.op, bs.length⟩ (cpu s))
      (update c ((cpu s).rip + BitVec.ofNat 64 bs.length) i)
    cases after : update c ((cpu s).rip + BitVec.ofNat 64 bs.length) i with
    | none =>
      rw [after] at next
      simp only [Option.isNone_iff_eq_none] at next
      rw [next] at result
      exact result
    | some d =>
      rw [after] at next
      have dest := destination (cpu s) i bs.length live.1 live.2.2.1 live.2.2.2 run legal permit after
      rcases dest with dest | ⟨vec, rip⟩
      · have eq := beq_iff_eq.mp (List.all_eq_true.mp next _ dest)
        rw [← eq] at result
        exact result
      · cases i <;> simp only [Action.simd, Bool.false_eq_true] at vec
        all_goals
          simp only [update, Option.some.injEq] at after
          subst d
          simp only [tracked, Option.bind_some, rip]
          exact result

/-- The outer RET, including a faulting RET, preserves all six entry
values. As with the underlying frame, no termination is assumed. -/
def Verified (addr bias : Nat) (g : Graph) (peak : Nat) : Prop :=
  LinkedStack.Verified addr bias g peak false ∧
  ∀ s t : State, context s = some initial → (cpu s).stopped = false →
    (cpu s).rip.toNat = addr + bias → LinkedFlow.Bound (code g) s.memory →
    Reachable (machine g) s t → context t = none →
    ∀ r ∈ registers, (cpu t).regs.get r = (cpu s).regs.get r

theorem verified {addr bias peak : Nat} {g : Graph} (p : Plan)
    (stack : LinkedStack.check g peak false (addr + bias) = true)
    (ok : check g peak (addr + bias) p = true) : Verified addr bias g peak := by
  have frame := LinkedStack.verified (addr := addr) (bias := bias) stack
  refine ⟨frame, ?_⟩
  intro s t start live rip bytes path done r hr
  let base := (cpu s).regs.get .rsp
  let val := (cpu s).regs.get r
  have sat := frame.1 s start live rip bytes
  have init : tracked p base r val (cpu s) (context s) := by
    have first := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 r hr
    simp only [Option.isNone_iff_eq_none] at first
    simp [tracked, start, rip, first, holds, val]
  have ind := Reachable.invariant_induction (M := machine g) (init := s)
    (Inv := fun u => Reachable (machine g) s u ∧ tracked p base r val (cpu u) (context u))
    ⟨Reachable.refl _, init⟩ (by
      rintro a l b ⟨path, h⟩ edge
      exact ⟨path.step edge, advance hr stack ok (sat.reachPost a path).1 h edge.2⟩)
  have result := (ind t path).2
  rw [done] at result
  exact result

end Solver.Certificate.LinkedFrame
