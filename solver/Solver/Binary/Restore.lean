import Solver.Binary.Artifact

/-! Register restoration from a record followed by an indirect jump through
the same record. The offsets, registers and instruction lengths come from
the linked bytes. No provenance or validity of the saved context is assumed. -/
namespace Solver.Binary.Restore
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

structure Slot where
  dst : GPR
  disp : Val
  len : Nat
  deriving Repr, DecidableEq

structure Adjustment where
  dst : GPR
  src : GPR
  clearLen : Nat
  cmpLen : Nat
  addLen : Nat
  deriving Repr, DecidableEq

def Adjustment.ops (x : Adjustment) : List Insn :=
  [.user ⟨.bin .xor .d (.reg x.dst) (.reg x.dst), x.clearLen⟩,
   .user ⟨.bin .cmp .d (.reg x.src) (.imm 1), x.cmpLen⟩,
   .user ⟨.bin .adc .d (.reg x.dst) (.reg x.src), x.addLen⟩]

def nonzero (v : Val) : Val :=
  let lo := Value.trunc .d v
  if lo = 0 then 1 else lo

/-- The comparison borrows precisely when the low 32 bits are zero. -/
theorem adjust (v : Val) :
    let lo := Value.trunc .d v
    Value.trunc .d (Flags.adcResult .d 0 lo (Flags.subCF .d lo 1)) = nonzero v := by
  have borrow : Flags.subCF .d (Value.trunc .d v) 1 = true ↔ Value.trunc .d v = 0 := by
    change decide ((Value.trunc .d (Value.trunc .d v)).toNat < 1) = true ↔ _
    rw [Value.trunc_trunc, decide_eq_true_eq, Nat.lt_one_iff]
    exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  simp [Flags.adcResult, Flags.carryVal, nonzero]
  split
  · rename_i h
    rw [borrow.mp h]
    rfl
  · rename_i h
    erw [ite_eq_right (mt borrow.mpr h)]
    simp

private def clear (x : Adjustment) (a : State) : State :=
  let (bit, c) := a.isa.undefBit
  retire a (((c.setFlags (Flags.logic .d 0 bit c.flags)).setReg .d x.dst 0).advance x.clearLen)

private def compareOne (x : Adjustment) (a : State) : State :=
  let c := a.isa
  retire a ((c.setFlags (Flags.sub .d (c.getReg .d x.src) 1 c.flags)).advance x.cmpLen)

private def addCarry (x : Adjustment) (a : State) : State :=
  let c := a.isa
  let l := c.getReg .d x.dst
  let r := c.getReg .d x.src
  let f := Flags.adc .d l r c.flags.cf c.flags
  retire a (((c.setFlags f).setReg .d x.dst (Flags.adcResult .d l r c.flags.cf)).advance x.addLen)

private theorem adjusted (x : Adjustment) (a : State) (ne : x.dst ≠ x.src) :
    (addCarry x (compareOne x (clear x a))).isa.regs =
      a.isa.regs.set x.dst (nonzero (a.isa.regs.get x.src)) := by
  simp [addCarry, compareOne, clear, Cpu.advance, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.undefBit, retire, Regs.get_set_ne _ _ _ _ ne,
    Value.writeView, Flags.sub]
  exact congrArg (a.isa.regs.set x.dst) (adjust _)

private theorem prepare {g : Graph} (x : Adjustment) (i : CpuId) (a : State)
    (tail : List Insn) (hit : chain a.isa.rip (x.ops ++ tail) ⊆ g)
    (live : a.isa.stopped = false) :
    let b := addCarry x (compareOne x (clear x a))
    Path g i a [.tau, .tau, .tau] b ∧ chain b.isa.rip tail ⊆ g := by
  let c := clear x a
  let d := compareOne x c
  have lc : c.isa.stopped = false := live
  have ld : d.isa.stopped = false := live
  refine ⟨?_, fun _ h => hit (.tail _ (.tail _ (.tail _ h)))⟩
  refine .next (op := .user ⟨.bin .xor .d (.reg x.dst) (.reg x.dst), x.clearLen⟩)
    (hit (.head _)) ⟨live, by simp⟩ (b := c) ?_ ?_
  · simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      c, clear, Cpu.advance, Cpu.setRip, Cpu.undefBit, Value.trunc]
  refine .next (op := .user ⟨.bin .cmp .d (.reg x.src) (.imm 1), x.cmpLen⟩)
    (hit (.tail _ (.head _))) ⟨lc, by simp⟩ (b := d) ?_ ?_
  · simp [effect, step, lc, wellFormed2, Operand.isMem, Cpu.readOperand,
      d, compareOne, Cpu.advance, Cpu.setRip]
    rfl
  refine .next (op := .user ⟨.bin .adc .d (.reg x.dst) (.reg x.src), x.addLen⟩)
    (hit (.tail _ (.tail _ (.head _)))) ⟨ld, by simp⟩ ?_ (.done _)
  change effect _ i d = (_, addCarry x d)
  simp [effect, step, ld, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    addCarry, Cpu.advance, Cpu.setRip]

structure Record where
  base : GPR
  slots : List Slot
  target : Val
  jumpLen : Nat
  deriving Repr, DecidableEq

def Record.ops (r : Record) : List Insn :=
  r.slots.map (fun s => .user ⟨.mov .q (.reg s.dst)
    (.mem {base := some r.base, disp := s.disp}), s.len⟩) ++
  [.user ⟨.jmp (.indirect (.mem {base := some r.base, disp := r.target})), r.jumpLen⟩]

def word (a : State) (base : GPR) (disp : Val) :=
  a.isa.readMem .q (a.isa.regs.get base + disp)

structure Restored (r : Record) (a z : State) (frameRegs : Regs) : Prop where
  memory : z.isa.mem = a.isa.mem
  slots : ∀ s ∈ r.slots, z.isa.regs.get s.dst = word a r.base s.disp
  frame : ∀ d ∉ r.slots.map Slot.dst, z.isa.regs.get d = frameRegs.get d
  stopped : z.isa.stopped = !canonical (word a r.base r.target)
  destination : canonical (word a r.base r.target) = true →
    z.isa.rip = word a r.base r.target

private def getSlot (a : State) (base : GPR) (s : Slot) :=
  retire a ((a.isa.setReg .q s.dst (word a base s.disp)).advance s.len)

/-- Each restored value and the eventual target refer to the entry record.
Even a noncanonical jump leaves the preceding register loads observable. -/
theorem restore {g : Graph} (r : Record) (i : CpuId) (a : State)
    (hit : chain a.isa.rip r.ops ⊆ g) (live : a.isa.stopped = false)
    (stable : r.base ∉ r.slots.map Slot.dst) (unique : (r.slots.map Slot.dst).Nodup) :
    ∃ z, Path g i a (List.replicate (r.slots.length + 1) .tau) z ∧ Restored r a z a.isa.regs := by
  rcases r with ⟨base, slots, target, len⟩
  induction slots generalizing a with
  | nil =>
    refine ⟨retire a (a.isa.setRipChecked (word a base target)), ?_, ?_⟩
    · refine .next (op := .user ⟨.jmp (.indirect (.mem {base := some base, disp := target})), len⟩)
        (hit (.head _)) ⟨live, by simp⟩ ?_ (.done _)
      simp [effect, step, live, Cpu.readOperand, Ea.addr, Ea.offset, word]
    · have ms : a.isa.ms = none := by simpa [Cpu.stopped] using live
      constructor <;> simp [retire, Cpu.setRipChecked, Cpu.halt, Cpu.stopped, ms] <;>
        split <;> simp_all
  | cons s slots ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at stable
    simp only [List.map_cons, List.nodup_cons] at unique
    let b := getSlot a base s
    have same (off) : word b base off = word a base off := by
      simp [b, getSlot, retire, Cpu.advance, Cpu.setReg, word, Cpu.readMem,
        Regs.get_set_ne _ _ _ _ (Ne.symm stable.1)]
    obtain ⟨z, path, res⟩ := ih b live (hit := fun _ h => hit (.tail _ h))
      (stable := stable.2) (unique := unique.2)
    refine ⟨z, ?_, res.memory, ?_, ?_, ?_, ?_⟩
    · refine .next (op := .user ⟨.mov .q (.reg s.dst) (.mem {base := some base, disp := s.disp}),
        s.len⟩) (hit (.head _)) ⟨live, by simp⟩ ?_ path
      simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
        Ea.addr, Ea.offset, word, b, getSlot, Cpu.advance, Cpu.setRip]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | mem
      · rw [res.frame _ unique.1]
        simp [b, getSlot, retire, Cpu.advance, Cpu.setReg]
      · exact (res.slots t mem).trans (same _)
    · intro d hd
      simp only [List.map_cons, List.mem_cons, not_or] at hd
      rw [res.frame _ hd.2]
      simp [b, getSlot, retire, Cpu.advance, Cpu.setReg, Regs.get_set_ne _ _ _ _ (Ne.symm hd.1)]
    · simpa only [same] using res.stopped
    · simpa only [same] using res.destination

structure Plan where
  record : Record
  adjustment : Option Adjustment
  deriving Repr, DecidableEq

def Plan.ops (p : Plan) :=
  (p.adjustment.map Adjustment.ops).getD [] ++ p.record.ops

def Plan.frame (p : Plan) (a : State) : Regs :=
  match p.adjustment with
  | none => a.isa.regs
  | some x => a.isa.regs.set x.dst (nonzero (a.isa.regs.get x.src))

def Plan.valid (p : Plan) : Bool :=
  let ds := p.record.slots.map Slot.dst
  decide (p.record.base :: ds).Nodup &&
    p.adjustment.all fun x =>
      decide (x.dst ≠ x.src ∧ x.dst ≠ p.record.base ∧ (x.dst :: ds).Nodup)

private theorem append {g : Graph} {i : CpuId} {a b c : State} {tr tr' : Trace}
    (h : Path g i a tr b) (tail : Path g i b tr' c) : Path g i a (tr ++ tr') c := by
  induction h with
  | done => exact tail
  | next hit live eq _ ih => exact .next hit live eq (ih tail)

theorem execute {g : Graph} (p : Plan) (i : CpuId) (a : State)
    (hit : chain a.isa.rip p.ops ⊆ g) (live : a.isa.stopped = false)
    (valid : p.valid = true) :
    ∃ z, Path g i a (List.replicate p.ops.length .tau) z ∧ Restored p.record a z (p.frame a) := by
  rcases p with ⟨r, _ | x⟩
  · simp [Plan.valid, List.nodup_cons, -List.mem_map] at valid
    obtain ⟨z, path, res⟩ := restore r i a hit live valid.1 valid.2
    exact ⟨z, by simpa [Plan.ops, Record.ops] using path, res⟩
  · simp [Plan.valid, List.nodup_cons, -List.mem_map] at valid
    obtain ⟨⟨stable, unique⟩, ne, keep, _⟩ := valid
    obtain ⟨first, tail⟩ := prepare x i a r.ops hit live
    let b := addCarry x (compareOne x (clear x a))
    have regs : b.isa.regs = _ := adjusted x a ne
    have same (off) : word b r.base off = word a r.base off := by
      rw [word, regs, Regs.get_set_ne _ _ _ _ keep]
      rfl
    obtain ⟨z, path, res⟩ := restore r i b tail live stable unique
    refine ⟨z, ?_, res.memory, ?_, ?_, ?_, ?_⟩
    · simpa [Plan.ops, Adjustment.ops, Record.ops, Nat.add_comm 3,
        List.replicate_succ] using append first path
    · exact fun s h => (res.slots s h).trans (same _)
    · intro d h
      rw [res.frame d h, regs]
      rfl
    · simpa only [same] using res.stopped
    · simpa only [same] using res.destination

/-- Build a candidate from a sequence ending in a memory-indirect jump.
Reconstruction checks the ignored fields too, including every address mode,
the arithmetic operands and the length of each instruction. -/
def propose (ops : List Insn) : Option Plan := do
  let .user ⟨.jmp (.indirect (.mem ea)), n⟩ :: rev := ops.reverse | none
  let some base := ea.base | none
  let (adj, moves) := match rev.reverse with
    | .user ⟨.bin .xor _ (.reg dst _) _, l⟩ :: .user ⟨.bin .cmp _ (.reg src _) _, m⟩ ::
        .user ⟨.bin .adc .., k⟩ :: rest => (some (Adjustment.mk dst src l m k), rest)
    | xs => (none, xs)
  guard (!moves.isEmpty)
  let slots ← moves.mapM fun op => do
    let .user ⟨.mov .q (.reg d false) (.mem addr), len⟩ := op | none
    pure (Slot.mk d addr.disp len)
  return ⟨⟨base, slots, ea.disp, n⟩, adj⟩

def check (pc : Nat) (xs : Control.Body) (p : Plan) : Bool :=
  p.valid && decide (lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) p.ops))

def recognize (pc : Nat) (xs : Control.Body) : Option Plan := do
  let p ← propose (← xs.mapM decode)
  guard (check pc xs p)
  return p

open Solver.Machine.Image Artifact

def Runs (pc : Nat) (xs : Control.Body) (p : Plan) : Prop :=
  ∀ (env : Platform) (s : MachineState (platform env)), Bound (layout pc xs) s.memory →
    ∀ (i : CpuId), let a : State := (s.cpus i).arch
    a.isa.rip.toNat = pc → a.isa.stopped = false →
    ∃ t, Steps (machine env (fromBytes (layout pc xs))) s (List.replicate p.ops.length .tau) t ∧
      Restored p.record a (t.cpus i).arch (p.frame a)

theorem runs {pc xs p} (ok : check pc xs p = true) : Runs pc xs p := by
  obtain ⟨legal, decoded⟩ := Bool.and_eq_true_iff.mp ok
  intro env s bound i a start live
  have pcEq : a.isa.rip = BitVec.ofNat 64 pc := by simp [← start]
  obtain ⟨z, path, result⟩ := execute (g := chain (BitVec.ofNat 64 pc) p.ops) p i a
    (by rw [pcEq]; exact List.Subset.refl _) live legal
  obtain ⟨t, run, last⟩ := path.steps (of_decide_eq_true decoded) s bound rfl
  exact ⟨t, run, last.symm ▸ result⟩

def Linked (f : File) (pc : Nat) (xs : Control.Body) (p : Plan) : Prop :=
  Installed f pc xs ∧ Runs pc xs p

theorem linked {f : File} {img : Image} {r : Mapping} {pc : Nat} {xs : Control.Body} {p : Plan}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten)
    (ok : check pc xs p = true) : Linked f pc xs p := by
  exact ⟨installed parsed valid mem extent raw rfl, runs ok⟩

end Solver.Binary.Restore
