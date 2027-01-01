import Solver.EndToEnd.LinkedExit
import Solver.Certificate.LockCmpxchg

/-! Equality tests against function addresses in a fixed-address ELF64 image.
The guard reads local ISA data. Both instructions use the same loaded text. -/
namespace Solver.EndToEnd.LinkedGuard
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86

structure Row where
  pc : Nat
  cmp : List UInt8
  jump : List UInt8
  entry : LinkedExit.Entry
  memory : Bool
  equal : Bool
  taken : Nat

def Row.body (r : Row) := [r.cmp, r.jump]
def Row.code (r : Row) := layout r.pc r.body
def Row.next (r : Row) := BitVec.ofNat 64 (r.pc + r.cmp.length)
def Row.fall (r : Row) := r.next + BitVec.ofNat 64 r.jump.length
def Row.cc (r : Row) : Cc := if r.equal then .e else .ne
def Row.test (r : Row) (x : Operand) : Instr :=
  ⟨.bin .cmp .q x (.imm (BitVec.ofNat 64 r.entry.base)), r.cmp.length⟩

def operands (r : Row) : Bool :=
  match decode r.cmp, decode r.jump with
  | some (.user ⟨.bin .cmp .q x (.imm v), n⟩), some (.user ⟨.jcc cc d, k⟩) =>
    decide (x.isMem = r.memory ∧ v.toNat = r.entry.base ∧ n = r.cmp.length ∧
      (r.test x).op.lockIllegal = false ∧ cc = r.cc ∧ k = r.jump.length ∧
      canonical (r.fall + d) = true ∧ (r.fall + d).toNat = r.taken)
  | _, _ => false

def inspect (f : File) (src dst : Mapping) (r : Row) : Bool :=
  r.entry.valid f &&
  decide (src.base ≤ r.pc ∧ r.pc + r.body.flatten.length ≤ src.base + src.len ∧
    r.pc + r.cmp.length < 2^64 ∧ dst.base ≤ r.entry.base ∧
    r.entry.base + r.entry.size ≤ dst.base + dst.len) &&
  f.slice (src.off + (r.pc - src.base)) r.body.flatten.length == r.body.flatten &&
  (lift r.code).isSome && operands r

/-- The read uses the RIP immediately following CMP, even for a near Jcc. -/
def Row.matches (r : Row) (x : Operand) (c : Cpu) : Bool :=
  (c.readOperand .q r.next x).toNat == r.entry.base

def Result (r : Row) (x : Operand) (a b : Cpu) : Prop :=
  b.stopped = false ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.flags.zf = r.matches x a ∧
  b.rip.toNat = if r.matches x a = r.equal then r.taken else r.fall.toNat

theorem execute {r : Row} {x : Operand} {d : Val} {g : Graph}
    (ok : lift r.code = some g) (bound : r.pc + r.cmp.length < 2^64)
    (cmp : decode r.cmp = some (.user (r.test x))) (legal : (r.test x).op.lockIllegal = false)
    (jump : decode r.jump = some (.user ⟨.jcc r.cc d, r.jump.length⟩))
    (addr : r.entry.base < 2^64) (canon : canonical (r.fall + d) = true)
    (target : (r.fall + d).toNat = r.taken)
    (i : CpuId) (a : State) (rip : a.isa.rip.toNat = r.pc) (live : a.isa.stopped = false) :
    ∃ z, Path g i a [.tau, .tau] z ∧ Result r x a.isa z.isa := by
  let v := BitVec.ofNat 64 r.entry.base
  let flags := Flags.sub .q (a.isa.readOperand .q r.next x) v a.isa.flags
  let b := retire a ((a.isa.setFlags flags).setRip r.next)
  have nr : a.isa.rip + BitVec.ofNat 64 r.cmp.length = r.next := by
    simp [Row.next, ← rip, BitVec.ofNat_add]
  have compare : X86.step (r.test x) a.isa = b.isa := by
    have wf : wellFormed2 x (.imm v) = true := by simp [wellFormed2, Operand.isMem]
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    change (if !wellFormed2 x (.imm v) then _ else _) = _
    rw [wf]
    simp [b, retire, flags, Row.test, nr, Cpu.readOperand, v]
  have zero : flags.zf = r.matches x a.isa := by
    unfold flags
    rw [Solver.Certificate.LockCmpxchg.sub_zero, Value.trunc_q, Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [Row.matches, v, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt addr]
  have test : r.cc.eval flags = true ↔ r.matches x a.isa = r.equal := by
    cases h : r.equal <;> simp [Row.cc, h, Cc.eval, zero]
  let u : Instr := ⟨.jcc r.cc d, r.jump.length⟩
  let z := retire b (X86.step u b.isa)
  refine ⟨z, .next (b := b) (op := .user (r.test x)) ?_ ⟨live, by simp⟩ ?_
    (.next (a := b) (op := .user u) ?_ ⟨show b.isa.stopped = false from live, by simp⟩ rfl (.done z)), ?_⟩
  · exact (lift_exact ok _ _).mpr ⟨⟨r.pc, r.cmp⟩, .head _, rip.symm, cmp⟩
  · change effect (.user (r.test x)) i a = (.tau, b)
    simp only [effect, compare]
    rfl
  · refine (lift_exact ok _ _).mpr ⟨⟨r.pc + r.cmp.length, r.jump⟩, .tail _ (.head _), ?_, jump⟩
    change _ = r.next.toNat
    simp [Row.next, Nat.mod_eq_of_lt bound]
  · have lock : u.op.lockIllegal = false := rfl
    have running : b.isa.stopped = false := live
    have branch : X86.step u b.isa =
        if r.matches x a.isa = r.equal then b.isa.setRip (r.fall + d) else b.isa.setRip r.fall := by
      simp only [X86.step, running, lock, Bool.false_eq_true, ite_false]
      change (if r.cc.eval flags then b.isa.setRipChecked (r.fall + d) else _) = _
      simp only [test, Cpu.setRipChecked, canon, ↓reduceIte]
      rfl
    change Result r x a.isa (X86.step u b.isa)
    rw [branch]
    unfold Result
    split
    · exact ⟨live, rfl, rfl, zero, target⟩
    · exact ⟨live, rfl, rfl, zero, rfl⟩

/-- At each reachable cut, any live CPU at the comparison can execute
both instructions. The input determines the branch, including on reentry. -/
def contract (p : Platform) (r : Row) (x : Operand) (g : Graph) : Contract (platform p) where
  pre s := Bound r.code s.memory
  post s := ∀ i, let a : State := (s.cpus i).arch
    a.isa.rip.toNat = r.pc → a.isa.stopped = false →
    ∃ t, Steps (machine p (fromBytes r.code)) s [.tau, .tau] t ∧
      Steps (machine p (fromGraph g)) s [.tau, .tau] t ∧
      Result r x a.isa ((t.cpus i).arch : State).isa
  rely _ _ := True
  guarantee s t := t.memory = s.memory
  traceSafe _ := True

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧ f.field 16 2 = some 2 ∧ f.field 18 2 = some 62 ∧
  r.entry.valid f = true ∧
  (∃ src dst : Mapping, src.ok f ∧ dst.ok f ∧
    src.segment f ∈ img.segments ∧ dst.segment f ∈ img.segments ∧
    src.base ≤ r.pc ∧ r.pc + r.body.flatten.length ≤ src.base + src.len ∧
    dst.base ≤ r.entry.base ∧ r.entry.base + r.entry.size ≤ dst.base + dst.len) ∧
  ∃ g x d, lift r.code = some g ∧ x.isMem = r.memory ∧
    decode r.cmp = some (.user (r.test x)) ∧
    decode r.jump = some (.user ⟨.jcc r.cc d, r.jump.length⟩) ∧
    (r.fall + d).toNat = r.taken ∧
    ∀ prior, let m := load img prior
      Bound r.code m ∧ ∀ (p : Platform) (s : MachineState (platform p)), s.memory = m →
        ContractSatisfied (machine p (fromBytes r.code)) s (contract p r x g)

theorem replay {f : File} {img : Image} {src dst : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (fixed : f.field 16 2 = some 2 ∧ f.field 18 2 = some 62)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (checked : inspect f src dst r = true) : Receipt f img r := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨⟨sym, lo, hi, bound, dl, dh⟩, bytes⟩, g, lifted⟩, ops⟩ := checked
  unfold operands at ops
  split at ops <;> try contradiction
  next x v n cc d k cmp jump =>
    obtain ⟨kind, val, rfl, legal, rfl, rfl, canon, target⟩ := of_decide_eq_true ops
    have addr : r.entry.base < 2^64 := val ▸ v.isLt
    have dec : decode r.cmp = some (.user (r.test x)) := by simp [Row.test, ← val, cmp]
    refine ⟨parsed, fixed.1, fixed.2, sym, ⟨src, dst, sv, dv, sm, dm, lo, hi, dl, dh⟩,
      g, x, d, lifted, kind, dec, jump, target, fun prior => ?_⟩
    have loaded := load_loaded (parse_check parsed) prior
    have hit : Bound r.code (load img prior) :=
      Control.bound_chunks ((fetch_slice sv sm loaded lo hi).trans bytes)
    refine ⟨hit, ?_⟩
    intro p start mem
    refine checked_execution (c := contract p r x g) (show Bound r.code start.memory from mem.symm ▸ hit) ?_
      (fun _ => trivial) ?_
    · intro s init i a rip live
      obtain ⟨z, path, result⟩ := execute lifted bound dec legal jump addr canon target i a rip live
      obtain ⟨t, run, last⟩ := path.steps lifted s init rfl
      obtain ⟨_, graph, rfl, _⟩ := replay_steps (simulation p lifted) run (s₂ := s) ⟨rfl, init⟩
      exact ⟨t, run, graph, last.symm ▸ result⟩
    · intro s l t init step
      have same := text_preserved step
      exact ⟨show Bound r.code t.memory from same.symm ▸ (show Bound r.code s.memory from init), same⟩

end Solver.EndToEnd.LinkedGuard
