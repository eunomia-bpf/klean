import Solver.EndToEnd.LinkedExit
import Solver.EndToEnd.LinkedPointer

/-! Direct tail jumps in one loaded ELF64 image. A straight-line source ends
with the RIP of a sized function entry. A straight-line destination continues
with the same registers, flags and memory. -/
namespace Solver.EndToEnd.LinkedTail
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image
open Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedExit
open Solver.Machine.Arch.X86 _root_.X86

variable {p : Platform} {i : CpuId}

/-- Displacement of the direct jump that ends a block. -/
def displacement (xs : Block) : Option Val :=
  match xs.getLast?.bind LinkedBlock.decode with
  | some (.jump d) => some d
  | _ => none

/-- Either the RIP is already `goal`, or the instructions left lead there. -/
def Aimed (goal : Val) (i : CpuId) (s : State p) : Prop :=
  Good s i ∧
  if code s i = [] then (cpu s i).rip = goal ∧ (cpu s i).stopped = false
  else ∃ d, displacement (code s i) = some d ∧
    (cpu s i).rip + BitVec.ofNat 64 (code s i).flatten.length + d = goal

theorem Aimed.step {goal : Val} {s t : State p} {l : Label}
    (canon : canonical goal = true) (ok : Aimed goal i s)
    (move : (machine p i true).step s l t) :
    Aimed goal i t ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory := by
  obtain ⟨good, aim⟩ := ok
  have more : code s i ≠ [] := fun h => by simp [machine, h] at move
  obtain ⟨u, det, lifted, next, mem, ram, _⟩ := advance good more
  obtain ⟨_, rfl⟩ := (det l t).mp move
  refine ⟨⟨next, ?_⟩, mem, ram⟩
  rw [ite_eq_right more] at aim
  obtain ⟨d, last, sum⟩ := aim
  obtain ⟨_, ck, ready⟩ := good
  have live := (ready more).1
  cases h : code s i with
  | nil => exact absurd h more
  | cons x xs =>
    rw [h] at ck sum last
    obtain ⟨a, dec, _, _, linear⟩ := checked_head ck live
    have result : t = install s i (a.run x.length (cpu s i)) xs := by
      simpa [machine, h, dec] using lifted
    subst t
    simp only [code_install, cpu_install]
    cases xs with
    | nil =>
      have eq : a = .jump d := by
        simp only [displacement, List.getLast?_singleton, Option.bind_some, dec] at last
        cases a <;> simp_all
      subst a
      have target : (cpu s i).rip + BitVec.ofNat 64 x.length + d = goal := by
        simpa using sum
      have lock : (Op.jmp (.rel d)).lockIllegal = false := rfl
      have exec : (LinkedBlock.Action.jump d).run x.length (cpu s i) = (cpu s i).setRip goal := by
        simp only [LinkedBlock.Action.run, LinkedBlock.Action.op, X86.step, live, lock,
          Bool.false_eq_true, ite_false, target, Cpu.setRipChecked, canon]
        rfl
      rw [ite_eq_left rfl, exec]
      exact ⟨Cpu.setRip_rip .., live⟩
    | cons y ys =>
      obtain ⟨pc, _⟩ := linear (by simp)
      rw [ite_eq_right (show y :: ys ≠ [] by simp)]
      refine ⟨d, ?_, ?_⟩
      · simpa only [displacement, List.getLast?_cons_cons] using last
      · rw [← sum, pc, List.flatten_cons (l := x), List.length_append, BitVec.ofNat_add]
        simp only [BitVec.add_assoc]

theorem Aimed.steps {goal : Val} {s t : State p} {tr : Trace} (canon : canonical goal = true)
    (ok : Aimed goal i s) (path : Steps (machine p i true) s tr t) :
    Aimed goal i t ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory := by
  induction path with
  | refl => exact ⟨ok, rfl, rfl⟩
  | step first _ ih =>
    obtain ⟨next, mem, ram⟩ := ok.step canon first
    obtain ⟨final, mem', ram'⟩ := ih next
    exact ⟨final, mem'.trans mem, ram'.trans ram⟩

structure Row where
  source : Entry
  body : Block
  target : Entry
  /-- The first instruction at the destination. -/
  first : List UInt8
  /-- The destination's straight-line block, empty when only the RIP is claimed. -/
  next : Block

def Row.goal (r : Row) : Val := BitVec.ofNat 64 r.target.base

def Row.aims (r : Row) : Bool :=
  match displacement r.body with
  | none => false
  | some d => BitVec.ofNat 64 r.source.base + BitVec.ofNat 64 r.body.flatten.length + d == r.goal

def inspect (f : File) (src dst : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  let m := r.next.flatten.length
  r.source.valid f && r.target.valid f &&
  decide (n ≤ r.source.size ∧ src.base ≤ r.source.base ∧ r.source.base + n ≤ src.base + src.len) &&
  (f.slice (src.off + (r.source.base - src.base)) n).map UInt8.toBitVec == r.body.flatten &&
  accept r.source.base r.body && r.aims &&
  canonical r.goal && decide (r.target.base < 2^64) &&
  decide (r.first.length ≤ r.target.size ∧ dst.base ≤ r.target.base ∧
    r.target.base + r.first.length ≤ dst.base + dst.len) &&
  f.slice (dst.off + (r.target.base - dst.base)) r.first.length == r.first &&
  (Solver.Binary.decode r.first).isSome &&
  (r.next.isEmpty ||
    (accept r.target.base r.next && decide (m ≤ r.target.size ∧ r.target.base + m ≤ dst.base + dst.len) &&
      (f.slice (dst.off + (r.target.base - dst.base)) m).map UInt8.toBitVec == r.next.flatten))

/-- Enter the source block over the loaded image, whatever the prior registers. -/
def start (m : Mem) (r : Row) (s : State p) (i : CpuId) : State p :=
  install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 r.source.base, ms := none } r.body

/-- The destination starts from the state the jump left. Only the block of
pending instructions is replaced. -/
def Continues (i : CpuId) (t : State p) (xs : Block) : Prop :=
  let u := install t i (cpu t i) xs
  cpu u i = cpu t i ∧ u.memory = t.memory ∧
  ContractSatisfied (machine p i true) u (contract p i) ∧
  ∃ v, Steps (machine p i true) u (List.replicate xs.length .tau) v ∧
    Steps (machine p i false) u (List.replicate xs.length .tau) v ∧ code v i = []

def Transfers (m : Mem) (r : Row) (s : State p) (i : CpuId) : Prop :=
  let a := start m r s i
  ContractSatisfied (machine p i true) a (contract p i) ∧
  (∀ tr t, Steps (machine p i true) a tr t → code t i = [] →
    (cpu t i).rip.toNat = r.target.base ∧ (cpu t i).stopped = false ∧
    (cpu t i).mem = m ∧ t.memory = mirror m ∧
    fetch t.memory (cpu t i).rip.toNat r.first.length = r.first ∧
    (r.next ≠ [] → Continues i t r.next)) ∧
  ∃ t, Steps (machine p i true) a (List.replicate r.body.length .tau) t ∧
    Steps (machine p i false) a (List.replicate r.body.length .tau) t ∧ code t i = []

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧ r.source.valid f = true ∧ r.target.valid f = true ∧
  (∃ op, Solver.Binary.decode r.first = some op) ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId), Transfers m r s i

theorem replay {f : File} {img : Image} {src dst : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (ok : inspect f src dst r = true) : Receipt f img r := by
  simp only [inspect, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.isEmpty_iff, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨srcSym, dstSym⟩, _, sl, sh⟩, raw⟩, sourceOk⟩, aims⟩, canon⟩, small⟩,
    _, dl, dh⟩, firstRaw⟩, op, dec⟩, rest⟩ := ok
  refine ⟨parsed, srcSym, dstSym, ⟨op, dec⟩, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, fun p s i => ?_⟩
  let m := LinkedPointer.store img prior
  let a := start m r s i
  have bytes : Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 r.source.base)
      r.body.flatten.length = r.body.flatten := by
    rw [LinkedPointer.fetch_mirror, fetch_slice sv sm loaded sl sh, raw]
  have good : Good a i := by
    simp only [Good, a, start, cpu_install, code_install]
    exact ⟨rfl, (Bool.and_eq_true_iff.mp sourceOk).2, fun _ => ⟨rfl, bytes⟩⟩
  have ne : r.body ≠ [] := by
    intro h
    simp [accept, h] at sourceOk
  have aimed : Aimed r.goal i a := by
    refine ⟨good, ?_⟩
    have xs : code a i = r.body := code_install ..
    rw [xs, ite_eq_right ne]
    unfold Row.aims at aims
    split at aims
    · contradiction
    next d found =>
      refine ⟨d, found, ?_⟩
      simpa only [a, start, cpu_install, beq_iff_eq] using aims
  have run := good.execution
  rw [show code a i = r.body from code_install ..] at run
  refine ⟨verified good, fun tr t path done => ?_, run⟩
  obtain ⟨⟨after, final⟩, mem, ram⟩ := aimed.steps canon path
  rw [ite_eq_left done] at final
  obtain ⟨rip, live⟩ := final
  have kept : (cpu t i).mem = m := mem.trans (congrArg Cpu.mem (cpu_install ..))
  have shared : t.memory = mirror m := ram.trans rfl
  have here : (cpu t i).rip.toNat = r.target.base := by
    rw [rip, Row.goal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  refine ⟨here, live, kept, shared, ?_, fun more => ?_⟩
  · rw [shared, here, fetch_slice dv dm loaded dl dh, firstRaw]
  · obtain ⟨⟨targetOk, _, th⟩, body⟩ := rest.resolve_left more
    have hit : Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 r.target.base)
        r.next.flatten.length = r.next.flatten := by
      rw [LinkedPointer.fetch_mirror, fetch_slice dv dm loaded dl th, body]
    have valid : Good (install t i (cpu t i) r.next) i := by
      simp only [Good, cpu_install, code_install]
      refine ⟨rfl, (Bool.and_eq_true_iff.mp targetOk).2, fun _ => ⟨live, ?_⟩⟩
      rw [kept, rip]
      exact hit
    have onward := valid.execution
    rw [show code (install t i (cpu t i) r.next) i = r.next from code_install ..] at onward
    refine ⟨cpu_install .., ?_, verified valid, onward⟩
    change mirror (cpu t i).mem = t.memory
    rw [kept, shared]

end Solver.EndToEnd.LinkedTail
