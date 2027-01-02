import Solver.Binary.Decode
import Solver.Machine.Interrupt.Shadow

/-! A register BT followed by JAE over STI. The bit is read from the
entry register file. Its provenance (for example a saved flags word)
is independent of this local control-flow and admission property. -/
namespace Solver.Machine.Interrupt.Guard
open Solver.Core Solver.Binary Solver.Binary.Artifact _root_.X86
open Shadow (Context System base admission issue environment contract)
open Arch.X86 (irqEnabled retire)

structure Window where
  pc : Nat
  test : List UInt8
  branch : List UInt8
  tail : List UInt8

def Window.branchPC (w : Window) := w.pc + w.test.length
def Window.stiPC (w : Window) := w.branchPC + w.branch.length
def Window.next (w : Window) : Slice := ⟨w.stiPC + 1, w.tail⟩
def Window.code (w : Window) : List Slice :=
  [⟨w.pc, w.test⟩, ⟨w.branchPC, w.branch⟩]

structure Test where
  size : Size
  reg : GPR
  index : Val

def Test.op (b : Test) : Op := .bit .bt b.size (.reg b.reg) (.imm b.index)

def Test.selected (b : Test) (c : Cpu) : Bool :=
  (c.getReg b.size b.reg).getLsbD ((Value.trunc b.size b.index).toNat % b.size.bits)

def identify := decodeAs (fun
  | .bit .bt z (.reg r false) (.imm n) => some ⟨z, r, n⟩
  | _ => none) Test.op

def jump (w : Window) : Instr := ⟨.jcc .ae 1, w.branch.length⟩

def check (f : File) (r : Artifact.Mapping) (w : Window) : Bool :=
  decide (r.base ≤ w.pc ∧ decode w.branch = some (.user (jump w))) &&
  canonical (BitVec.ofNat 64 (w.stiPC + 1)) &&
  (f.slice (r.off + (w.pc - r.base)) w.test.length == w.test) &&
  (f.slice (r.off + (w.branchPC - r.base)) w.branch.length == w.branch) &&
  Shadow.check f r w.stiPC true w.tail

theorem branch_result (w : Window) (b : Test) (c : Cpu)
    (rip : c.rip.toNat = w.pc) (live : c.stopped = false)
    (fits : w.stiPC + 1 < 2^64) (canon : canonical (BitVec.ofNat 64 (w.stiPC + 1)) = true) :
    let mid := X86.step ⟨b.op, w.test.length⟩ c
    let last := X86.step (jump w) mid
    mid.rip.toNat = w.branchPC ∧ mid.stopped = false ∧ last.stopped = false ∧
    last.rip.toNat = if b.selected c then w.stiPC else w.stiPC + 1 := by
  have eq : c.rip = BitVec.ofNat 64 w.pc := by rw [← rip]; simp
  have first : c.rip + BitVec.ofNat 64 w.test.length = BitVec.ofNat 64 w.branchPC := by
    rw [eq, Window.branchPC, BitVec.ofNat_add]
  have second : BitVec.ofNat 64 w.branchPC + BitVec.ofNat 64 w.branch.length =
      BitVec.ofNat 64 w.stiPC := (BitVec.ofNat_add ..).symm
  have third : BitVec.ofNat 64 w.stiPC + 1 = BitVec.ofNat 64 (w.stiPC + 1) := by
    rw [BitVec.ofNat_add]; rfl
  have small : w.branchPC < 2^64 := by unfold Window.stiPC at fits; omega
  have lock : b.op.lockIllegal = false := rfl
  have legal : (jump w).op.lockIllegal = false := rfl
  let mid := X86.step ⟨b.op, w.test.length⟩ c
  have bt : mid.rip = BitVec.ofNat 64 w.branchPC ∧ mid.stopped = false ∧
      mid.flags.cf = b.selected c := by
    simp only [mid, X86.step, live, lock, Bool.false_eq_true, ite_false]
    exact ⟨first, live, rfl⟩
  refine ⟨by rw [bt.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small], bt.2.1, ?_⟩
  change (X86.step (jump w) mid).stopped = false ∧ (X86.step (jump w) mid).rip.toNat = _
  simp only [X86.step, bt.2.1, legal, Bool.false_eq_true, ite_false]
  simp only [jump, Cc.eval, bt.2.2, bt.1, second, third, Cpu.setRipChecked, canon, ite_true]
  cases b.selected c <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true, Cpu.setRip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt (show w.stiPC < 2^64 by omega)] <;> exact ⟨bt.2.1, trivial⟩

variable {p : Platform} {k : Context} {i : CpuId} {s : System p k}

def Outcome (w : Window) (b : Test) (g : Graph) (i : CpuId) (s : System p k) : Prop :=
  let on := b.selected ((s.cpus i).arch : Arch.X86.State).isa
  ∃ u t, Steps (Binary.machine (platform (base p k)) (fromBytes w.code)) s [.tau, .tau] u ∧
    Steps (Binary.machine (platform (base p k)) (fromGraph g)) s [.tau, .tau] u ∧
    (if on then (issue p k).step u .tau t else t = u) ∧
    ((t.cpus i).arch : Arch.X86.State).isa.rip.toNat = w.next.pc ∧
    irqEnabled (t.cpus i).arch = on ∧ ((t.cpus i).arch : Arch.X86.State).shadow = on ∧
    admission i t false ∧ Shadow.Next w.next i on t ∧
    ContractSatisfied (environment p k w.next) t (contract w.next i (t.cpus i))

theorem execute {w : Window} {b : Test} {g : Graph} {ins : Instr}
    (lifted : lift w.code = some g) (bound : Bound w.code s.memory)
    (test : decode w.test = some (.user ⟨b.op, w.test.length⟩))
    (branch : decode w.branch = some (.user (jump w)))
    (fits : w.stiPC + 1 < 2^64) (canon : canonical (BitVec.ofNat 64 (w.stiPC + 1)) = true)
    (sti : s.memory (UInt64.ofNat w.stiPC) = Shadow.byte true)
    (next : Bound [w.next] s.memory) (dec : decode w.tail = some (.user ins))
    (rip : ((s.cpus i).arch : Arch.X86.State).isa.rip.toNat = w.pc)
    (live : ((s.cpus i).arch : Arch.X86.State).isa.stopped = false)
    (mode : ((s.cpus i).arch : Arch.X86.State).mode = .kernel)
    (off : irqEnabled (s.cpus i).arch = false)
    (empty : s.irq.inService i = []) : Outcome w b g i s := by
  let a : Arch.X86.State := (s.cpus i).arch
  let op : Instr := ⟨b.op, w.test.length⟩
  let mid := retire a (X86.step op a.isa)
  let last := retire mid (X86.step (jump w) mid.isa)
  let v := replaceCpu s i { s.cpus i with arch := mid }
  let u := replaceCpu v i { v.cpus i with arch := last }
  have midAt : (v.cpus i).arch = mid := by simp [v, replaceCpu]; rfl
  have lastAt : (u.cpus i).arch = last := by simp [u, replaceCpu]; rfl
  obtain ⟨pc, running, alive, dst⟩ := branch_result w b a.isa rip live fits canon
  let m := Binary.machine (platform (base p k)) (fromBytes w.code)
  have first : m.step s .tau v := by
    refine ⟨i, .user op, ⟨⟨w.pc, w.test⟩, .head _, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩
    rw [bound _ (.head _)]
    exact test
  have second : m.step v .tau u := by
    refine ⟨i, .user (jump w), ?_⟩
    simp only [midAt]
    refine ⟨⟨⟨w.branchPC, w.branch⟩, .tail _ (.head _), pc.symm, ?_⟩,
      ⟨running, by simp⟩, rfl, rfl⟩
    rw [show v.memory = s.memory from rfl, bound _ (.tail _ (.head _))]
    exact branch
  refine ⟨u, ?_⟩
  have path : Steps m s [.tau, .tau] u := .step first (.single second)
  have graph := Steps.step ((step_iff lifted bound).mp first)
    (Steps.single ((step_iff lifted (show Bound w.code v.memory from bound)).mp second))
  have disabled : irqEnabled (u.cpus i).arch = false := by rw [lastAt]; exact off
  have active : ((u.cpus i).arch : Arch.X86.State).isa.stopped = false := by
    rw [lastAt]; exact alive
  change last.isa.rip.toNat = if b.selected a.isa then w.stiPC else w.stiPC + 1 at dst
  cases h : b.selected a.isa with
  | false =>
    have addr : ((u.cpus i).arch : Arch.X86.State).isa.rip.toNat = w.next.pc := by
      rw [lastAt]; simpa [h, Window.next] using dst
    have blocked : Arch.X86.deliverable (u.cpus i).arch = false := by
      simp [Arch.X86.deliverable, disabled]
    refine ⟨u, path, graph, ?_, addr, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · exact disabled
    · rw [lastAt]; rfl
    · rw [← blocked]; exact Shadow.admission_iff i u
    · rw [← disabled]
      exact Shadow.successor dec next addr active
    · exact Shadow.satisfied dec ⟨rfl, empty, next⟩ blocked addr active
  | true =>
    have addr : ((u.cpus i).arch : Arch.X86.State).isa.rip.toNat = w.stiPC := by
      rw [lastAt]; simpa [h] using dst
    obtain ⟨t, step, cpu, _, _, enabled, shadow, immediate, following, safe⟩ :=
      Shadow.transition (s := u) (i := i) (x := w.next) dec rfl fits sti next addr active
        (by rw [lastAt]; exact mode) empty
    refine ⟨t, path, graph, ?_, ?_, enabled, ?_, ?_, ?_, safe (by simp [disabled])⟩
    · exact step
    · rw [cpu]
      change (((u.cpus i).arch : Arch.X86.State).isa.rip + 1).toNat = w.stiPC + 1
      simp [BitVec.toNat_add, addr, Nat.mod_eq_of_lt fits]
    · rw [shadow, disabled]; rfl
    · simpa [disabled] using immediate
    · exact following

def Closed (f : File) (w : Window) : Prop :=
  Shadow.Closed f w.stiPC true w.tail ∧
  ∃ img g b, Image.parse f.bytes false = some img ∧
    identify w.test = some b ∧ lift w.code = some g ∧
    (∀ before, Bound w.code (Image.load img before)) ∧
    (∀ q, Nonempty (ForwardSim (Binary.machine q (fromBytes w.code))
      (Binary.machine q (fromGraph g)) some)) ∧
    ∀ (q : Platform) (cfg : Context) (s : System q cfg) (i : CpuId),
      let a : Arch.X86.State := (s.cpus i).arch
      a.isa.rip.toNat = w.pc → a.isa.stopped = false → a.mode = .kernel →
      irqEnabled a = false → s.irq.inService i = [] →
      Outcome w b g i { s with memory := Image.load img s.memory }

theorem verified {f : File} {r : Artifact.Mapping} {w : Window} {img : Image.Image}
    (parsed : Image.parse f.bytes false = some img)
    (arch : Shadow.executable f = true) (valid : r.ok f) (member : r.segment f ∈ img.segments)
    (ok : check f r w = true) (found : (identify w.test).isSome = true) : Closed f w := by
  obtain ⟨b, test⟩ := Option.isSome_iff_exists.mp found
  have exactTest := (decodeAs_exact test).1
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨lo, branch⟩, canon⟩, btBytes⟩, jBytes⟩, flag⟩ := ok
  refine ⟨Shadow.verified parsed arch valid member flag, ?_⟩
  simp only [Shadow.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at flag
  obtain ⟨⟨⟨start, hi, fits, _⟩, raw⟩, ord⟩ := flag
  have decoded : ∃ u, decode w.tail = some (.user u) := by
    unfold Shadow.ordinary at ord
    split at ord
    all_goals first | contradiction | exact ⟨_, by assumption⟩
  obtain ⟨ins, dec⟩ := decoded
  have order : w.pc ≤ w.branchPC := Nat.le_add_right ..
  have later : w.branchPC ≤ w.stiPC := Nat.le_add_right ..
  have first : w.pc + w.test.length ≤ 2^64 := by change w.branchPC ≤ _; omega
  have second : w.branchPC + w.branch.length ≤ 2^64 := by change w.stiPC ≤ _; omega
  have lifted : lift w.code = some [(w.pc, .user ⟨b.op, w.test.length⟩),
      (w.branchPC, .user (jump w))] := by
    simp [lift, Window.code, first, second, branch, exactTest, guard]
  have loaded (before) := Image.load_loaded (Image.parse_check parsed) before
  have bound (before) : Bound w.code (Image.load img before) := by
    intro x hx
    simp only [Window.code, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (fetch_slice valid member (loaded before) lo
        (show w.pc + w.test.length ≤ r.base + r.len by change w.branchPC ≤ _; omega)).trans btBytes
    · exact (fetch_slice valid member (loaded before) (Nat.le_trans lo order)
        (show w.branchPC + w.branch.length ≤ r.base + r.len by change w.stiPC ≤ _; omega)).trans jBytes
  refine ⟨img, _, b, parsed, test, lifted, bound, fun q => ⟨Binary.simulation q lifted⟩, ?_⟩
  intro q cfg s i a rip live mode off empty
  have pair := (fetch_slice valid member (loaded s.memory) start hi).trans raw
  rw [Image.fetch, List.cons.injEq] at pair
  refine execute lifted (bound s.memory) exactTest branch fits canon pair.1 ?_ dec rip live mode off empty
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact pair.2

end Solver.Machine.Interrupt.Guard
