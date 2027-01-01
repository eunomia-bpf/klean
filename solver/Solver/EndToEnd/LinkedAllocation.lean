import Solver.Binary.MemLoop
import Solver.Certificate.LinkedStep
import Solver.Certificate.LoadMap

/-! Entry saves followed immediately by a stack reservation. Work backwards
from the final RSP. Each earlier PUSH adds one word above the range already
accounted for, while the reservation changes no memory. -/
namespace Solver.EndToEnd.LinkedAllocation
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 X86

def reserve (amount width : Nat) : Instr :=
  ⟨.bin .sub .q (.reg .rsp) (.imm (BitVec.ofNat 64 amount)), width⟩

theorem reserve_step (a : Cpu) (live : a.stopped = false) (amount width : Nat) :
    let b := X86.step (reserve amount width) a
    b.stopped = false ∧ b.rip = a.rip + BitVec.ofNat 64 width ∧
    b.regs.get .rsp = a.regs.get .rsp - BitVec.ofNat 64 amount ∧ b.mem = a.mem := by
  simp only [reserve, ↓reduceIte, X86.step, live,
    Bool.false_eq_true]
  refine ⟨live, rfl, ?_, rfl⟩
  simp [Cpu.setRip, Cpu.writeOperand, Cpu.setReg, Cpu.readOperand, Cpu.getReg,
    wellFormed2, Operand.isMem, Flags.subResult]

abbrev Saves := List (GPR × Nat)

def push (r : GPR) (width : Nat) : Instr := ⟨.push .q (.reg r), width⟩

def ops (xs : Saves) (amount width : Nat) : List Insn :=
  xs.map (fun x => .user (push x.1 x.2)) ++ [.user (reserve amount width)]

def depth (amount : Nat) (xs : Saves) := amount + 8 * xs.length

def saved (entry : Regs) (b : Cpu) (amount : Nat) : Saves → Prop
  | [] => True
  | (r, _) :: xs =>
    b.mem.readSize .q (b.regs.get .rsp + BitVec.ofNat 64 (depth amount xs)) = entry.get r ∧
    saved entry b amount xs

/-- Only offsets in [amount, limit) relative to the final RSP can change. -/
def frame (m : Mem) (b : Cpu) (amount limit : Nat) : Prop :=
  ∀ q, let off := (q - b.regs.get .rsp).toNat
    off < amount ∨ limit ≤ off → b.mem.read q = m.read q

theorem extend_frame {m : Mem} {b : Cpu} {amount limit : Nat} {p v : Val}
    (low : amount ≤ limit) (small : limit + 8 ≤ 2^64) (addr : p = b.regs.get .rsp + BitVec.ofNat 64 limit)
    (rest : frame (m.writeSize .q p v) b amount limit) :
    b.mem.readSize .q p = v ∧ frame m b amount (limit + 8) := by
  have offset (j : Nat) (hj : j < 8) :
      (p + BitVec.ofNat 64 j - b.regs.get .rsp).toNat = limit + j := by
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [← Solver.Machine.Arch.X86.readBack m p v]
    apply Mem.readN_congr
    intro j hj
    apply rest
    exact .inr (by rw [offset j hj]; omega)
  intro q off miss
  unfold off at miss
  rw [rest q (by omega)]
  let plan : Transfer.Plan := ⟨.fill, .q, false, p, 0, v⟩
  apply Transfer.frame 1 plan m
  simp only [Transfer.writes, List.append_nil, plan, Mem.span]
  intro hit
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hit
  have hj8 : j < 8 := List.mem_range.mp hj
  rw [offset j hj8] at miss
  omega

def Outcome (regs : Regs) (entry : Cpu) (b : Cpu) (xs : Saves) (amount width : Nat) : Prop :=
  b.stopped = false ∧ b.rip = entry.rip + BitVec.ofNat 64 ((xs.map Prod.snd).sum + width) ∧
  b.regs.get .rsp = entry.regs.get .rsp - BitVec.ofNat 64 (depth amount xs) ∧
  saved regs b amount xs ∧ frame entry.mem b amount (depth amount xs)

theorem execution {g : Graph} (i : CpuId) (a : State) (xs : Saves) (amount width : Nat)
    (small : depth amount xs ≤ 2^64) (valid : ∀ x ∈ xs, GPR.rsp ≠ x.1)
    (regs : Regs) (agree : ∀ x ∈ xs, a.isa.regs.get x.1 = regs.get x.1)
    (live : a.isa.stopped = false)
    (sub : ∀ x ∈ chain a.isa.rip (ops xs amount width), x ∈ g) :
    ∃ b, Path g i a (List.replicate (xs.length + 1) .tau) b ∧
      Outcome regs a.isa b.isa xs amount width := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨alive, rip, sp, mem⟩ := reserve_step _ live amount width
    refine ⟨retire a (X86.step (reserve amount width) a.isa),
      .next (op := .user (reserve amount width)) (sub _ (List.mem_cons_self ..))
        ⟨live, by simp⟩ rfl (.done _), alive, ?_, ?_, trivial, ?_⟩
    · simpa [retire] using rip
    · simpa [retire, depth] using sp
    · exact fun q _ => congrArg (fun m : Mem => m.read q) mem
  | cons head xs ih =>
    obtain ⟨r, n⟩ := head
    let c := retire a (X86.step (push r n) a.isa)
    let p := a.isa.regs.get .rsp - 8
    have step : c.isa = (a.isa.push .q (a.isa.regs.get r)).setRip
        (a.isa.rip + BitVec.ofNat 64 n) := by
      change X86.step (push r n) a.isa = _
      simp only [push, X86.step, live, Bool.false_eq_true, Op.lockIllegal,
        Cpu.readOperand, Cpu.getReg, Value.trunc_q, ↓reduceIte]
      rfl
    have pc : c.isa.rip = a.isa.rip + BitVec.ofNat 64 n := by rw [step]; rfl
    have sp : c.isa.regs.get .rsp = p := by
      rw [step]; simp [Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, p]
    have size : depth amount ((r, n) :: xs) = depth amount xs + 8 := by
      simp [depth, Nat.mul_add, Nat.add_assoc]
    rw [size] at small
    obtain ⟨b, path, alive, rip, rsp, slots, keep⟩ := ih c (by omega)
      (fun x h => valid x (by simp [h])) (by
        intro x h
        have ne := valid x (by simp [h])
        rw [step, ← agree x (by simp [h])]
        simp [Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, Regs.get_set_ne _ _ _ _ ne])
      (by rw [step]; exact live) (by
        rw [pc]
        exact fun x h => sub x (List.mem_cons_of_mem _ h))
    rw [sp] at rsp
    have addr : p = b.isa.regs.get .rsp + BitVec.ofNat 64 (depth amount xs) := by
      rw [rsp, BitVec.sub_add_cancel]
    rw [step] at keep
    obtain ⟨word, outside⟩ := extend_frame (p := p) (m := a.isa.mem)
      (v := a.isa.regs.get r) (Nat.le_add_right ..) small addr keep
    rw [List.length_cons, List.replicate_succ]
    refine ⟨b, .next (op := .user (push r n)) (sub _ (List.mem_cons_self ..))
      ⟨live, by simp⟩ rfl path, alive, ?_, ?_, ?_, size.symm ▸ outside⟩
    · simp only [rip, pc, List.map_cons, List.sum_cons, Nat.add_assoc, BitVec.ofNat_add,
        BitVec.add_assoc]
    · rw [size, Nat.add_comm, BitVec.ofNat_add, rsp, ← BitVec.sub_sub]; rfl
    · rw [saved, ← addr]
      exact ⟨word.trans (agree (r, n) (List.mem_cons_self ..)), slots⟩

/-- The symbol may continue after the allocation. The proof covers exactly
the proposed entry bytes, including the final instruction. -/
structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  extent : Nat
  body : Control.Body
  landing : Bool
  saves : Saves
  amount : Nat
  width : Nat

def Row.graph (r : Row) : Graph :=
  chain (BitVec.ofNat 64 r.pc)
    ((if r.landing then [.user ⟨.endbr64, 4⟩] else []) ++ ops r.saves r.amount r.width)

def Row.valid (r : Row) : Prop :=
  r.saves ≠ [] ∧ (∀ x ∈ r.saves, GPR.rsp ≠ x.1) ∧
  0 < r.amount ∧ r.amount < 2^31 ∧ depth r.amount r.saves < 2^64

instance (r : Row) : Decidable r.valid := by unfold Row.valid; infer_instance

def Row.result (r : Row) (a b : Cpu) : Prop :=
  Outcome a.regs (a.setRip (a.rip + (if r.landing then 4 else 0))) b r.saves r.amount r.width

theorem entry {r : Row} (ok : r.valid) (i : CpuId) (a : State)
    (pc : a.isa.rip = BitVec.ofNat 64 r.pc) (live : a.isa.stopped = false) :
    ∃ b, Path r.graph i a (List.replicate (r.saves.length + 1 + r.landing.toNat) .tau) b ∧
      r.result a.isa b.isa := by
  obtain ⟨_, valid, _, _, small⟩ := ok
  cases h : r.landing with
  | false =>
    obtain ⟨b, path, post⟩ := execution (g := r.graph) i a r.saves r.amount r.width
      (Nat.le_of_lt small) valid a.isa.regs (fun _ _ => rfl) live (by
        simp only [Row.graph, h, Bool.false_eq_true, ↓reduceIte, List.nil_append, pc]
        exact fun _ hit => hit)
    refine ⟨b, path, ?_⟩
    simpa [Row.result, h, Outcome, Cpu.setRip] using post
  | true =>
    let c := retire a (X86.step ⟨.endbr64, 4⟩ a.isa)
    have next : c.isa = a.isa.setRip (a.isa.rip + 4) := by
      change X86.step ⟨.endbr64, 4⟩ a.isa = _
      simp only [X86.step, live, Bool.false_eq_true, ↓reduceIte]
      rfl
    obtain ⟨b, path, post⟩ := execution (g := r.graph) i c r.saves r.amount r.width
      (Nat.le_of_lt small) valid a.isa.regs (by rw [next]; exact fun _ _ => rfl)
      (by rw [next]; exact live) (by
        rw [next]
        simp only [Row.graph, h, ↓reduceIte, List.cons_append, List.nil_append, chain, Cpu.setRip, pc]
        exact fun _ hit => List.mem_cons_of_mem _ hit)
    rw [next] at post
    rw [show Bool.toNat true = 1 from rfl, List.replicate_succ]
    refine ⟨b, .next (op := .user ⟨.endbr64, 4⟩) ?_ ⟨live, by simp⟩ rfl path, ?_⟩
    · rw [Row.graph, h, pc]; exact List.mem_cons_self ..
    · simpa only [Row.result, h, ↓reduceIte] using post

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  decide (text.base ≤ r.pc ∧ r.pc + n ≤ text.base + text.len ∧ n ≤ r.extent) &&
    f.function r.table r.symbol r.pc r.extent &&
    f.slice (text.off + (r.pc - text.base)) n == r.body.flatten &&
    decide (r.valid ∧ lift (layout r.pc r.body) = some r.graph)

def contract (p : Platform) : Contract (platform p) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := t.memory = s.memory ∧ ∃ i,
    (∀ j, j ≠ i → t.cpus j = s.cpus j) ∧
    Solver.Certificate.LinkedFlow.frame true (s.cpus i).arch.isa (t.cpus i).arch.isa
  traceSafe _ := True

/-- Every reachable step writes at most the quadword below the old RSP.
The stronger endpoint result below also identifies its entry value. -/
theorem verified {r : Row} {code : List Slice} (lifted : lift code = some r.graph)
    (p : Platform) (s : MachineState (platform p)) (bound : Bound code s.memory) :
    ContractSatisfied (machine p (fromBytes code)) s (contract p) := by
  apply Solver.Binary.verified lifted bound
  refine Solver.Binary.checked_execution trivial (fun _ _ => trivial) (fun _ => trivial) ?_
  rintro u l t _ ⟨i, op, hit, live, _, rfl⟩
  refine ⟨trivial, rfl, i, fun j ne => by simp [replaceCpu, ne], ?_⟩
  simp only [replaceCpu, ↓reduceIte]
  have member {pc : Val} {addr : Nat} {ys : List Insn} (h : (addr, op) ∈ chain pc ys) :
      op ∈ ys := by
    induction ys generalizing pc with
    | nil => simp [chain] at h
    | cons y ys ih =>
      rw [chain, List.mem_cons] at h
      exact List.mem_cons.mpr (h.imp (fun eq => congrArg Prod.snd eq) (fun h => ih h))
  have instr := member hit
  simp only [ops, List.mem_append, List.mem_map, List.mem_singleton] at instr
  have alive := live.1
  rcases instr with landing | (⟨⟨d, n⟩, _, rfl⟩ | rfl)
  · split at landing
    · obtain rfl := List.mem_singleton.mp landing
      left
      simp only [effect, retire, X86.step, alive, Bool.false_eq_true, ↓reduceIte]
      rfl
    · contradiction
  · refine .inr ⟨rfl, (u.cpus i).arch.isa.regs.get d, ?_⟩
    simp only [effect, retire, push, X86.step, alive, Bool.false_eq_true, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Value.trunc_q, ↓reduceIte]
    rfl
  · exact .inl (reserve_step _ alive r.amount r.width).2.2.2

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  r.body.flatten.length ≤ r.extent ∧ r.valid ∧ lift code = some r.graph ∧
  ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
    s.memory = load img before →
    ContractSatisfied (machine p (fromBytes code)) s (contract p) ∧
    ∀ i, let a : State := (s.cpus i).arch
      a.isa.rip = BitVec.ofNat 64 r.pc → a.isa.stopped = false →
      ∃ t, Steps (machine p (fromBytes code)) s
        (List.replicate (r.saves.length + 1 + r.landing.toNat) .tau) t ∧
        r.result a.isa (t.cpus i).arch.isa

theorem batch {f : File} {img : Image} {text : Mapping} {rows : List Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : rows.all (inspect f text) = true) :
    ∀ r ∈ rows, Receipt f img r := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨lo, hi, size⟩, sym⟩, bytes⟩, good, lifted⟩ := h
  refine ⟨parsed, sym, size, good, lifted, ?_⟩
  intro before p s loaded
  have bound : Bound (layout r.pc r.body) s.memory := by
    rw [loaded]
    obtain ⟨_, same, bound⟩ := installed (xs := r.body) parsed valid mem ⟨lo, hi⟩ bytes rfl
    cases Option.some.inj (same.symm.trans parsed)
    exact bound before
  refine ⟨verified lifted p s bound, ?_⟩
  intro i a rip live
  obtain ⟨b, path, post⟩ := entry good i a rip live
  obtain ⟨t, steps, last⟩ := path.steps lifted s bound rfl
  exact ⟨t, steps, by rw [last]; exact post⟩

end Solver.EndToEnd.LinkedAllocation
