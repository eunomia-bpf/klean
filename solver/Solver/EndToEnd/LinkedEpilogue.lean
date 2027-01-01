import Solver.EndToEnd.LinkedWrites
import Solver.EndToEnd.LinkedExit

/-! Exit cutpoints in executable ELF64 symbols. The trace starts at the
first proposed POP. The caller need not supply a valid return address. -/
namespace Solver.EndToEnd.LinkedEpilogue
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86

abbrev Pops := List (GPR × Nat)

def plan : Pops → LinkedWrites.Plan
  | [] => [(.ret, 1)]
  | (d, n) :: ps => (.pop .q d, n) :: plan ps

/-- Read from the initial store in stack order. A later load of the same
register supersedes an earlier one. -/
def restored (m : Mem) (d : GPR) : Pops → Val → Val → Val
  | [], _, old => old
  | (r, _) :: ps, sp, old =>
    restored m d ps (sp + 8) (if r = d then m.readSize .q sp else old)

def slot (ps : Pops) (c : Cpu) : Val :=
  c.regs.get .rsp + BitVec.ofNat 64 (8 * ps.length)

structure Returned (ps : Pops) (a b : Cpu) : Prop where
  memory : b.mem = a.mem
  registers : ∀ d, d ≠ .rsp →
    b.regs.get d = restored a.mem d ps (a.regs.get .rsp) (a.regs.get d)
  stack : b.regs.get .rsp = slot ps a +
    (if canonical (a.readMem .q (slot ps a)) then 8 else 0)
  stopped : b.stopped = !canonical (a.readMem .q (slot ps a))
  target : canonical (a.readMem .q (slot ps a)) = true → b.rip = a.readMem .q (slot ps a)

theorem execution {g : Graph} (ps : Pops) (i : CpuId) (a : State)
    (live : a.isa.stopped = false) (ok : ∀ x ∈ ps, x.1 ≠ .rsp)
    (hit : LinkedWrites.graph a.isa.rip (plan ps) ⊆ g) :
    ∃ b, Path g i a (List.replicate (ps.length + 1) .tau) b ∧ Returned ps a.isa b.isa := by
  induction ps generalizing a with
  | nil =>
    let b := retire a (step ⟨.ret, 1⟩ a.isa)
    refine ⟨b, .next (op := .user ⟨.ret, 1⟩) (hit (.head _)) ⟨live, by simp⟩ rfl (.done _), ?_⟩
    have ms : a.isa.ms = none := by simpa [Cpu.stopped] using live
    constructor <;> simp [b, retire, step, live, slot, restored, Cpu.setReg, Cpu.halt, ms]
    all_goals intros; split <;> simp_all [Cpu.stopped]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm (by assumption))
  | cons x ps ih =>
    obtain ⟨d, n⟩ := x
    have ne : d ≠ .rsp := ok _ (.head _)
    let b := retire a (((a.isa.setReg .q .rsp (a.isa.regs.get .rsp + 8)).setReg .q d
      (a.isa.readMem .q (a.isa.regs.get .rsp))).advance n)
    have sp : b.isa.regs.get .rsp = a.isa.regs.get .rsp + 8 := by
      simp [b, retire, Cpu.advance, Cpu.setReg, Regs.get_set_ne _ _ _ _ ne]
    have pos : slot ps b.isa = slot ((d,n) :: ps) a.isa := by
      simp only [slot, sp, List.length_cons, Nat.mul_succ, Nat.add_comm (8 * ps.length),
        BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    obtain ⟨z, path, ret⟩ := ih b live (fun y hy => ok y (.tail _ hy))
      (fun _ h => hit (.tail _ h))
    rw [List.length_cons, List.replicate_succ]
    refine ⟨z, .next (op := .user ⟨.pop .q (.reg d), n⟩) (hit (.head _))
      ⟨live, by simp⟩ ?_ path, ret.memory, ?_, ?_, ?_, ?_⟩
    · simp [effect, step, live, b, Cpu.popValue, Cpu.writeOperand, Cpu.advance, Cpu.setRip,
        Size.bytes]
    · intro r hr
      rw [ret.registers r hr, sp, restored]
      have reg : b.isa.regs.get r = if d = r then a.isa.mem.readSize .q (a.isa.regs.get .rsp)
          else a.isa.regs.get r := by
        split
        · subst r; simp [b, retire, Cpu.advance, Cpu.setReg, Cpu.readMem]
        · rename_i h
          simp [b, retire, Cpu.advance, Cpu.setReg, Regs.get_set_ne _ _ _ _ h,
            Regs.get_set_ne _ _ _ _ hr.symm]
      rw [reg]
      rfl
    · rw [ret.stack, pos]; rfl
    · rw [ret.stopped, pos]; rfl
    · intro valid
      rw [← pos] at valid ⊢
      exact ret.target valid

structure Row where
  source : LinkedExit.Entry
  pc : Nat
  body : Control.Body
  pops : Pops

def Row.graph (r : Row) := LinkedWrites.graph (BitVec.ofNat 64 r.pc) (plan r.pops)

def Row.inside (r : Row) :=
  r.source.base ≤ r.pc ∧ r.pc + r.body.flatten.length ≤ r.source.base + r.source.size

instance (r : Row) : Decidable r.inside := by unfold Row.inside; infer_instance

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  r.source.valid f && decide r.inside &&
    decide (text.base ≤ r.pc ∧ r.pc + n ≤ text.base + text.len) &&
    f.slice (text.off + (r.pc - text.base)) n == r.body.flatten &&
    !r.pops.isEmpty && r.pops.all (fun x => decide (x.1 ≠ .rsp)) &&
    LinkedWrites.checkPlan (plan r.pops) &&
    decide (lift (layout r.pc r.body) = some r.graph)

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  parse f.bytes false = some img ∧ r.source.valid f = true ∧ r.inside ∧
  r.pops ≠ [] ∧ lift code = some r.graph ∧
  ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
    s.memory = load img before →
    ContractSatisfied (machine p (fromBytes code)) s (LinkedWrites.contract p r.graph) ∧
    ∀ i, let a : State := (s.cpus i).arch
      a.isa.rip.toNat = r.pc → a.isa.stopped = false →
      ∃ t, Steps (machine p (fromBytes code)) s (List.replicate (r.pops.length + 1) .tau) t ∧
        Returned r.pops a.isa (t.cpus i).arch.isa

theorem replay {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    Receipt f img r := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨sym, inside⟩, extent⟩, bytes⟩, nonempty⟩, dst⟩, ck⟩, lifted⟩ := ok
  refine ⟨parsed, sym, inside, nonempty, lifted, ?_⟩
  intro before p s loaded
  have bound : Bound (layout r.pc r.body) s.memory := by
    rw [loaded]
    apply Control.bound_chunks
    rw [fetch_slice valid mem (load_loaded (parse_check parsed) before) extent.1 extent.2, bytes]
  refine ⟨LinkedWrites.verified ck lifted p s bound, ?_⟩
  intro i a rip live
  obtain ⟨b, path, ret⟩ := execution (g := r.graph) r.pops i a live dst
    (by simp [Row.graph, ← rip])
  obtain ⟨t, steps, last⟩ := path.steps lifted s bound rfl
  exact ⟨t, steps, by rw [last]; exact ret⟩

theorem batch {f : File} {img : Image} {text : Mapping} {rows : List Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : rows.all (inspect f text) = true) :
    ∀ r ∈ rows, Receipt f img r :=
  fun r hr => replay parsed valid mem (List.all_eq_true.mp ok r hr)

end Solver.EndToEnd.LinkedEpilogue
