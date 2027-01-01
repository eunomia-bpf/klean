import Solver.Machine.Device.SerialPort
import Solver.Certificate.LinkedPort
import Solver.EndToEnd.LinkedGraph
import Solver.Binary.Artifact

/-! A polling driver invoking linked instruction fragments. The driver
supplies the entries and arguments. No control-flow path between separate
fragments or progress of the device is inferred from their presence. -/
namespace Solver.EndToEnd.SerialTrace
open Solver.Core Solver.Machine.Image Solver.Binary.Artifact
open Solver.Machine hiding Mapping
open Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.PortIO
open Solver.Certificate.LinkedPort Solver.Machine.SerialPort

abbrev input : Instruction := ⟨.input, .byte, none⟩
abbrev output : Instruction := ⟨.output, .byte, none⟩

structure Sites where
  rx : Nat
  test : Nat
  tx : Nat

def byte (b : UInt8) : X86.Val := BitVec.ofNat 64 b.toNat

def testNode (mask : UInt8) : LinkedGraph.Node :=
  .scalar (.alu .b .test .rax (.imm (mask.toBitVec.signExtend 64)))

def fall (pc : Nat) : X86.Val := BitVec.ofNat 64 pc + 2 + 2

def backEdge (pc : Nat) (disp : X86.Val) : Bool :=
  let dst := fall pc + disp
  X86.canonical dst && dst != fall pc && dst.toNat ≤ pc

/-- The driver retries on the taken edge of the decoded zero branch. -/
def advance (m : PhysicalMemory) (pc : Nat) (cpu : X86.Cpu) : Option Bool := do
  let a ← LinkedGraph.decodeNode ((fetch m pc 2).map UInt8.toBitVec)
  let branch ← LinkedGraph.decodeNode ((fetch m (pc+2) 2).map UInt8.toBitVec)
  let next := a.run 2 { cpu with rip := BitVec.ofNat 64 pc }
  return (branch.run 2 next).rip == fall pc

theorem trunc_nat (z : X86.Size) (v : X86.Val) :
    (X86.Value.trunc z v).toNat = v.toNat % 2^z.bits := by
  rw [X86.Value.trunc, BitVec.toNat_and,
    show z.mask.toNat = 2^z.bits - 1 by cases z <;> decide, Nat.and_two_pow_sub_one_eq_mod]

theorem byte_nat (v : UInt8) : (X86.Value.trunc .b (byte v)).toNat = v.toNat := by
  have h : v.toNat < 256 := v.toBitVec.isLt
  rw [trunc_nat, byte, BitVec.toNat_ofNat, X86.Size.bits]
  omega

theorem mask_byte (v : UInt8) :
    X86.Value.trunc .b (v.toBitVec.signExtend 64) = X86.Value.trunc .b (byte v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [X86.Value.trunc_getLsbD, X86.Size.bits]
  by_cases h : i < 8
  · simp only [BitVec.getLsbD_signExtend, hi, h, decide_true, ite_true, byte, BitVec.getLsbD_ofNat]
    rfl
  · simp [h]

theorem decision (c : SerialPort.Config) (v : UInt8) (cpu : X86.Cpu) (live : cpu.stopped = false)
    (al : cpu.getReg .b .rax = X86.Value.trunc .b (byte v)) :
    (!X86.Cc.e.eval (((testNode c.mask).run 2 cpu).flags)) = c.ready v := by
  have legal : (X86.Op.bin .test .b (.reg .rax)
    (.imm (c.mask.toBitVec.signExtend 64))).lockIllegal = false := rfl
  have operands : (!X86.wellFormed2 (.reg .rax) (.imm (c.mask.toBitVec.signExtend 64))) = false := rfl
  simp only [testNode, LinkedGraph.Node.run, LinkedBlock.Action.run, LinkedBlock.Action.op,
    X86.step, operands, legal, live, Bool.false_eq_true, ite_false, X86.Cpu.readOperand, al, mask_byte,
    X86.Cc.eval, X86.Cpu.setRip, X86.Cpu.setFlags, X86.Flags.logic, X86.Flags.fromResult,
    X86.Value.isZero, X86.Value.trunc_trunc]
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  have small : v.toNat &&& c.mask.toNat < 256 :=
    Nat.lt_of_le_of_lt Nat.and_le_left v.toBitVec.isLt
  simp only [beq_iff_eq, ← BitVec.toNat_inj, ← UInt8.toNat_inj, trunc_nat .b
    (X86.Value.trunc .b (byte v) &&& X86.Value.trunc .b (byte c.mask)),
    BitVec.toNat_and, byte_nat, UInt8.toNat_and, UInt8.toNat_zero,
    X86.Size.bits, Nat.mod_eq_of_lt small]
  rfl

variable {p : Platform} {c : SerialPort.Config} {i d : Nat} {s : System p}

/-- Supply only the instruction entry and its register arguments. -/
def enter (s : System p) (i pc : Nat) (port : UInt16) (arg : UInt8) : System p :=
  let a := arch s i
  let cpu := ((a.isa.setReg .b .rax (byte arg)).setReg .w .rdx (BitVec.ofNat 64 port.toNat))
  replaceCpu s i { s.cpus i with arch := { a with isa := { cpu with rip := BitVec.ofNat 64 pc } } }

def Live (s : System p) (i : CpuId) : Prop :=
  (arch s i).mode = .kernel ∧ (arch s i).isa.stopped = false ∧ s.bus = []

def Retires (c : SerialPort.Config) (i d pc : Nat) (op : Instruction)
    (s : System p) (l : Label) (t : System p) : Prop :=
  let M := Solver.Certificate.LinkedPort.machine p c.bank i d pc 1
  ContractSatisfied M s (contract c.bank i d pc op s) ∧ M.step s l t

theorem dx (s : System p) (i pc : Nat) (port : UInt16) (arg : UInt8) :
    ((arch (enter s i pc port arg) i).isa.getReg .w .rdx).toNat.toUInt16 = port := by
  simp only [enter, arch, replaceCpu, ite_true]
  change ((((s.cpus i).arch.isa.setReg .b .rax (byte arg)).setReg .w .rdx
    (BitVec.ofNat 64 port.toNat)).getReg .w .rdx).toNat.toUInt16 = _
  rw [X86.Cpu.getReg_setReg_same, X86.Value.trunc_writeView, trunc_nat, BitVec.toNat_ofNat, X86.Size.bits]
  have h : port.toNat < 65536 := port.toBitVec.isLt
  rw [Nat.mod_eq_of_lt (show port.toNat < 2^64 by omega), Nat.mod_eq_of_lt h]
  simp

theorem al (s : System p) (i pc : Nat) (port : UInt16) (arg : UInt8) :
    ((arch (enter s i pc port arg) i).isa.getReg .b .rax).toNat.toUInt64 = arg.toUInt64 := by
  simp only [enter, arch, replaceCpu, ite_true]
  change ((((s.cpus i).arch.isa.setReg .b .rax (byte arg)).setReg .w .rdx
    (BitVec.ofNat 64 port.toNat)).getReg .b .rax).toNat.toUInt64 = _
  rw [X86.Cpu.getReg_setReg_ne _ _ _ _ _ _ (by decide), X86.Cpu.getReg_setReg_same,
    X86.Value.trunc_writeView, byte_nat]
  simp

theorem entry (live : Live s i) {pc : Nat} (bound : pc < 2^64) (port : UInt16) (v : UInt8) :
    Ready (enter s i pc port v) i pc := by
  simp only [Ready, enter, replaceCpu, arch, ite_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  exact ⟨trivial, live.1, live.2.1⟩

theorem poll_step (live : Live s i) {pc : Nat} (bound : pc < 2^64)
    (dec : decode (fetch s.memory pc 1) = some input) (v : UInt8) :
    ∃ t, Retires c i d pc input (enter s i pc c.status 0) (poll c i v) t ∧
      Live t i ∧ t.memory = s.memory ∧ (arch t i).isa.getReg .b .rax = X86.Value.trunc .b (byte v) := by
  let u := enter s i pc c.status 0
  have port : input.port (arch u i) = c.status := dx ..
  have sample : (X86.Value.trunc .b (byte v)).toNat.toUInt64 = v.toUInt64 := by
    rw [byte_nat]; simp
  obtain ⟨cert, step⟩ := verified (cfg := c.bank) (d := d) (entry live bound c.status 0)
    dec (by decide)
  refine ⟨finish u i d input (byte v) (s.devices d) [], ⟨cert, (step _ _).mpr
    ⟨byte v, s.devices d, [], ?_, ?_, rfl⟩⟩, ?_, rfl, ?_⟩
  · have req : request input (arch u i) (byte v) = ⟨.pio, c.status.toUInt64, 1, v.toUInt64, false⟩ := by
      change Bus.Access.mk .pio (input.port (arch u i)).toUInt64 1
        (X86.Value.trunc .b (byte v)).toNat.toUInt64 false = _
      rw [port, sample]
    rw [req, show u.bus = [] from live.2.2]
    exact SerialPort.read c (s.devices d) v
  · change poll c i v = .vis (.portIn i (input.port (arch u i)) 1
      (X86.Value.trunc .b (byte v)).toNat.toUInt64)
    rw [port, sample]; rfl
  · simp only [Live, finish, replaceCpu, arch, ite_true, u, enter]
    exact ⟨live.1, live.2.1, rfl⟩
  · simp [arch, finish, replaceCpu, input, Instruction.finish, retire, X86.Cpu.advance,
      X86.Cpu.getReg, X86.Cpu.setReg, Width.size]

theorem send_step (ok : c.valid = true) (live : Live s i) {pc : Nat} (bound : pc < 2^64)
    (dec : decode (fetch s.memory pc 1) = some output) (b : UInt8) :
    ∃ t, Retires c i d pc output (enter s i pc c.base b) (send c i b) t ∧
      Live t i ∧ t.memory = s.memory := by
  let u := enter s i pc c.base b
  have port : output.port (arch u i) = c.base := dx ..
  have data : ((arch u i).isa.getReg .b .rax).toNat.toUInt64 = b.toUInt64 := al ..
  obtain ⟨cert, step⟩ := verified (cfg := c.bank) (d := d) (entry live bound c.base b)
    dec (by decide)
  obtain ⟨bank, issue⟩ := SerialPort.write c ok (s.devices d) b
  refine ⟨finish u i d output 0 bank [], ⟨cert, (step _ _).mpr
    ⟨0, bank, [], ?_, ?_, rfl⟩⟩, ?_, rfl⟩
  · have req : request output (arch u i) 0 = ⟨.pio, c.base.toUInt64, 1, b.toUInt64, true⟩ := by
      change Bus.Access.mk .pio (output.port (arch u i)).toUInt64 1
        ((arch u i).isa.getReg .b .rax).toNat.toUInt64 true = _
      rw [port, data]
    rw [req, show u.bus = [] from live.2.2]
    exact issue
  · change send c i b = .vis (.portOut i (output.port (arch u i)) 1
      ((arch u i).isa.getReg .b .rax).toNat.toUInt64)
    rw [port, data]; rfl
  · simp only [Live, finish, replaceCpu, arch, ite_true, u, enter]
    exact ⟨live.1, live.2.1, rfl⟩

structure Bound (x : Sites) (mask : UInt8) (m : PhysicalMemory) : Prop where
  rx : x.rx < 2^64
  tx : x.tx < 2^64
  read : decode (fetch m x.rx 1) = some input
  write : decode (fetch m x.tx 1) = some output
  test : LinkedGraph.decodeNode ((fetch m x.test 2).map UInt8.toBitVec) = some (testNode mask)
  branch : ∃ disp, LinkedGraph.decodeNode ((fetch m (x.test+2) 2).map UInt8.toBitVec) =
    some (.branch .e disp) ∧ backEdge x.test disp = true

variable {x : Sites}

theorem fall_iff {pc : Nat} {disp : X86.Val} (cpu : X86.Cpu)
    (live : cpu.stopped = false) (rip : cpu.rip + 2 = fall pc)
    (back : backEdge pc disp = true) :
    (((LinkedGraph.Node.branch .e disp).run 2 cpu).rip == fall pc) = !X86.Cc.e.eval cpu.flags := by
  simp only [backEdge, Bool.and_eq_true, bne_iff_ne] at back
  have legal : (X86.Op.jcc .e disp).lockIllegal = false := rfl
  simp only [LinkedGraph.Node.run, X86.step, live, legal, Bool.false_eq_true, ite_false,
    show BitVec.ofNat 64 2 = 2 from rfl, rip]
  split <;> simp_all [X86.Cpu.setRipChecked, X86.Cpu.setRip]

theorem branch_result (h : Bound x c.mask s.memory) (v : UInt8)
    (live : (arch s i).isa.stopped = false)
    (value : (arch s i).isa.getReg .b .rax = X86.Value.trunc .b (byte v)) :
    advance s.memory x.test (arch s i).isa = some (c.ready v) := by
  obtain ⟨disp, branch, back⟩ := h.branch
  simp only [advance, h.test, branch, Option.bind_eq_bind, Option.bind_some, pure]
  let cpu := { (arch s i).isa with rip := BitVec.ofNat 64 x.test }
  let a := LinkedBlock.Action.alu .b .test .rax (.imm (c.mask.toBitVec.signExtend 64))
  obtain ⟨rip, alive⟩ := (a.frame 2 cpu live rfl).2 rfl
  exact congrArg some ((fall_iff (a.run 2 cpu) alive (congrArg (· + 2) rip) back).trans
    (decision c v cpu live value))

/-- Poll, inspect the actual AL result, and consume one byte only on
fall-through. The output label is determined by the concrete machine. -/
inductive Runs (c : SerialPort.Config) (x : Sites) (i d : Nat) :
    System p → List UInt8 → List UInt8 → Trace → Prop where
  | done (s vs) : Runs c x i d s vs [] []
  | stop (s bs) : Runs c x i d s [] bs []
  | retry {s t v vs b bs tr} :
      Retires c i d x.rx input (enter s i x.rx c.status 0) (poll c i v) t →
      advance t.memory x.test (arch t i).isa = some false →
      Runs c x i d t vs (b :: bs) tr →
      Runs c x i d s (v :: vs) (b :: bs) (poll c i v :: tr)
  | emit {s t u v vs b bs l tr} :
      Retires c i d x.rx input (enter s i x.rx c.status 0) (poll c i v) t →
      advance t.memory x.test (arch t i).isa = some true →
      Retires c i d x.tx output (enter t i x.tx c.base b) l u →
      Runs c x i d u vs bs tr →
      Runs c x i d s (v :: vs) (b :: bs) (poll c i v :: l :: tr)

theorem execute (ok : c.valid = true) (vs bs : List UInt8)
    (bound : Bound x c.mask s.memory) (live : Live s i) :
    Runs c x i d s vs bs (trace c i vs bs) := by
  induction vs generalizing bs s with
  | nil => exact .stop _ _
  | cons v vs ih =>
    cases bs with
    | nil => exact .done _ _
    | cons b bs =>
      obtain ⟨t, rd, alive, mem, value⟩ := poll_step (c := c) (d := d) live bound.rx bound.read v
      have ht : Bound x c.mask t.memory := mem.symm ▸ bound
      have edge := branch_result ht v alive.2.1 value
      rw [trace_cons]
      split
      next yes =>
        obtain ⟨u, wr, next, same⟩ := send_step (d := d) ok alive ht.tx ht.write b
        exact .emit rd (by rw [edge, yes]) wr (ih _ (same.symm ▸ ht) next)
      next no => exact .retry rd (by simp [edge, no]) (ih _ ht alive)

theorem read_effect {t : System p} {v : UInt8} (h : Bound x c.mask s.memory)
    (rd : Retires c i d x.rx input (enter s i x.rx c.status 0) (poll c i v) t) :
    Bound x c.mask t.memory ∧ advance t.memory x.test (arch t i).isa = some (c.ready v) := by
  have ex := ((verified (cfg := c.bank) (d := d) rd.1.initPre h.read (by decide)).2 _ _).mp rd.2
  have ht : Bound x c.mask t.memory := by rw [(exchange_effect ex).1]; exact h
  refine ⟨ht, branch_result (s := t) ht v ?_ ?_⟩
  · obtain ⟨reply, bank, q, _, _, rfl⟩ := ex
    simp only [arch, finish, replaceCpu, ite_true]
    exact rd.1.initPre.2.2
  · have ready : Ready (enter s i x.rx c.status 0) i x.rx := rd.1.initPre
    obtain ⟨j, _, _, eq⟩ := PortIO.transfer _ _ (exchange_step ex ready.2.1 ready.2.2)
    change poll c i v = .vis (.portIn j _ 1 ((arch t j).isa.getReg .b .rax).toNat.toUInt64) at eq
    obtain ⟨rfl, _, _, same⟩ := Event.portIn.inj (Label.vis.inj eq)
    apply BitVec.eq_of_toNat_eq
    rw [byte_nat]
    have num := congrArg UInt64.toNat same
    simpa using num.symm

theorem unique {vs bs : List UInt8} {tr : Trace}
    (run : Runs c x i d s vs bs tr) (bound : Bound x c.mask s.memory) :
    tr = trace c i vs bs := by
  induction run with
  | done _ vs => cases vs <;> rfl
  | stop => rfl
  | retry rd edge _ ih =>
    obtain ⟨ht, branch⟩ := read_effect bound rd
    have no := Option.some.inj (branch.symm.trans edge)
    rw [trace_cons, no, ih ht]; rfl
  | @emit s t u v vs b bs l tr rd edge wr _ ih =>
    obtain ⟨ht, branch⟩ := read_effect bound rd
    have yes := Option.some.inj (branch.symm.trans edge)
    have ex := ((verified (cfg := c.bank) (d := d) wr.1.initPre ht.write (by decide)).2 _ _).mp wr.2
    obtain ⟨_, _, _, _, label, rfl⟩ := ex
    rw [trace_cons, yes, ih ht, label]
    simp only [send, Instruction.event, Width.size, Instruction.port, al, dx, ite_true]
    rfl

/-- Every sample sequence has a run. All such runs produce exactly the
ready prefix, including an empty prefix when the device stays busy. -/
def Transmits (c : SerialPort.Config) (x : Sites) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : System p) (i d : Nat) (vs bs : List UInt8), Live s i →
    let u := { s with memory := m }
    (∃ tr, Runs c x i d u vs bs tr) ∧
    ∀ tr, Runs c x i d u vs bs tr →
      tr = trace c i vs bs ∧ observe c i tr = bs.take (vs.countP c.ready) ∧
      (bs.length ≤ vs.countP c.ready → observe c i tr = bs)

theorem transmit (ok : c.valid = true) {m : PhysicalMemory} (h : Bound x c.mask m) :
    Transmits c x m := by
  intro p s i d vs bs live u
  refine ⟨⟨_, execute (s := u) ok vs bs h live⟩, fun tr run => ?_⟩
  rw [unique run h]
  exact ⟨rfl, observed .., complete c i vs bs⟩

structure Gate where
  pc : Nat
  mask : UInt8

def windowAt (f : File) (r : Mapping) (pc n : Nat) : List UInt8 :=
  f.slice (r.off + (pc - r.base)) n

def checkPort (f : File) (r : Mapping) (op : Instruction) (pc : Nat) : Bool :=
  decide (r.base ≤ pc ∧ pc+1 ≤ r.base+r.len ∧ pc < 2^64) &&
    windowAt f r pc 1 == op.bytes.map (fun v => UInt8.ofNat v.toNat)

def checkGate (f : File) (r : Mapping) (g : Gate) : Bool :=
  decide (r.base ≤ g.pc ∧ g.pc+4 ≤ r.base+r.len ∧ g.pc+4 < 2^64) && g.mask != 0 &&
    (match LinkedGraph.decodeNode ((windowAt f r g.pc 2).map UInt8.toBitVec) with
    | some (.scalar (.alu .b .test .rax (.imm v))) => v == g.mask.toBitVec.signExtend 64
    | _ => false) &&
    (match LinkedGraph.decodeNode ((windowAt f r (g.pc+2) 2).map UInt8.toBitVec) with
    | some (.branch .e disp) => backEdge g.pc disp
    | _ => false)

def Receipt (f : File) (img : Image) (rx tx : Nat) (g : Gate) : Prop :=
  parse f.bytes false = some img ∧ g.mask ≠ 0 ∧
  ∀ prior, let m := load img prior
    Bound ⟨rx, g.pc, tx⟩ g.mask m ∧
    ∀ base status, base ≠ status →
      Transmits ⟨base, status, g.mask⟩ ⟨rx, g.pc, tx⟩ m

/-- Reuse the checked load map. All three fragments must be backed by the
same executable segment. No pairing is inferred from address proximity. -/
theorem batch {f : File} {img : Image} {r : Mapping}
    {inputs outputs : List Nat} {gates : List Gate}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (reads : inputs.all (checkPort f r input) = true)
    (writes : outputs.all (checkPort f r output) = true)
    (tests : gates.all (checkGate f r) = true) :
    ∀ rx ∈ inputs, ∀ tx ∈ outputs, ∀ g ∈ gates, Receipt f img rx tx g := by
  intro rx hr tx hw g hg
  have a := List.all_eq_true.mp reads rx hr
  have b := List.all_eq_true.mp writes tx hw
  have t := List.all_eq_true.mp tests g hg
  simp only [checkPort, checkGate, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, windowAt] at a b t
  obtain ⟨⟨lo, hi, rb⟩, rd⟩ := a
  obtain ⟨⟨low, high, wb⟩, wr⟩ := b
  obtain ⟨⟨⟨⟨gl, gh, _⟩, nz⟩, test⟩, jump⟩ := t
  refine ⟨parsed, nz, fun prior => ?_⟩
  have loaded := load_loaded (parse_check parsed) prior
  have bound : Bound ⟨rx, g.pc, tx⟩ g.mask (load img prior) := by
    refine ⟨rb, wb, ?_, ?_, ?_, ?_⟩
    · rw [fetch_slice valid mem loaded lo hi, rd]; rfl
    · rw [fetch_slice valid mem loaded low high, wr]; rfl
    · rw [fetch_slice valid mem loaded gl (by omega)]
      split at test
      · rename_i v eq
        rw [eq, beq_iff_eq.mp test]; rfl
      · contradiction
    · rw [fetch_slice valid mem loaded (show r.base ≤ g.pc + 2 by omega) (by omega)]
      split at jump
      · exact ⟨_, by assumption, jump⟩
      · contradiction
  exact ⟨bound, fun base status ne => transmit (by simp [SerialPort.Config.valid, ne, nz]) bound⟩

end Solver.EndToEnd.SerialTrace
