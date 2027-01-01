import Solver.Certificate.LinkedStep
import Solver.Certificate.LoadMap
import Solver.Binary.MemLoop

/-! Complete straight-line ranges with data stores. The instruction port
reads immutable ELF bytes. Effective addresses and values use the current
ISA state, including the results of all preceding stores. -/
namespace Solver.EndToEnd.LinkedWrites
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedFlow X86

inductive Store where
  | mov (src : Operand)
  | binary (k : BinKind) (src : Operand)
  | unary (k : UnKind)
  | shift (k : ShiftKind) (amt : ShiftAmt)
  | set (cc : Cc)

def Store.op (z : Size) (ea : Ea) : Store → X86.Op
  | .mov x => .mov z (.mem ea) x
  | .binary k x => .bin k z (.mem ea) x
  | .unary k => .un k z (.mem ea)
  | .shift k amt => .shift k z (.mem ea) amt
  | .set cc => .setcc cc (.mem ea)

def Store.valid (z : Size) : Store → Bool
  | .mov x => !x.isMem
  | .binary k x => !x.isMem && decide (k ≠ .cmp ∧ k ≠ .test)
  | .unary _ => true
  | .shift _ _ => true
  | .set _ => decide (z = .b)

def count (z : Size) (c : Cpu) (amt : ShiftAmt) : Nat :=
  Flags.shiftCount z (match amt with
    | .imm8 v => v
    | .cl => (c.getReg .b .rcx).setWidth 8)

def Store.active (z : Size) (c : Cpu) : Store → Bool
  | .shift _ amt => count z c amt != 0
  | _ => true

/-- Read both operands and the carry bit before updating memory. CMP and
TEST discard the result and are excluded by Store.valid. -/
def Store.value (w : Store) (z : Size) (ea : Ea) (next : Val) (c : Cpu) : Val :=
  let a := c.readOperand z next (.mem ea)
  match w with
  | .mov x => c.readOperand z next x
  | .binary k x =>
    let b := c.readOperand z next x
    match k with
    | .add => Flags.addResult z a b
    | .adc => Flags.adcResult z a b c.flags.cf
    | .sub | .cmp => Flags.subResult z a b
    | .sbb => Flags.sbbResult z a b c.flags.cf
    | .and | .test => Value.trunc z (a &&& b)
    | .or => Value.trunc z (a ||| b)
    | .xor => Value.trunc z (a ^^^ b)
  | .unary .inc => Flags.addResult z a 1
  | .unary .dec => Flags.subResult z a 1
  | .unary .neg => Flags.subResult z 0 a
  | .unary .not => Value.trunc z (~~~a)
  | .shift k amt =>
    let n := count z c amt
    match k with
    | .shl => Value.trunc z (a <<< n)
    | .shr => (Value.trunc z a) >>> n
    | .sar => Value.sar z a n
  | .set cc => if cc.eval c.flags then 1 else 0

theorem Store.step (w : Store) (z : Size) (ea : Ea) (n : Nat) (c : Cpu)
    (live : c.stopped = false) (ok : w.valid z = true) (legal : (w.op z ea).lockIllegal = false) :
    let next := c.rip + BitVec.ofNat 64 n
    let b := X86.step ⟨w.op z ea, n⟩ c
    b.mem = c.mem.writeSize z (ea.addr c next) (w.value z ea next c) ∧
      b.rip = next ∧ b.stopped = false := by
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases w with
  | mov x =>
    have form : wellFormed2 (.mem ea) x = true := ok
    simp only [op, form, Bool.not_true, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, live⟩
  | binary k x =>
    have form : wellFormed2 (.mem ea) x = true :=
      (Bool.and_eq_true_iff.mp ok).1
    simp only [op, form, Bool.not_true, Bool.false_eq_true, ite_false]
    cases k <;> first | exact ⟨rfl, rfl, live⟩ | simp [valid] at ok
  | unary k => cases k <;> exact ⟨rfl, rfl, live⟩
  | shift k amt =>
    cases amt <;> cases k <;> simp only [op] <;>
      split <;> simp only [Cpu.writeOperand, Cpu.writeMem, Cpu.setRip] <;>
      refine ⟨?_, ?_, ?_⟩ <;> first | rfl | exact live | simp
  | set cc =>
    have hz : z = .b := of_decide_eq_true ok
    subst z
    exact ⟨rfl, rfl, live⟩

theorem write_same (m : Mem) (a v : Val) (n : Nat)
    (same : ∀ i, i < 8*n → v.getLsbD i = (m.readN a n).getLsbD i)
    (small : 8*n ≤ 64) (q : Val) : (m.writeN a v n).read q = m.read q := by
  induction n generalizing a v m with
  | zero => rfl
  | succ n ih =>
    have low : v.setWidth 8 = m.read a := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h := same i (by omega)
      simp [Mem.readN, hi, show i < 64 by omega] at h
      simpa [hi, show i < 64 by omega] using h
    have unchanged (x : Val) : (m.write a (v.setWidth 8)).read x = m.read x := by
      by_cases e : x = a
      · rw [e, Mem.read_write_same, low]
      · exact Mem.read_write_ne _ _ _ _ e
    rw [Mem.writeN, ih _ _ _ _ (by omega), unchanged]
    intro i hi
    rw [Mem.readN_congr _ m _ _ (fun _ _ => unchanged _)]
    have h := same (i + 8) (by omega)
    simp [Mem.readN, show i + 8 < 64 by omega, show ¬i + 8 < 8 by omega] at h
    simpa [BitVec.getLsbD_ushiftRight, Nat.add_comm 8 i, show i + 8 < 64 by omega,
      show i < 64 by omega] using h

/-- The ISA writes back even for a masked count of zero. In that case
every byte reads as before, including those in the destination. -/
theorem Store.inactive (w : Store) (z : Size) (ea : Ea) (next : Val) (c : Cpu)
    (off : w.active z c = false) (q : Val) :
    (c.mem.writeSize z (ea.addr c next) (w.value z ea next c)).read q = c.mem.read q := by
  cases w <;> simp [active] at off
  next k amt =>
    apply write_same _ _ _ _ _ (by cases z <;> decide)
    intro i hi
    have lt : i < z.bits := by rw [show z.bits = 8 * z.bytes by cases z <;> rfl]; exact hi
    cases k <;> simp only [value, off, Cpu.readOperand, Cpu.readMem, Mem.readSize]
    all_goals simp [Value.sar, Value.signExt, Value.trunc, lt]
    split <;> simp [lt]

inductive Action where
  | scalar (dst : GPR) (s : Scalar)
  | store (z : Size) (ea : Ea) (w : Store)
  | push (z : Size) (src : Operand)
  | pop (z : Size) (dst : GPR)
  | ret
  | jump (d : Val)

def Action.op : Action → X86.Op
  | .scalar d s => s.op d
  | .store z ea w => w.op z ea
  | .push z x => .push z x
  | .pop z d => .pop z (.reg d)
  | .ret => .ret
  | .jump d => .jmp (.rel d)

def Action.last : Action → Bool
  | .ret | .jump .. => true
  | _ => false

def Action.valid : Action → Bool
  | .scalar _ s => s.valid
  | .store z _ w => w.valid z
  | _ => true

def classifyOp (op : X86.Op) : Option Action :=
  match classify op with
  | some (.plain d s) => some (.scalar d s)
  | some .ret => some .ret
  | some (.jump d) => some (.jump d)
  | _ => match op with
    | .push z x => some (.push z x)
    | .pop z (.reg d false) => some (.pop z d)
    | .mov z (.mem ea) x => some (.store z ea (.mov x))
    | .bin k z (.mem ea) x => some (.store z ea (.binary k x))
    | .un k z (.mem ea) => some (.store z ea (.unary k))
    | .shift k z (.mem ea) amt => some (.store z ea (.shift k amt))
    | .setcc cc (.mem ea) => some (.store .b ea (.set cc))
    | _ => none

abbrev Plan := List (Action × Nat)

def instructions (xs : Plan) : List Insn :=
  xs.map fun (a, n) => .user ⟨a.op, n⟩

/-- Potential widths in program order. Immediate zero counts never
contribute. A CL shift can drop out at execution time. -/
def widths (xs : Plan) : List Nat :=
  xs.filterMap fun (a, _) => match a with
    | .store z _ (.shift _ (.imm8 v)) => if Flags.shiftCount z v = 0 then none else some z.bytes
    | .store z .. | .push z _ => some z.bytes
    | _ => none

def checkPlan : Plan → Bool
  | [] => true
  | (a, _) :: xs => a.valid && !a.op.lockIllegal && a.last == xs.isEmpty && checkPlan xs

def propose (pc : Nat) (body : Control.Body) : Option Plan := do
  let g ← lift (layout pc body)
  let xs ← g.mapM fun (_, op) => do
    let .user u := op | none
    return (← classifyOp u.op, u.len)
  guard (checkPlan xs && !(widths xs).isEmpty)
  return xs

/-- PUSH reads the source with the old stack pointer, then writes below it. -/
def pushAddress (c : Cpu) (z : Size) : Val :=
  c.regs.get .rsp - BitVec.ofNat 64 z.bytes

def Action.span (a : Action) (n : Nat) (c : Cpu) : List Val :=
  match a with
  | .push z _ => Mem.span z (pushAddress c z)
  | .store z ea w =>
    if w.active z c then Mem.span z (ea.addr c (c.rip + BitVec.ofNat 64 n)) else []
  | _ => []

def Action.update (a : Action) (n : Nat) (c : Cpu) : Mem :=
  let next := c.rip + BitVec.ofNat 64 n
  match a with
  | .push z x => c.mem.writeSize z (pushAddress c z) (c.readOperand z next x)
  | .store z ea w => c.mem.writeSize z (ea.addr c next) (w.value z ea next c)
  | _ => c.mem

def Action.run (a : Action) (n : Nat) (c : Cpu) : Cpu := X86.step ⟨a.op, n⟩ c

def Action.Frame (a : Action) (n : Nat) (c b : Cpu) : Prop :=
  b.mem = a.update n c ∧ ∀ q, q ∉ a.span n c → b.mem.read q = c.mem.read q

theorem write_frame (m : Mem) (z : Size) (addr v q : Val) (outside : q ∉ Mem.span z addr) :
    (m.writeSize z addr v).read q = m.read q := by
  apply Transfer.frame 1 ⟨.fill, z, false, addr, 0, v⟩ m q
  simpa only [Transfer.writes, List.append_nil] using outside

theorem Action.frame (a : Action) (n : Nat) (c : Cpu) (live : c.stopped = false)
    (valid : a.valid = true) (legal : a.op.lockIllegal = false) :
    a.Frame n c (a.run n c) ∧ (a.last = false →
      (a.run n c).rip = c.rip + BitVec.ofNat 64 n ∧ (a.run n c).stopped = false) := by
  cases a with
  | scalar d s =>
    obtain ⟨same, rip, ok, _⟩ := scalar_frame d s n c live legal valid
    exact ⟨⟨same, fun _ _ => by rw [run, op, same]⟩, fun _ => ⟨rip, ok⟩⟩
  | store z ea w =>
    obtain ⟨same, rip, ok⟩ := w.step z ea n c live valid legal
    refine ⟨⟨same, ?_⟩, fun _ => ⟨rip, ok⟩⟩
    intro q outside
    rw [run, op, same]
    simp only [span] at outside
    split at outside
    · exact write_frame _ _ _ _ q outside
    · exact w.inactive z ea _ c (by simp_all only [Bool.not_eq_true]) q
  | push z x =>
    simp only [op] at legal
    simp only [Frame, run, X86.step, live, legal, Bool.false_eq_true, ite_false, op]
    exact ⟨⟨rfl, write_frame c.mem z (pushAddress c z)
      (c.readOperand z (c.rip + BitVec.ofNat 64 n) x)⟩, fun _ => ⟨rfl, live⟩⟩
  | pop z d =>
    simp only [Frame, run, X86.step, live, Bool.false_eq_true, ite_false, op]
    exact ⟨⟨rfl, fun _ _ => rfl⟩, fun _ => ⟨rfl, live⟩⟩
  | ret =>
    have same := ((LinkedBlock.Action.exit).frame n c live legal).1
    exact ⟨⟨same, fun q _ => congrArg (fun m : Mem => m.read q) same⟩, by simp [last]⟩
  | jump d =>
    have same := ((LinkedBlock.Action.jump d).frame n c live legal).1
    exact ⟨⟨same, fun q _ => congrArg (fun m : Mem => m.read q) same⟩, by simp [last]⟩

def footprint : Plan → Cpu → List Val
  | [], _ => []
  | (a, n) :: xs, c => a.span n c ++ footprint xs (a.run n c)

def skippedBytes : Plan → Cpu → Nat
  | [], _ => 0
  | (a, n) :: xs, c =>
    let skipped := match a with
      | .store z _ (.shift _ .cl) => if count z c .cl = 0 then z.bytes else 0
      | _ => 0
    skipped + skippedBytes xs (a.run n c)

/-- Overlapping effective writes count separately, even for equal values. -/
theorem footprint_length (xs : Plan) (c : Cpu) :
    (footprint xs c).length + skippedBytes xs c = (widths xs).sum := by
  induction xs generalizing c with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨x, n⟩ := head
    specialize ih (x.run n c)
    unfold widths at *
    rw [footprint, List.length_append]
    cases x
    case' store z ea w => cases w
    case' shift k amt => cases amt
    all_goals simp [Action.span, Store.active, skippedBytes, count] at ih ⊢
    all_goals first | omega | split <;> simp_all <;> omega

def graph (pc : Val) (xs : Plan) := chain pc (instructions xs)

theorem execution {xs : Plan} {g : Graph} (ok : checkPlan xs = true)
    (i : CpuId) (a : State) (live : xs ≠ [] → a.isa.stopped = false)
    (sub : ∀ x ∈ graph a.isa.rip xs, x ∈ g) :
    ∃ b, Path g i a (List.replicate xs.length .tau) b ∧
      ∀ q, q ∉ footprint xs a.isa → b.isa.mem.read q = a.isa.mem.read q := by
  induction xs generalizing a with
  | nil => exact ⟨a, .done _, fun _ _ => rfl⟩
  | cons head xs ih =>
    obtain ⟨x, n⟩ := head
    simp only [checkPlan, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
    obtain ⟨⟨⟨valid, legal⟩, last⟩, tail⟩ := ok
    have alive := live (by simp)
    obtain ⟨frame, next⟩ := x.frame n _ alive valid legal
    have more (ne : xs ≠ []) := next (last.trans (List.isEmpty_eq_false_iff.mpr ne))
    let b := retire a (x.run n a.isa)
    simp only [graph, instructions, List.map_cons, chain] at sub
    have suffix : ∀ y ∈ graph b.isa.rip xs, y ∈ g := by
      intro y mem
      by_cases e : xs = []
      · simp [e, graph, instructions, chain] at mem
      change y ∈ graph (x.run n a.isa).rip xs at mem
      rw [(more e).1] at mem
      exact sub y (List.mem_cons_of_mem _ mem)
    obtain ⟨z, path, outside⟩ := ih tail b (fun ne => (more ne).2) suffix
    rw [List.length_cons, List.replicate_succ]
    refine ⟨z, .next (op := .user ⟨x.op, n⟩) (sub _ (List.mem_cons_self ..))
      ⟨alive, by simp⟩ rfl path, ?_⟩
    intro q miss
    rw [footprint, List.mem_append, not_or] at miss
    exact (outside q miss.2).trans (frame.2 q miss.1)

def contract (p : Platform) (g : Graph) : Contract (platform p) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := t.memory = s.memory ∧ ∃ i x n, let a : State := (s.cpus i).arch
    (∀ j, j ≠ i → t.cpus j = s.cpus j) ∧
    (a.isa.rip.toNat, Insn.user ⟨Action.op x, n⟩) ∈ g ∧ x.Frame n a.isa (t.cpus i).arch.isa
  traceSafe _ := True

theorem checked {pc : Val} {xs : Plan} (ok : checkPlan xs = true)
    {addr : Nat} {op : Insn} (mem : (addr, op) ∈ graph pc xs) :
    ∃ x n, op = .user ⟨Action.op x, n⟩ ∧ x.valid = true ∧ x.op.lockIllegal = false := by
  induction xs generalizing pc with
  | nil => simp [graph, instructions, chain] at mem
  | cons head xs ih =>
    obtain ⟨x, n⟩ := head
    simp only [checkPlan, Bool.and_eq_true, Bool.not_eq_true'] at ok
    simp only [graph, instructions, List.map_cons, chain, List.mem_cons] at mem
    rcases mem with eq | tail
    · cases eq
      exact ⟨x, n, rfl, ok.1.1⟩
    · exact ih ok.2 tail

theorem verified {pc : Val} {xs : Plan} {code : List Slice}
    (ok : checkPlan xs = true) (lifted : lift code = some (graph pc xs))
    (p : Platform) (s : MachineState (platform p)) (bound : Bound code s.memory) :
    ContractSatisfied (machine p (fromBytes code)) s (contract p (graph pc xs)) := by
  apply Solver.Binary.verified lifted bound
  refine Solver.Binary.checked_execution trivial (fun _ _ => trivial) (fun _ => trivial) ?_
  rintro u l t _ ⟨i, op, hit, live, _, rfl⟩
  obtain ⟨x, n, rfl, valid, legal⟩ := checked ok hit
  refine ⟨trivial, rfl, i, x, n, fun j ne => by simp [replaceCpu, ne], hit, ?_⟩
  simp only [replaceCpu, ↓reduceIte]
  exact (x.frame n _ live.1 valid legal).1

/-- A site may lie beyond the first branch or call. Recover the operand
from exactly the bytes fetched at that address, independently of reachability. -/
def shiftWidth (bs : List UInt8) : Option Nat :=
  match decodeAs classifyOp Action.op bs with
  | some (.store z _ (.shift ..)) => some z.bytes
  | _ => none

def ShiftReceipt (f : File) (img : Image) (pc : Nat) (bs : List UInt8) (width : Nat) : Prop :=
  parse f.bytes false = some img ∧
  ∃ z ea k amt, let a := Action.store z ea (.shift k amt)
    z.bytes = width ∧ decodeAs classifyOp Action.op bs = some a ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      let c : Cpu := (s.cpus i).arch.isa
      s.memory = load img before → c.rip.toNat = pc → c.stopped = false →
      ∃ t, (machine p (fromBytes [⟨pc, bs⟩])).step s .tau t ∧
        let b : Cpu := (t.cpus i).arch.isa
        a.Frame bs.length c b ∧ b.rip = c.rip + BitVec.ofNat 64 bs.length ∧ b.stopped = false

theorem replayShift {f : File} {img : Image} {text : Mapping} {pc width : Nat} {bs : List UInt8}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments)
    (extent : text.base ≤ pc ∧ pc + bs.length ≤ text.base + text.len)
    (raw : f.slice (text.off + (pc - text.base)) bs.length = bs)
    (ok : shiftWidth bs = some width) : ShiftReceipt f img pc bs width := by
  unfold shiftWidth at ok
  split at ok <;> try contradiction
  next z ea k amt dec =>
    let a := Action.store z ea (.shift k amt)
    obtain ⟨decoded, legal⟩ := decodeAs_exact dec
    refine ⟨parsed, z, ea, k, amt, Option.some.inj ok, dec, ?_⟩
    intro before p s i c loaded rip live
    have bytes : fetch s.memory pc bs.length = bs := by
      rw [loaded, fetch_slice valid mem (load_loaded (parse_check parsed) before)
        extent.1 extent.2, raw]
    let b := retire (s.cpus i).arch (a.run bs.length c)
    refine ⟨replaceCpu s i { s.cpus i with arch := b }, ?_, ?_⟩
    · exact ⟨i, .user ⟨a.op, bs.length⟩,
        ⟨⟨pc, bs⟩, by simp, rip.symm, by simp only [bytes]; exact decoded⟩,
        ⟨live, by simp⟩, rfl, rfl⟩
    · simp only [replaceCpu, ↓reduceIte]
      obtain ⟨frame, next⟩ := a.frame bs.length c live rfl legal
      exact ⟨frame, next rfl⟩

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  body : Control.Body
  stores : List Nat
  /-- Size of the function symbol. The checked body is a prefix of it. -/
  extent : Nat

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  decide (text.base ≤ r.pc ∧ r.pc + n ≤ text.base + text.len) && decide (n ≤ r.extent) &&
    f.function r.table r.symbol r.pc r.extent &&
    f.slice (text.off + (r.pc - text.base)) n == r.body.flatten &&
    (propose r.pc r.body).any fun xs =>
      checkPlan xs && !(widths xs).isEmpty && widths xs == r.stores &&
      decide (lift (layout r.pc r.body) = some (graph (BitVec.ofNat 64 r.pc) xs))

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  let pc := BitVec.ofNat 64 r.pc
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  r.body.flatten.length ≤ r.extent ∧
  ∃ xs, checkPlan xs = true ∧ widths xs = r.stores ∧ widths xs ≠ [] ∧ lift code = some (graph pc xs) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before →
      ContractSatisfied (machine p (fromBytes code)) s (contract p (graph pc xs)) ∧
      ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip = pc → a.isa.stopped = false →
        (footprint xs a.isa).length + skippedBytes xs a.isa = r.stores.sum ∧
        ∃ t, Steps (machine p (fromBytes code)) s (List.replicate xs.length .tau) t ∧
          ∀ q, q ∉ footprint xs a.isa → (t.cpus i).arch.isa.mem.read q = a.isa.mem.read q

theorem replay {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    Receipt f img r := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨extent, prefixed⟩, sym⟩, bytes⟩, xs, _, ⟨⟨⟨ck, writes⟩, eq⟩, lifted⟩⟩ := ok
  refine ⟨parsed, sym, prefixed, xs, ck, eq, writes, lifted, ?_⟩
  intro before p s loaded
  have bound : Bound (layout r.pc r.body) s.memory := by
    rw [loaded]
    obtain ⟨_, same, bound⟩ := installed (xs := r.body) parsed valid mem extent bytes rfl
    cases Option.some.inj (same.symm.trans parsed)
    exact bound before
  refine ⟨verified ck lifted p s bound, ?_⟩
  intro i a rip live
  obtain ⟨b, path, outside⟩ := execution (g := graph (BitVec.ofNat 64 r.pc) xs)
    ck i a (fun _ => live) (by rw [rip]; exact fun _ h => h)
  obtain ⟨t, steps, last⟩ := path.steps lifted s bound rfl
  exact ⟨by rw [footprint_length, eq], t, steps, by rw [last]; exact outside⟩

end Solver.EndToEnd.LinkedWrites
