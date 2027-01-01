import Solver.EndToEnd.LinkedBlock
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
  | set (cc : Cc)

def Store.op (z : Size) (ea : Ea) : Store → X86.Op
  | .mov x => .mov z (.mem ea) x
  | .binary k x => .bin k z (.mem ea) x
  | .unary k => .un k z (.mem ea)
  | .set cc => .setcc cc (.mem ea)

def Store.valid (z : Size) : Store → Bool
  | .mov x => !x.isMem
  | .binary k x => !x.isMem && decide (k ≠ .cmp ∧ k ≠ .test)
  | .unary _ => true
  | .set _ => decide (z = .b)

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
  | set cc =>
    have hz : z = .b := of_decide_eq_true ok
    subst z
    exact ⟨rfl, rfl, live⟩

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
    | .setcc cc (.mem ea) => some (.store .b ea (.set cc))
    | _ => none

abbrev Plan := List (Action × Nat)

def instructions (xs : Plan) : List Insn :=
  xs.map fun (a, n) => .user ⟨a.op, n⟩

def widths (xs : Plan) : List Nat :=
  xs.filterMap fun (a, _) => match a with
    | .store z .. | .push z _ => some z.bytes
    | _ => none

def checkPlan : Plan → Bool
  | [] => true
  | (a, _) :: xs => a.valid && !a.op.lockIllegal && a.last == xs.isEmpty && checkPlan xs

def plan (g : Graph) : Option Plan := do
  let xs ← g.mapM fun (_, op) => do
    let .user u := op | none
    return (← classifyOp u.op, u.len)
  guard (checkPlan xs && !(widths xs).isEmpty)
  return xs

def propose (pc : Nat) (body : Control.Body) := (lift (layout pc body)).bind plan

/-- PUSH reads the source with the old stack pointer, then writes below it. -/
def pushAddress (c : Cpu) (z : Size) : Val :=
  c.regs.get .rsp - BitVec.ofNat 64 z.bytes

def Action.span (a : Action) (n : Nat) (c : Cpu) : List Val :=
  match a with
  | .push z _ => Mem.span z (pushAddress c z)
  | .store z ea _ => Mem.span z (ea.addr c (c.rip + BitVec.ofNat 64 n))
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
    exact write_frame _ _ _ _ q outside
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

/-- Count every access, including overlapping and same-value writes. -/
theorem footprint_length (xs : Plan) (c : Cpu) :
    (footprint xs c).length = (widths xs).sum := by
  induction xs generalizing c with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨x, n⟩ := head
    rw [footprint, List.length_append, ih]
    cases x <;> simp [Action.span, widths]

def graph (pc : Val) (xs : Plan) := chain pc (instructions xs)

def after : Plan → State → State
  | [], a => a
  | (x, n) :: xs, a => after xs (retire a (x.run n a.isa))

/-- Every prefix of the decoded plan has an execution, a frame and,
unless complete, a live successor at its next recorded boundary. -/
theorem prefix_run {xs : Plan} {g : Graph} (ok : checkPlan xs = true)
    (i : CpuId) (a : State) (live : xs ≠ [] → a.isa.stopped = false)
    (sub : ∀ x ∈ graph a.isa.rip xs, x ∈ g) (k : Nat) (le : k ≤ xs.length) :
    let b := after (xs.take k) a
    Path g i a (List.replicate k .tau) b ∧
    (∀ q, q ∉ footprint (xs.take k) a.isa → b.isa.mem.read q = a.isa.mem.read q) ∧
    (k < xs.length → b.isa.stopped = false ∧
      (graph a.isa.rip xs)[k]?.map Prod.fst = some b.isa.rip.toNat) := by
  induction k generalizing xs a with
  | zero =>
    refine ⟨.done _, fun _ _ => rfl, fun short => ⟨live (List.length_pos_iff.mp short), ?_⟩⟩
    cases xs <;> simp_all [graph, instructions, chain, after]
  | succ k ih =>
    obtain _ | ⟨⟨x, n⟩, xs⟩ := xs
    · simp at le
    simp only [checkPlan, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
    obtain ⟨⟨⟨valid, legal⟩, last⟩, tail⟩ := ok
    have alive := live (by simp)
    obtain ⟨frame, next⟩ := x.frame n _ alive valid legal
    let b := retire a (x.run n a.isa)
    have more (ne : xs ≠ []) : b.isa.rip = a.isa.rip + BitVec.ofNat 64 n ∧ b.isa.stopped = false :=
      next (last.trans (List.isEmpty_eq_false_iff.mpr ne))
    simp only [graph, instructions, List.map_cons, chain, List.forall_mem_cons] at sub
    have suffix : ∀ y ∈ graph b.isa.rip xs, y ∈ g := by
      by_cases ne : xs = []
      · simp [ne, graph, instructions, chain]
      rw [(more ne).1]
      exact sub.2
    obtain ⟨path, outside, boundary⟩ :=
      ih tail b (fun ne => (more ne).2) suffix (Nat.le_of_succ_le_succ le)
    refine ⟨.next (op := .user ⟨x.op, n⟩) sub.1 ⟨alive, by simp⟩ rfl path, fun q miss => ?_, ?_⟩
    · simp only [List.take_succ_cons, footprint, List.mem_append, not_or] at miss
      exact (outside q miss.2).trans (frame.2 q miss.1)
    · intro short
      have lt := Nat.lt_of_succ_lt_succ short
      obtain ⟨running, addr⟩ := boundary lt
      rw [(more (List.length_pos_iff.mp (Nat.zero_lt_of_lt lt))).1] at addr
      exact ⟨running, addr⟩

theorem execution {xs : Plan} {g : Graph} (ok : checkPlan xs = true)
    (i : CpuId) (a : State) (live : xs ≠ [] → a.isa.stopped = false)
    (sub : ∀ x ∈ graph a.isa.rip xs, x ∈ g) :
    ∃ b, Path g i a (List.replicate xs.length .tau) b ∧
      ∀ q, q ∉ footprint xs a.isa → b.isa.mem.read q = a.isa.mem.read q := by
  obtain ⟨path, frame, _⟩ := prefix_run ok i a live sub xs.length (Nat.le_refl _)
  rw [List.take_length] at path frame
  exact ⟨_, path, frame⟩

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
  have rule : LinkedCfg.Rule (machine p (fromBytes code)) (machine p (fromGraph (graph pc xs)))
      (fun u => Bound code u.memory) (contract p (graph pc xs)).guarantee := by
    intro u l t text step
    have liftedStep := (step_iff lifted text).mp step
    refine ⟨by dsimp; rw [text_preserved step]; exact text, ?_, liftedStep⟩
    obtain ⟨i, op, hit, live, _, rfl⟩ := liftedStep
    obtain ⟨x, n, rfl, valid, legal⟩ := checked ok hit
    refine ⟨rfl, i, x, n, fun j ne => by simp [replaceCpu, ne], hit, ?_⟩
    simp only [replaceCpu, ↓reduceIte]
    exact (x.frame n _ live.1 valid legal).1
  exact rule.verified bound trivial (fun _ _ => trivial) (fun _ _ _ => trivial)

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
    (lift (layout r.pc r.body)).any fun g => (plan g).any fun xs =>
      checkPlan xs && !(widths xs).isEmpty && widths xs == r.stores &&
      decide (g = graph (BitVec.ofNat 64 r.pc) xs)

theorem inspect_sound {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    f.function r.table r.symbol r.pc r.extent = true ∧ r.body.flatten.length ≤ r.extent ∧
    ∃ xs, checkPlan xs = true ∧ widths xs = r.stores ∧ widths xs ≠ [] ∧
      lift (layout r.pc r.body) = some (graph (BitVec.ofNat 64 r.pc) xs) ∧
      ∀ prior, Bound (layout r.pc r.body) (load img prior) := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨lo, hi⟩, size⟩, sym⟩, bytes⟩, _, lifted, xs, _, ⟨⟨⟨ck, writes⟩, eq⟩, rfl⟩⟩ := ok
  exact ⟨sym, size, xs, ck, eq, writes, lifted, fun prior => Control.bound_chunks
    ((fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans bytes)⟩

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
        (footprint xs a.isa).length = r.stores.sum ∧
        ∃ t, Steps (machine p (fromBytes code)) s (List.replicate xs.length .tau) t ∧
          ∀ q, q ∉ footprint xs a.isa → (t.cpus i).arch.isa.mem.read q = a.isa.mem.read q

theorem replay {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    Receipt f img r := by
  obtain ⟨sym, size, xs, ck, eq, writes, lifted, textBound⟩ := inspect_sound parsed valid mem ok
  refine ⟨parsed, sym, size, xs, ck, eq, writes, lifted, ?_⟩
  intro before p s loaded
  have bound := loaded.symm ▸ textBound before
  refine ⟨verified ck lifted p s bound, ?_⟩
  intro i a rip live
  obtain ⟨b, path, outside⟩ := execution (g := graph (BitVec.ofNat 64 r.pc) xs)
    ck i a (fun _ => live) (by rw [rip]; exact fun _ h => h)
  obtain ⟨t, steps, last⟩ := path.steps lifted s bound rfl
  exact ⟨by rw [footprint_length, eq], t, steps, by rw [last]; exact outside⟩

end Solver.EndToEnd.LinkedWrites
