import Solver.Isa.X86
import EDSL.Concurrency.TSOWord

/-! Concurrent atomicity of LOCK-prefixed memory instructions.

The shared memory is the x86-TSO word model: every processor has a store
buffer, and a locked instruction takes the global lock, reads, writes, drains
its buffer and releases. The first part proves that between taking and
releasing the lock no peer can change shared memory, for every interleaving.
The second part shows that each supported decoded instruction is one read of
its memory operand followed by at most one write that depends on the value read.

Two facts stay assumptions: processors implement LOCK as this model does, and
the accesses to one cell all have its address and width. Overlapping accesses
of other widths are outside the model. -/

namespace Solver.Isa.LockedAtomic
open _root_.X86 EDSL.Concurrency.TSOWord

variable {Location : Type}

/-- The processor named by a label. Buffer publication names none. -/
def owner : Label Location → Option Nat
  | .read tid _ _ | .write tid _ _ | .lock tid | .unlock tid => some tid
  | .tau => none

/-- The labels of one locked read and optional write. -/
def actions (tid : Nat) (a : Location) (old : Val) (new : Option Val) :
    List (Label Location) :=
  .read tid a old :: (new.map (Label.write tid a ·)).toList

private def After [DecidableEq Location] (tid : Nat) (a : Location) (new : Option Val)
    (start : Location → Option Val) (rest : List (Label Location))
    (old : Val) (s : State Location) : Prop :=
  s.lock = some tid ∧
  ((rest = actions tid a old new ∧ s.buffers tid = [] ∧ s.memory = start) ∨
   (start a = some old ∧
     ((rest = (new.map (Label.write tid a ·)).toList ∧ s.buffers tid = [] ∧ s.memory = start) ∨
      (rest = [] ∧ ∃ v, new = some v ∧
        ((s.buffers tid = [(a, v)] ∧ s.memory = start) ∨
         (s.buffers tid = [] ∧ s.memory = setMemory start a v))) ∨
      (rest = [] ∧ new = none ∧ s.buffers tid = [] ∧ s.memory = start))))

private theorem step_after [DecidableEq Location] {tid : Nat} {a : Location} {old : Val}
    {new : Option Val} {start : Location → Option Val} {s t : State Location}
    {l : Label Location} {rest : List (Label Location)}
    (step : Step s l t)
    (inv : After tid a new start (if owner l = some tid then l :: rest else rest) old s) :
    After tid a new start rest old t := by
  obtain ⟨held, phase⟩ := inv
  have free : ∀ {u}, NotBlocked s u → u = tid := by
    intro u h
    rcases h with h | h
    · simp [held] at h
    · exact (Option.some.inj (held.symm.trans h)).symm
  cases step with
  | readMemory unblocked value pending =>
    cases free unblocked
    refine ⟨held, Or.inr ?_⟩
    simp only [owner, ite_true] at phase
    rcases phase with ⟨eq, buf, mem⟩ | ⟨known, phase⟩
    · injection eq with head tail
      injection head with _ loc val
      subst loc val
      exact ⟨mem ▸ value, Or.inl ⟨tail, buf, mem⟩⟩
    · rcases phase with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩
      · cases new <;> simp at eq
      all_goals simp at eq
  | @readBuffer u _ _ newer older unblocked value _ =>
    cases free unblocked
    exfalso
    simp only [owner, ite_true] at phase
    rcases phase with ⟨_, buf, _⟩ | ⟨_, phase⟩
    · simp [buf] at value
    · rcases phase with ⟨_, buf, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩
      · simp [buf] at value
      all_goals simp at eq
  | @writeBuffer u address v =>
    by_cases mine : u = tid
    · subst u
      simp only [owner, ite_true] at phase
      refine ⟨held, Or.inr ?_⟩
      rcases phase with ⟨eq, _⟩ | ⟨known, phase⟩
      · simp [actions] at eq
      · rcases phase with ⟨eq, buf, mem⟩ | ⟨eq, _⟩ | ⟨eq, _⟩
        · cases new with
          | none => simp at eq
          | some w =>
            simp only [Option.map_some, Option.toList_some, List.cons.injEq] at eq
            obtain ⟨head, tail⟩ := eq
            injection head with _ loc val
            subst loc val
            refine ⟨known, Or.inr (Or.inl ⟨tail, v, rfl, Or.inl ⟨?_, mem⟩⟩)⟩
            simp [writeBuffered, setBuffer, buf]
        all_goals simp at eq
    · simp only [owner, Option.some.injEq, mine, ite_false] at phase
      have same : (writeBuffered s u address v).buffers tid = s.buffers tid := by
        simp [writeBuffered, setBuffer, Ne.symm mine]
      have shared : (writeBuffered s u address v).memory = s.memory := rfl
      refine ⟨held, ?_⟩
      simpa only [same, shared] using phase
  | @publishOldest u address v remaining unblocked oldest =>
    cases free unblocked
    simp only [owner, reduceCtorEq, ite_false] at phase
    refine ⟨held, Or.inr ?_⟩
    rcases phase with ⟨_, buf, _⟩ | ⟨known, phase⟩
    · simp [buf] at oldest
    · rcases phase with ⟨_, buf, _⟩ | ⟨done, w, eq, ⟨buf, mem⟩ | ⟨buf, _⟩⟩ | ⟨_, _, buf, _⟩
      · simp [buf] at oldest
      · rw [buf] at oldest
        cases remaining with
        | cons x xs => simp at oldest
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true] at oldest
          obtain ⟨rfl, rfl⟩ := oldest
          refine ⟨known, Or.inr (Or.inl ⟨done, w, eq, Or.inr ⟨?_, ?_⟩⟩)⟩
          · simp [publish, setBuffer]
          · simp [publish, mem]
      · simp [buf] at oldest
      · simp [buf] at oldest
  | lock none _ => simp [held] at none
  | @unlock u lock _ =>
    cases free (Or.inr lock)
    simp only [owner, ite_true] at phase
    rcases phase with ⟨eq, _⟩ | ⟨_, phase⟩
    · simp [actions] at eq
    · rcases phase with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩
      · cases new <;> simp at eq
      all_goals simp at eq

private theorem path_after [DecidableEq Location] {tid : Nat} {a : Location} {old : Val}
    {new : Option Val} {start : Location → Option Val} {s t : State Location}
    {labels : List (Label Location)} (path : Path s labels t)
    (inv : After tid a new start (labels.filter (owner · = some tid)) old s) :
    After tid a new start [] old t := by
  induction path with
  | nil => exact inv
  | @cons s middle t label labels head tail ih =>
    refine ih (step_after head ?_)
    by_cases h : owner label = some tid <;> simpa [h] using inv

/-- Any interleaving of peers between LOCK and unlock: the value read is the
one present when the lock was taken, and shared memory changes only by this
processor's write. Peers may keep filling their own store buffers. -/
theorem atomic [DecidableEq Location] {tid : Nat} {a : Location} {old : Val}
    {new : Option Val} {s held before t : State Location} {middle : List (Label Location)}
    (take : Step s (.lock tid) held) (run : Path held middle before)
    (drop : Step before (.unlock tid) t)
    (own : middle.filter (owner · = some tid) = actions tid a old new) :
    s.memory a = some old ∧ t.memory = setMemory s.memory a (new.getD old) ∧
      t.lock = none := by
  cases take with
  | lock free empty =>
    have start : After tid a new s.memory (middle.filter (owner · = some tid)) old
        (acquire s tid) := ⟨rfl, Or.inl ⟨own, empty, rfl⟩⟩
    have done := path_after run start
    cases drop with
    | unlock _ empty' =>
      obtain ⟨_, phase⟩ := done
      have keep : s.memory a = some old → s.memory = setMemory s.memory a old := by
        intro h
        funext x
        by_cases e : x = a <;> simp [setMemory, e, h]
      rcases phase with ⟨eq, _⟩ | ⟨known, phase⟩
      · simp [actions] at eq
      · refine ⟨known, ?_, rfl⟩
        change before.memory = _
        rcases phase with ⟨eq, _, mem⟩ | ⟨_, v, rfl, ⟨buf, _⟩ | ⟨_, mem⟩⟩ | ⟨_, rfl, _, mem⟩
        · cases new with
          | none => exact mem.trans (keep known)
          | some v => simp at eq
        · simp [empty'] at buf
        · exact mem
        · exact mem.trans (keep known)

/-- The model admits the locked access: the hypotheses of `atomic` are
satisfiable from every quiescent state holding the value. -/
theorem realizable [DecidableEq Location] (s : State Location) (tid : Nat) (a : Location)
    (old : Val) (new : Option Val) (free : s.lock = none) (empty : s.buffers tid = [])
    (known : s.memory a = some old) :
    ∃ held middle before t, Step s (.lock tid) held ∧ Path held middle before ∧
      Step before (.unlock tid) t ∧
      middle.filter (owner · = some tid) = actions tid a old new := by
  have read : Step (acquire s tid) (.read tid a old) (acquire s tid) :=
    .readMemory (Or.inr rfl) known (by simp [acquire, empty, NoPending])
  have take : Step s (.lock tid) (acquire s tid) := .lock free empty
  cases new with
  | none =>
    exact ⟨_, [.read tid a old], _, _, take, .cons read (.nil _),
      .unlock rfl empty, by simp [actions, owner]⟩
  | some v =>
    have publishStep : Step (writeBuffered (acquire s tid) tid a v) .tau
        (publish (writeBuffered (acquire s tid) tid a v) tid [] a v) :=
      .publishOldest (Or.inr rfl) (by simp [writeBuffered, setBuffer, acquire, empty])
    exact ⟨_, [.read tid a old, .write tid a v, .tau], _, _, take,
      .cons read (.cons .writeBuffer (.cons publishStep (.nil _))),
      .unlock rfl (by simp [publish, setBuffer]), by simp [actions, owner]⟩

/-! ### Decoded instructions -/

/-- Whether the address expression reads the register. -/
def uses (e : Ea) (r : GPR) : Bool := decide (e.base = some r) || decide (e.index = some r)

/-- The locked forms with a proof. The exchange forms exclude a register that
also forms the address, which the model would observe after writing it. -/
def supported : Op → Bool
  | .un _ _ (.mem e) => e.lock
  | .bin k _ (.mem e) src =>
    e.lock && !src.isMem && (match k with | .cmp | .test => false | _ => true)
  | .bit k _ (.mem e) (.imm _) => e.lock && (match k with | .bt => false | _ => true)
  | .bit k _ (.mem e) (.reg _ _) => e.lock && (match k with | .bt => false | _ => true)
  | .cmpxchg _ (.mem e) _ => e.lock
  | .xadd _ (.mem e) src => e.lock && !uses e src
  | .xchg _ (.mem e) (.reg _ _) => e.lock
  | .xchg _ (.reg r _) (.mem e) => e.lock && !uses e r
  | _ => false

/-- The accessed cell: address and width. A register bit offset selects the
byte of the bit string. -/
def cell (i : Instr) (s : Cpu) : BitVec 64 × Size :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .un _ sz (.mem e) | .bin _ sz (.mem e) _ | .bit _ sz (.mem e) (.imm _)
  | .cmpxchg sz (.mem e) _ | .xadd sz (.mem e) _ | .xchg sz (.mem e) _
  | .xchg sz _ (.mem e) => (e.addr s nr, sz)
  | .bit _ sz (.mem e) (.reg r h8) => (bitStringByte s sz e r h8 nr, .b)
  | _ => (0, .q)

private def binValue (k : BinKind) (sz : Size) (cf : Bool) (a b : Val) : Val :=
  match k with
  | .add => Flags.addResult sz a b
  | .sub => Flags.subResult sz a b
  | .adc => Flags.adcResult sz a b cf
  | .sbb => Flags.sbbResult sz a b cf
  | .and => Value.trunc sz (a &&& b)
  | .or => Value.trunc sz (a ||| b)
  | .xor => Value.trunc sz (a ^^^ b)
  | .cmp | .test => a

private def bitValue (k : BitKind) (sz : Size) (a : Val) (n : Nat) : Val :=
  match k with
  | .bt => a
  | .bts => Value.trunc sz (a ||| (BitVec.ofNat 64 1 <<< n))
  | .btr => Value.trunc sz (a &&& ~~~(BitVec.ofNat 64 1 <<< n))
  | .btc => Value.trunc sz (a ^^^ (BitVec.ofNat 64 1 <<< n))

/-- What the instruction stores, as a function of the value read. A failed
compare stores nothing here. Hardware writes the old value back, which leaves
memory the same. -/
def stored (i : Instr) (s : Cpu) (old : Val) : Option Val :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .un k sz _ => some (match k with
    | .inc => Flags.addResult sz old 1
    | .dec => Flags.subResult sz old 1
    | .neg => Flags.subResult sz 0 old
    | .not => Value.trunc sz (~~~old))
  | .bin k sz _ src => some (binValue k sz s.flags.cf old (s.readOperand sz nr src))
  | .bit k sz _ (.imm v) => some (bitValue k sz old ((Value.trunc sz v).toNat % sz.bits))
  | .bit k sz _ (.reg r h8) => some (bitValue k .b old ((s.getReg sz r h8).toNat % 8))
  | .cmpxchg sz _ src =>
    if Value.trunc sz (s.getReg sz .rax) == Value.trunc sz old then some (s.getReg sz src)
    else none
  | .xadd sz _ src => some (Flags.addResult sz old (s.getReg sz src))
  | .xchg sz (.mem _) (.reg r h8) => some (s.getReg sz r h8)
  | .xchg sz (.reg r h8) _ => some (s.getReg sz r h8)
  | _ => none

/-- Memory after the optional store. -/
def commit (i : Instr) (s : Cpu) (old : Val) : Mem :=
  match stored i s old with
  | some v => (s.writeMem (cell i s).2 (cell i s).1 v).mem
  | none => s.mem

private theorem setReg_mem (s : Cpu) (sz : Size) (r : GPR) (v : Val) (h8 : Bool) :
    (s.setReg sz r v h8).mem = s.mem := by
  cases sz <;> cases h8 <;> rfl

private theorem addr_setReg (e : Ea) (s t : Cpu) (nr : BitVec 64) (sz : Size) (r : GPR)
    (v : Val) (h8 : Bool) (fresh : uses e r = false)
    (regs : t.regs = (s.setReg sz r v h8).regs) (fs : t.fsBase = s.fsBase)
    (gs : t.gsBase = s.gsBase) : e.addr t nr = e.addr s nr := by
  obtain ⟨base, index, scale, disp, rip, seg, lock⟩ := e
  have keep : ∀ q : GPR, q ≠ r → t.regs.get q = s.regs.get q := by
    intro q h
    rw [regs]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm h)
  simp only [uses, Bool.or_eq_false_iff] at fresh
  have same : ∀ q : Option GPR, q ≠ some r →
      q.map t.regs.get = q.map s.regs.get := by
    intro q h
    cases q with
    | none => rfl
    | some q => exact congrArg some (keep q (fun e => h (congrArg some e)))
  have hb : ∀ q, base = some q → t.regs.get q = s.regs.get q := fun q h =>
    keep q (fun e => of_decide_eq_false fresh.1 (e ▸ h))
  have hi : ∀ q, index = some q → t.regs.get q = s.regs.get q := fun q h =>
    keep q (fun e => of_decide_eq_false fresh.2 (e ▸ h))
  have segs : ∀ g, t.segBase g = s.segBase g := by
    intro g
    unfold Cpu.segBase
    rw [fs, gs]
  cases base <;> cases index <;> cases seg <;>
    simp_all [Ea.addr, Ea.offset]

private theorem addr_setFlags (e : Ea) (s : Cpu) (f : Flags) (nr : BitVec 64) :
    e.addr (s.setFlags f) nr = e.addr s nr := by
  obtain ⟨_, _, _, _, _, seg, _⟩ := e
  cases seg <;> rfl

/-- A supported instruction that completes changes memory only by one store
of `stored` applied to the value at its cell. -/
theorem step_mem (i : Instr) (s : Cpu) (ok : supported i.op = true)
    (live : s.stopped = false) (run : (step i s).stopped = false) :
    (step i s).mem = commit i s (s.readMem (cell i s).2 (cell i s).1) := by
  obtain ⟨op, len⟩ := i
  cases op with
  | un k sz dst =>
    cases dst <;> simp [supported] at ok
    cases k <;>
      simp [step, live, commit, stored, cell, Op.lockIllegal, Op.anyLocked, Op.lockable,
        Operand.locked, Operand.isMem, ok, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip,
        Cpu.writeMem, addr_setFlags] <;> rfl
  | bin k sz dst src =>
    cases dst <;> simp [supported] at ok
    obtain ⟨⟨lk, reg⟩, form⟩ := ok
    cases src <;> simp [Operand.isMem] at reg
    all_goals
      cases k <;> simp at form <;>
        simp [step, live, commit, stored, cell, binValue, wellFormed2, Op.lockIllegal,
          Op.anyLocked, Op.lockable, Operand.locked, Operand.isMem, lk, Cpu.readOperand,
          Cpu.writeOperand, Cpu.setRip, Cpu.writeMem, addr_setFlags] <;> rfl
  | bit k sz dst off =>
    cases dst with
    | reg => simp [supported] at ok
    | imm => cases off <;> simp [supported] at ok
    | mem e =>
      cases off with
      | mem => simp [supported] at ok
      | imm v =>
        simp [supported] at ok
        obtain ⟨lk, form⟩ := ok
        cases k <;> simp at form <;>
          simp [step, live, commit, stored, cell, bitValue, Op.lockIllegal, Op.anyLocked,
            Op.lockable, Operand.locked, Operand.isMem, lk, Cpu.readOperand, Cpu.writeOperand,
            Cpu.setRip, Cpu.writeMem, Cpu.setFlags, Cpu.undefBit] <;> rfl
      | reg r h8 =>
        simp [supported] at ok
        obtain ⟨lk, form⟩ := ok
        by_cases canon : canonical (bitStringByte s sz e r h8 (s.rip + BitVec.ofNat 64 len))
        · cases k <;> simp at form <;>
            simp [step, live, commit, stored, cell, bitValue, Op.lockIllegal, Op.anyLocked,
              Op.lockable, Operand.locked, Operand.isMem, lk, canon, Cpu.setRip, Cpu.writeMem,
              Cpu.setFlags, Cpu.undefBit] <;> rfl
        · have running : s.ms = none := by simpa [Cpu.stopped] using live
          cases k <;> simp at form <;>
            simp [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked, Operand.isMem,
              lk, canon, running, Cpu.halt, Cpu.stopped] at run
  | cmpxchg sz dst src =>
    cases dst <;> simp [supported] at ok
    rename_i e
    by_cases h : Value.trunc sz (s.getReg sz .rax) =
        Value.trunc sz (s.readMem sz (e.addr s (s.rip + BitVec.ofNat 64 len)))
    all_goals
      simp [step, live, commit, stored, cell, h, Op.lockIllegal, Op.anyLocked, Op.lockable,
        Operand.locked, Operand.isMem, Operand.isImm, ok, Cpu.readOperand, Cpu.writeOperand,
        Cpu.setRip, Cpu.writeMem, addr_setFlags] <;> rfl
  | xadd sz dst src =>
    cases dst <;> simp [supported] at ok
    rename_i e
    obtain ⟨lk, fresh⟩ := ok
    have moved : ∀ (f : Flags) (v : Val),
        e.addr ((s.setFlags f).setReg sz src v) (s.rip + BitVec.ofNat 64 len) =
          e.addr s (s.rip + BitVec.ofNat 64 len) := fun f v =>
      addr_setReg e s _ _ sz src v false fresh rfl (by cases sz <;> rfl) (by cases sz <;> rfl)
    simp [step, live, commit, stored, cell, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Operand.locked, Operand.isMem, Operand.isImm, lk, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.writeMem, moved]
  | xchg sz a b =>
    cases a with
    | imm => simp [supported] at ok
    | mem e =>
      cases b <;> simp [supported] at ok
      rename_i r h8
      simp [step, live, commit, stored, cell, Op.lockIllegal, Op.anyLocked, Op.lockable,
        Operand.locked, Operand.isMem, Operand.isImm, wellFormed2, ok, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setRip, Cpu.writeMem]
    | reg r h8 =>
      cases b <;> simp [supported] at ok
      rename_i e
      obtain ⟨lk, fresh⟩ := ok
      have moved : ∀ v : Val,
          e.addr (s.setReg sz r v h8) (s.rip + BitVec.ofNat 64 len) =
            e.addr s (s.rip + BitVec.ofNat 64 len) := fun v =>
        addr_setReg e s _ _ sz r v h8 fresh rfl (by cases sz <;> cases h8 <;> rfl)
          (by cases sz <;> cases h8 <;> rfl)
      simp [step, live, commit, stored, cell, Op.lockIllegal, Op.anyLocked, Op.lockable,
        Operand.locked, Operand.isMem, Operand.isImm, wellFormed2, lk, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setRip, Cpu.writeMem, moved]
  | _ => simp [supported] at ok

/-- Both halves for one decoded instruction. A thread whose view of the cell is
the shared value `c.readMem` takes the lock, reads it, stores what the
instruction computes from it and unlocks. -/
structure Receipt (i : Instr) : Prop where
  /-- Under every peer interleaving the value read is `c.readMem`, shared memory
  changes only by this store, and the store is the sequential instruction's. -/
  atomic : ∀ c : Cpu, c.stopped = false → (step i c).stopped = false →
    ∀ (s held before t : State (BitVec 64 × Size)) (tid : Nat)
      (middle : List (Label (BitVec 64 × Size))) (v : Val),
      Step s (.lock tid) held → Path held middle before → Step before (.unlock tid) t →
      middle.filter (owner · = some tid) = actions tid (cell i c) v (stored i c v) →
      s.memory (cell i c) = some (c.readMem (cell i c).2 (cell i c).1) →
      v = c.readMem (cell i c).2 (cell i c).1 ∧
        t.memory = setMemory s.memory (cell i c) ((stored i c v).getD v) ∧
        t.lock = none ∧ (step i c).mem = commit i c v
  /-- Such an execution exists from every quiescent shared state. -/
  realizable : ∀ (c : Cpu) (s : State (BitVec 64 × Size)) (tid : Nat) (v : Val),
    s.lock = none → s.buffers tid = [] → s.memory (cell i c) = some v →
    ∃ held middle before t, Step s (.lock tid) held ∧ Path held middle before ∧
      Step before (.unlock tid) t ∧
      middle.filter (owner · = some tid) = actions tid (cell i c) v (stored i c v)

theorem receipt (i : Instr) (ok : supported i.op = true) : Receipt i where
  atomic c live run s held before t tid middle v take path drop own shared := by
    obtain ⟨known, memory, free⟩ := LockedAtomic.atomic take path drop own
    have same : v = c.readMem (cell i c).2 (cell i c).1 :=
      Option.some.inj (known.symm.trans shared)
    subst same
    exact ⟨rfl, memory, free, step_mem i c ok live run⟩
  realizable c s tid v free empty known :=
    LockedAtomic.realizable s tid (cell i c) v (stored i c v) free empty known

end Solver.Isa.LockedAtomic

namespace Solver.Isa.LockedAtomic
open _root_.X86

inductive Update where
  | inc | dec
  | xchg (src : GPR)
  | arith (subtract : Bool) (src : Operand)
  | xadd (src : GPR)
  | cmpxchg (src : GPR)
  | bit (set : Bool) (index : Val)

def Update.op (sz : Size) (e : Ea) : Update → Op
  | .inc => .un .inc sz (.mem e)
  | .dec => .un .dec sz (.mem e)
  | .xchg r => .xchg sz (.mem e) (.reg r)
  | .arith sub src => .bin (if sub then .sub else .add) sz (.mem e) src
  | .xadd r => .xadd sz (.mem e) r
  | .cmpxchg r => .cmpxchg sz (.mem e) r
  | .bit set i => .bit (if set then .bts else .btr) sz (.mem e) (.imm i)

/-- Compute the address once, before writing any output register. -/
def Update.result (k : Update) (sz : Size) (e : Ea) (len : Nat) (s : Cpu) : Cpu :=
  let a := e.addr s (s.rip + BitVec.ofNat 64 len)
  let old := s.readMem sz a
  let t := match k with
    | .inc => (s.setFlags (Flags.inc sz old s.flags)).writeMem sz a (Flags.addResult sz old 1)
    | .dec => (s.setFlags (Flags.dec sz old s.flags)).writeMem sz a (Flags.subResult sz old 1)
    | .xchg r => (s.writeMem sz a (s.getReg sz r)).setReg sz r old
    | .arith sub src =>
      let v := s.readOperand sz (s.rip + BitVec.ofNat 64 len) src
      if sub then (s.setFlags (Flags.sub sz old v s.flags)).writeMem sz a (Flags.subResult sz old v)
      else (s.setFlags (Flags.add sz old v s.flags)).writeMem sz a (Flags.addResult sz old v)
    | .xadd r =>
      let v := s.getReg sz r
      let t := (s.setFlags (Flags.add sz old v s.flags)).setReg sz r old
      t.writeMem sz a (Flags.addResult sz old v)
    | .cmpxchg r =>
      let acc := s.getReg sz .rax
      let t := s.setFlags (Flags.sub sz acc old s.flags)
      if Value.trunc sz acc == Value.trunc sz old then t.writeMem sz a (s.getReg sz r)
      else t.setReg sz .rax old
    | .bit set i =>
      let n := (Value.trunc sz i).toNat % sz.bits
      let (pf, t) := s.undefBit
      let (af, t) := t.undefBit
      let (sf, t) := t.undefBit
      let (ofl, t) := t.undefBit
      let t := t.setFlags { s.flags with cf := old.getLsbD n, pf, af, sf, «of» := ofl }
      t.writeMem sz a (bitValue (if set then .bts else .btr) sz old n)
  t.advance len

theorem Update.effect (k : Update) (sz : Size) (e : Ea) (len : Nat) (s : Cpu)
    (ok : supported (k.op sz e) = true) (live : s.stopped = false) :
    step ⟨k.op sz e, len⟩ s = k.result sz e len s ∧
    (k.result sz e len s).stopped = false := by
  cases k with
  | xchg r =>
    simp [op, supported] at ok
    refine ⟨?_, live⟩
    simp [op, result, step, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Operand.locked, Operand.isMem, Operand.isImm, wellFormed2, ok, Cpu.readOperand,
      Cpu.writeOperand, Cpu.advance, Cpu.setRip]
    <;> rfl
  | arith sub src =>
    cases sub <;> cases src <;> simp [op, supported, Operand.isMem] at ok <;>
      refine ⟨?_, live⟩ <;>
      simp [op, result, step, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
        Operand.locked, Operand.isMem, wellFormed2, ok, Cpu.readOperand,
        Cpu.writeOperand, addr_setFlags, Cpu.advance, Cpu.setRip]
  | xadd r =>
    simp [op, supported] at ok
    have moved : ∀ (f : Flags) (v : Val) (nr : Val),
        e.addr ((s.setFlags f).setReg sz r v) nr = e.addr s nr := fun f v nr =>
      addr_setReg e s _ nr sz r v false ok.2 rfl (by cases sz <;> rfl) (by cases sz <;> rfl)
    refine ⟨?_, live⟩
    simp [op, result, step, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Operand.locked, Operand.isMem, Operand.isImm, ok.1, Cpu.readOperand, Cpu.writeOperand,
      moved, Cpu.advance, Cpu.setRip]
  | cmpxchg r =>
    simp [op, supported] at ok
    simp [op, result, step, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Operand.locked, Operand.isMem, Operand.isImm, ok, Cpu.readOperand, Cpu.writeOperand,
      addr_setFlags, Cpu.advance, Cpu.setRip]
    split <;> exact ⟨rfl, live⟩
  | inc | dec =>
    simp [op, supported] at ok
    refine ⟨?_, live⟩
    simp [op, result, step, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Operand.locked, Operand.isMem, ok, Cpu.readOperand, Cpu.writeOperand,
      addr_setFlags, Cpu.advance, Cpu.setRip]
  | bit set i =>
    cases set <;> simp [op, supported] at ok <;> refine ⟨?_, live⟩ <;>
      simp [op, result, step, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
        Operand.locked, Operand.isMem, ok, Cpu.readOperand, Cpu.writeOperand,
        addr_setFlags, Cpu.advance, bitValue, Cpu.undefBit] <;> rfl

end Solver.Isa.LockedAtomic

/-! Memory bit strings with signed register offsets, with or without LOCK.
The ISA checks the selected byte before changing flags or memory. -/
namespace Solver.Isa.LockedAtomic
open _root_.X86

def bitResult (set : Bool) (e : Ea) (r : GPR) (len : Nat) (s : Cpu) : Cpu :=
  let a := bitStringByte s .q e r false (s.rip + BitVec.ofNat 64 len)
  if !canonical a then
    s.halt (.unimplemented "non-canonical bit-string byte address (#GP(0) in hardware)")
  else
    let old := s.readMem .b a
    let n := (s.getReg .q r).toNat % 8
    let (pf, t) := s.undefBit
    let (af, t) := t.undefBit
    let (sf, t) := t.undefBit
    let (ofl, t) := t.undefBit
    let t := t.setFlags { s.flags with cf := old.getLsbD n, pf, af, sf, «of» := ofl }
    (t.writeMem .b a (bitValue (if set then .bts else .btr) .b old n)).advance len

theorem bit_effect (set : Bool) (e : Ea) (r : GPR) (len : Nat) (s : Cpu)
    (live : s.stopped = false) :
    step ⟨.bit (if set then .bts else .btr) .q (.mem e) (.reg r), len⟩ s =
      bitResult set e r len s := by
  cases set <;> simp [bitResult, step, live, bitValue, Op.lockIllegal, Op.anyLocked,
    Op.lockable, Operand.locked, Operand.isMem, Cpu.advance, Cpu.setRip]

theorem bit_outcome (set : Bool) (e : Ea) (r : GPR) (len : Nat) (s : Cpu)
    (live : s.stopped = false) :
    let a := bitStringByte s .q e r false (s.rip + BitVec.ofNat 64 len)
    let t := bitResult set e r len s
    let n := (s.getReg .q r).toNat % 8
    let old := s.readMem .b a
    if canonical a then
      t.stopped = false ∧ t.flags.cf = old.getLsbD n ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.mem = s.mem.writeSize .b a (Value.trunc .b
        (if set then old ||| ((1 : Val) <<< n) else old &&& ~~~((1 : Val) <<< n)))
    else t.stopped = true ∧ t.rip = s.rip ∧ t.mem = s.mem ∧ t.flags = s.flags := by
  have running : s.ms = none := by simpa [Cpu.stopped] using live
  cases set <;> by_cases h : canonical (bitStringByte s .q e r false (s.rip + BitVec.ofNat 64 len)) <;>
    simp [bitResult, h, bitValue, Cpu.advance, Cpu.writeMem, Cpu.setFlags, Cpu.undefBit,
      Cpu.stopped, Cpu.halt, running] <;> rfl

end Solver.Isa.LockedAtomic
