import Solver.Certificate.Linked
import Solver.Isa.Jit.Elf
import Solver.Isa.Jit.Body
import Solver.EndToEnd.Instruction

/-! Straight-line x86-64 leaves in fixed-address executables. The symbol
table proposes only a PC and extent. Decode the entire extent, including
a final near return or direct jump, before giving it an effect. -/
namespace Solver.EndToEnd.LinkedLeaf
open Solver.Core Solver.Certificate.Linked Solver.Machine X86
def sequential : Platform :=
  ⟨.x86_64, .sequential, Unit, Bool, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

abbrev Arithmetic := Isa.Jit.X64.Arithmetic

inductive Action where
  | landing
  | move (sz : Size) (dst : GPR) (src : Operand)
  | extend (k : MovxKind) (sz fromSize : Size) (dst : GPR) (src : Operand)
  | address (sz : Size) (dst : GPR) (ea : Ea)
  | arithmetic (a : Arithmetic)

structure Node where
  action : Action
  len : Nat

def Action.dst : Action → Option GPR
  | .landing => none
  | .move _ d _ | .extend _ _ _ d _ | .address _ d _ => some d
  | .arithmetic a => some a.dst

def Action.op : Action → Op
  | .landing => .endbr64
  | .move z d src => .mov z (.reg d) src
  | .extend k z fromSz d src => .movx k z fromSz d src
  | .address z d ea => .lea z d ea
  | .arithmetic a => Isa.Jit.X64.operation a.code

private def imm (xs : List UInt8) (n : Nat) : Option Nat := do
  let bytes := xs.take n
  guard (bytes.length == n)
  return Relocation.number bytes

private def reg (field ext : Nat) : GPR :=
  GPR.ofIndex (Fin.ofNat 16 (field % 8 + 8 * (ext % 2)))

/-- ModRM without a SIB. The no-base RIP form is independent of REX.B. -/
private def source (rex m : Nat) (xs : List UInt8) : Option (Operand × Nat) := do
  let mode := m / 64
  let base := reg m rex
  if mode == 3 then return (.reg base, 0)
  guard (m % 8 != 4)
  if mode == 0 && m % 8 == 5 then
    return (.mem { ripRel := true, disp := (BitVec.ofNat 32 (← imm xs 4)).signExtend 64 }, 4)
  let n := if mode == 0 then 0 else if mode == 1 then 1 else 4
  let off := (BitVec.ofNat (8*n) (← imm xs n)).signExtend 64
  return (.mem { base := some base, disp := off }, n)

private def decode (bytes : List UInt8) : Option Node := do
  if bytes.take 4 == [0xf3, 0x0f, 0x1e, 0xfa] then return ⟨.landing, 4⟩
  let b :: tail := bytes | none
  let (rex, rest, p) := if b.toNat / 16 == 4 then (b.toNat, tail, 1) else (0, bytes, 0)
  let op :: args := rest | none
  let wide := rex.testBit 3
  let z := Isa.Jit.X64.width wide
  if op.toNat / 8 == 23 then
    let n := if wide then 8 else 4
    return ⟨.move z (reg op.toNat rex) (.imm (BitVec.ofNat 64 (← imm args n))), p+1+n⟩
  if op.toNat / 8 == 22 then
    guard (rex != 0 || op.toNat % 8 < 4)
    return ⟨.move .b (reg op.toNat rex) (.imm (BitVec.ofNat 64 (← imm args 1))), p+2⟩
  let (second, more) ← if op == 0x0f then do
      let x :: xs := args | none
      pure (x.toNat, xs)
    else pure (0, args)
  let modrm :: xs := more | none
  let m := modrm.toNat
  let r := reg (m/8) (rex/4)
  let base := reg m rex
  if op == 0x0f then
    guard (second == 0xb6 || second == 0xb7 || second == 0xbe || second == 0xbf)
    let fromSz := if second % 2 == 0 then Size.b else Size.w
    guard (fromSz != .b || rex != 0 || m / 64 != 3 || m % 8 < 4)
    let (src, n) ← source rex m xs
    return ⟨.extend (if second < 0xbe then .zero else .sign) z fromSz r src, p+3+n⟩
  if op == 0x8b || op == 0x8d || (op == 0x63 && wide) then
    let (src, n) ← source rex m xs
    if op == 0x8b then return ⟨.move z r src, p+2+n⟩
    if op == 0x63 then return ⟨.extend .sign z .d r src, p+2+n⟩
    let .mem ea := src | none
    return ⟨.address z r ea, p+2+n⟩
  guard (m / 64 == 3)
  if op == 0x89 then return ⟨.move z base (.reg r), p+2⟩
  if op == 0xc7 && m / 8 % 8 == 0 then
    let v := (BitVec.ofNat 32 (← imm xs 4)).signExtend 64
    return ⟨.move z base (.imm v), p+6⟩
  let n := p + 2 + (if op == 0x81 then 4 else if op == 0x83 then 1 else 0)
  let bs := (bytes.take n).map UInt8.toBitVec
  let .alu w k d s ← (Isa.Jit.Elf.x64 sequential).candidate bs | none
  let a : Arithmetic := ⟨w,k,d,s⟩
  guard (Isa.Jit.X64.encode a.code == bs && bs.length == n)
  return ⟨.arithmetic a, n⟩

/-- Each terminal instruction has one exact encoding. In particular a
displacement ending in a RET byte cannot shorten a decoded jump. -/
inductive Exit where
  | ret
  | short (disp : BitVec 8)
  | near (disp : BitVec 32)

def Exit.encoding : Exit → List UInt8
  | .ret => [0xc3]
  | .short d => [0xeb, UInt8.ofBitVec d]
  | .near d => (Isa.Jit.X64.encode (.jump d)).map UInt8.ofBitVec

def Exit.instr : Exit → Instr
  | .ret => Isa.Jit.X64.instr .exit
  | .short d => ⟨(Isa.Jit.Continuation.X64.Code.branch none d).op, 2⟩
  | .near d => Isa.Jit.X64.instr (.jump d)

def lift (e : Exit) : Nat → List UInt8 → Option (List Node)
  | 0, _ => none
  | fuel+1, bs => do
    if bs == e.encoding then return []
    let node ← decode bs
    guard (node.action.dst ≠ some .rsp ∧ node.action.op.lockIllegal = false ∧
      0 < node.len ∧ node.len < bs.length)
    return node :: (← lift e fuel (bs.drop node.len))

def Node.exec (node : Node) (s : Cpu) : Cpu :=
  X86.step ⟨node.action.op, node.len⟩ s

def Node.effect (node : Node) (s : Cpu) : Cpu :=
  let next := s.rip + BitVec.ofNat 64 node.len
  match node.action with
  | .landing => s.setRip next
  | .move z d src => (s.setReg z d (s.readOperand z next src)).setRip next
  | .extend k z sz d src =>
    let v := s.readOperand sz next src
    let x := match k with
      | .zero => Value.zext sz v
      | .sign => Value.sext sz v
    (s.setReg z d x).setRip next
  | .address z d ea => (s.setReg z d (ea.offset s next)).setRip next
  | .arithmetic a => (a.update s).setRip next

def Node.Safe (node : Node) : Prop := node.action.dst ≠ some .rsp ∧ node.action.op.lockIllegal = false

theorem Node.sound (node : Node) (s : Cpu) (live : s.stopped = false) (safe : node.Safe) :
    node.exec s = node.effect s ∧ (node.effect s).mem = s.mem ∧
    (node.effect s).regs.get .rsp = s.regs.get .rsp ∧ (node.effect s).stopped = false ∧
    (node.effect s).rip = s.rip + BitVec.ofNat 64 node.len := by
  obtain ⟨act, n⟩ := node
  obtain ⟨safe, unlocked⟩ := safe
  cases act with
  | arithmetic a =>
    obtain ⟨wide,k,d,src⟩ := a
    simp only [Action.dst, ne_eq, Option.some.injEq] at safe
    cases k <;> cases src <;>
      simp only [exec, Action.op, Isa.Jit.X64.Arithmetic.code, Isa.Jit.X64.operation,
        Isa.Jit.X64.Source.operand, Isa.Jit.X64.Alu.kind, X86.step, live, Bool.false_eq_true,
        ite_false, effect, Isa.Jit.X64.Arithmetic.update, Cpu.setRip, Cpu.advance, Cpu.setReg,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeOperand, Regs.get_set_ne _ _ _ _ safe] <;>
      repeat' first | constructor | exact live | rfl
  | landing => simp only [exec, Action.op, X86.step, live, Bool.false_eq_true, ite_false,
      effect]; repeat' first | constructor | exact live | rfl
  | move z d src | extend _ z _ d src | address z d _ =>
    simp only [Action.op] at unlocked
    simp only [Action.dst, ne_eq, Option.some.injEq] at safe
    simp only [exec, Action.op, X86.step, unlocked, live, Bool.false_eq_true, ite_false, effect,
      Cpu.setRip, Cpu.setReg, Cpu.writeOperand, Regs.get_set_ne _ _ _ _ safe]
    repeat' first | constructor | exact live | rfl

theorem lift_safe {e : Exit} {fuel : Nat} {bs : List UInt8} {nodes : List Node}
    (h : lift e fuel bs = some nodes) : ∀ n ∈ nodes, n.Safe := by
  induction fuel generalizing bs nodes with
  | zero => contradiction
  | succ fuel ih =>
    rw [lift] at h
    split at h
    · cases h; simp
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨node, _, _, ok, tail, rest, eq⟩ := h
    cases eq
    unfold guard at ok
    split at ok
    case isFalse => contradiction
    rename_i hs
    exact List.forall_mem_cons.mpr ⟨⟨hs.1, hs.2.1⟩, ih rest⟩

def saved (s : Cpu) := s.readMem .q (s.regs.get .rsp)

def Exit.target (e : Exit) (endPC : Val) (s : Cpu) : Val :=
  match e with
  | .ret => saved s
  | .short d => endPC + d.signExtend 64
  | .near d => endPC + d.signExtend 64

def Exit.pop : Exit → Val
  | .ret => 8
  | _ => 0

def Exit.effect (e : Exit) (s : Cpu) :=
  match e with
  | .ret => (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (saved s)
  | .short d => s.setRip (s.rip + 2 + d.signExtend 64)
  | .near d => s.setRip (s.rip + 5 + d.signExtend 64)

def execute (e : Exit) (nodes : List Node) (s : Cpu) :=
  X86.step e.instr (nodes.foldl (fun a n => n.exec a) s)

def graph (e : Exit) (nodes : List Node) (s : Cpu) :=
  e.effect (nodes.foldl (fun a n => n.effect a) s)

def Transfers (e : Exit) (endPC : Val) (s t : Cpu) : Prop :=
  t.mem = s.mem ∧ t.rip = e.target endPC s ∧
  t.regs.get .rsp = s.regs.get .rsp + e.pop ∧ t.stopped = false

def extent (e : Exit) : List Node → Nat
  | [] => e.encoding.length
  | n :: ns => n.len + extent e ns

theorem lift_extent {e : Exit} {fuel : Nat} {bs : List UInt8} {nodes : List Node}
    (h : lift e fuel bs = some nodes) : extent e nodes = bs.length := by
  induction fuel generalizing bs nodes with
  | zero => contradiction
  | succ fuel ih =>
    rw [lift] at h
    split at h
    · rename_i eq
      cases h
      rw [extent, eq_of_beq eq]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨node, _, _, ok, tail, rest, eq⟩ := h
    cases eq
    unfold guard at ok
    split at ok
    case isFalse => contradiction
    rw [extent, ih rest, List.length_drop]
    omega

theorem block_sound (e : Exit) (nodes : List Node) (safe : ∀ n ∈ nodes, n.Safe)
    (s : Cpu) (live : s.stopped = false) (endPC : Val)
    (ends : s.rip + BitVec.ofNat 64 (extent e nodes) = endPC)
    (valid : canonical (e.target endPC s)) :
    execute e nodes s = graph e nodes s ∧ Transfers e endPC s (graph e nodes s) := by
  induction nodes generalizing s with
  | nil =>
    subst endPC
    cases e with
    | ret =>
      simp [execute, graph, Exit.instr, Isa.Jit.X64.instr, Isa.Jit.X64.operation, X86.step,
        live, Exit.effect, Transfers, Exit.pop, Exit.target, saved, Cpu.setRip, Cpu.setReg,
        Value.writeView] at valid ⊢
      simp [valid, Cpu.stopped] at live ⊢
      exact live
    | short d =>
      change canonical (s.rip + 2 + d.signExtend 64) = true at valid
      change X86.step ⟨.jmp (.rel (d.signExtend 64)), 2⟩ s = _ ∧ _
      simp only [X86.step, live, Bool.false_eq_true, ite_false]
      change s.setRipChecked (s.rip + 2 + d.signExtend 64) = _ ∧ _
      rw [Cpu.setRipChecked, ite_eq_left valid]
      exact ⟨rfl, rfl, rfl, (BitVec.add_zero _).symm, live⟩
    | near d =>
      change canonical (s.rip + 5 + d.signExtend 64) = true at valid
      change X86.step ⟨.jmp (.rel (d.signExtend 64)), 5⟩ s = _ ∧ _
      simp only [X86.step, live, Bool.false_eq_true, ite_false]
      change s.setRipChecked (s.rip + 5 + d.signExtend 64) = _ ∧ _
      rw [Cpu.setRipChecked, ite_eq_left valid]
      exact ⟨rfl, rfl, rfl, (BitVec.add_zero _).symm, live⟩
  | cons node rest ih =>
    obtain ⟨first, tail⟩ := List.forall_mem_cons.mp safe
    obtain ⟨eq, mem, sp, alive, next⟩ := node.sound s live first
    have addr : e.target endPC (node.effect s) = e.target endPC s := by
      cases e <;> simp [Exit.target, saved, Cpu.readMem, sp, mem]
    have result := ih tail _ alive (by
      rw [next, BitVec.add_assoc, ← BitVec.ofNat_add]; exact ends) (addr.symm ▸ valid)
    change execute e rest (node.exec s) = graph e rest (node.effect s) ∧
      Transfers e endPC s (graph e rest (node.effect s))
    rw [eq]
    simpa only [Transfers, mem, sp, addr] using result

abbrev Segment := EDSL.ELF.Segment

def bytes (f : File) (g : Segment) : PhysicalMemory :=
  fun a => f.chunks.get (g.offset + (a.toNat - g.virtualAddress))

/-- Install the file-backed extent in the same total byte store that
serves instruction fetch, data operands and the saved return address. -/
def install (m : PhysicalMemory) (prior : Mem) (base : Nat) : Nat → Mem
  | 0 => prior
  | n+1 => (install m prior base n).write (BitVec.ofNat 64 (base+n))
      (m (UInt64.ofNat (base+n))).toBitVec

def physical (m : Mem) : PhysicalMemory := fun a => UInt8.ofBitVec (m.read a.toBitVec)

theorem install_read (m : PhysicalMemory) (prior : Mem) (base n a : Nat)
    (lo : base ≤ a) (hi : a < base+n) (bound : base+n ≤ 2^64) :
    physical (install m prior base n) (UInt64.ofNat a) = m (UInt64.ofNat a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : a = base+n
    · subst a
      unfold physical
      rw [install, show (UInt64.ofNat (base+n)).toBitVec = BitVec.ofNat 64 (base+n) from rfl,
        Mem.read_write_same]
    have ne : (UInt64.ofNat a).toBitVec ≠ BitVec.ofNat 64 (base+n) := by
      intro same
      have := congrArg BitVec.toNat same
      simp [Nat.mod_eq_of_lt (show a < 2^64 by omega),
        Nat.mod_eq_of_lt (show base+n < 2^64 by omega)] at this
      omega
    unfold physical
    rw [install, Mem.read_write_ne _ _ _ _ ne]
    exact ih (by omega) (by omega)

theorem install_fetch (m : PhysicalMemory) (prior : Mem) (base n pc len : Nat)
    (lo : base ≤ pc) (hi : pc + len ≤ base+n) (bound : base+n ≤ 2^64) :
    Image.fetch (physical (install m prior base n)) pc len = Image.fetch m pc len := by
  induction len generalizing pc with
  | zero => rfl
  | succ len ih =>
    rw [Image.fetch, Image.fetch, install_read m prior base n pc lo (by omega) bound,
      ih (pc+1) (by omega) (by omega)]

/-- Re-fetch at the architectural RIP after every instruction. The input
extent bounds decoding only. No decoded list is passed to this interpreter. -/
def run (e : Exit) : Nat → Nat → Cpu → Option Cpu
  | 0, _, _ => none
  | fuel+1, len, s => do
    let bs := Image.fetch (physical s.mem) s.rip.toNat len
    if bs == e.encoding then return X86.step e.instr s
    let node ← decode bs
    run e fuel (len - node.len) (node.exec s)

theorem fetch_length (m : PhysicalMemory) (a n : Nat) :
    (Image.fetch m a n).length = n := by
  induction n generalizing a <;> simp_all [Image.fetch]

private theorem fetch_drop (m : PhysicalMemory) (a n k : Nat) :
    (Image.fetch m a n).drop k = Image.fetch m (a+k) (n-k) := by
  induction k generalizing a n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [Image.fetch]
    | succ n => simp [Image.fetch, ih, Nat.add_assoc, Nat.add_comm 1]

theorem refetch {e : Exit} {fuel len : Nat} {nodes : List Node} (s : Cpu) (live : s.stopped = false)
    (bound : s.rip.toNat + len ≤ 2^64)
    (h : lift e fuel (Image.fetch (physical s.mem) s.rip.toNat len) = some nodes) :
    run e fuel len s = some (execute e nodes s) := by
  induction fuel generalizing len nodes s with
  | zero => contradiction
  | succ fuel ih =>
    rw [lift] at h
    rw [run]
    split at h
    · rename_i ret
      rw [ite_eq_left ret]
      cases h; rfl
    rename_i body
    rw [ite_eq_right body]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨node, decoded, _, ok, tail, rest, eq⟩ := h
    cases eq
    unfold guard at ok
    split at ok
    case isFalse => contradiction
    rename_i hs
    have size := hs.2.2.2
    rw [fetch_length] at size
    obtain ⟨same, mem, _, alive, next⟩ := node.sound s live ⟨hs.1, hs.2.1⟩
    have pc : (node.effect s).rip.toNat = s.rip.toNat + node.len := by
      rw [next, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (show node.len < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [fetch_drop] at rest
    rw [decoded]
    change run e fuel (len-node.len) (node.exec s) = some (execute e tail (node.exec s))
    rw [same]
    apply ih _ alive
    · omega
    · rwa [mem, pc]

structure Span where
  pc : Nat
  len : Nat
  exit : Exit

def Span.endPC (r : Span) : Val := BitVec.ofNat 64 (r.pc + r.len)

def Span.admissible (r : Span) : Bool :=
  match r.exit with
  | .ret => true
  | .short d => canonical (r.endPC + d.signExtend 64)
  | .near d => canonical (r.endPC + d.signExtend 64)

def check (f : File) (g : Segment) (r : Span) : Bool :=
  decide (g.virtualAddress ≤ r.pc ∧ r.pc + r.len ≤ g.virtualAddress + g.fileSize ∧
    g.virtualAddress + g.fileSize ≤ 2^64 ∧ 0 < r.len ∧ r.admissible = true) &&
  match lift r.exit r.len (Image.fetch (bytes f g) r.pc r.len) with
  | none => false
  | some nodes => nodes.any fun n => n.action.dst.isSome

abbrev Target := Instruction.Target sequential
abbrev State := MachineState Target

def cpu (i : CpuId) (s : State) : Cpu := (s.cpus i).arch.isa

def put (i : CpuId) (s : State) (c : Cpu) (done : Bool) : State :=
  let t := s.cpus i
  replaceCpu {s with memory := physical c.mem} i
    { t with arch := Arch.X86.retire t.arch c, control := done }

theorem cpu_put (i : CpuId) (s : State) (c : Cpu) (done : Bool) :
    cpu i (put i s c done) = c := by simp [cpu, put, replaceCpu, Arch.X86.retire]

def loadAt (f : File) (g : Segment) (pc : Nat) (i : CpuId) (s : State) : State :=
  put i s { cpu i s with
    rip := BitVec.ofNat 64 pc, ms := none
    mem := install (bytes f g) (cpu i s).mem g.virtualAddress g.fileSize } false

abbrev entry (f : File) (g : Segment) (r : Span) := loadAt f g r.pc

/-- One invocation, with a boundary at the final transfer. -/
def machine (i : CpuId) (eval : Cpu → Option Cpu) : MachineSemantics Target where
  step s l t := (s.cpus i).control = false ∧ l = .tau ∧
    ∃ c, eval (cpu i s) = some c ∧ t = put i s c true

def effectContract (i : CpuId) (init : State) (result : Cpu → Cpu → Prop)
    (memory : State → State → Prop) : Contract Target where
  pre s := s = init
  post t := t = init ∨ result (cpu i init) (cpu i t)
  rely _ _ := True
  guarantee s t := result (cpu i s) (cpu i t) ∧ memory s t
  traceSafe tr := tr.length ≤ 1

def contract (r : Span) (i : CpuId) (init : State) : Contract Target :=
  effectContract i init (Transfers r.exit r.endPC) (fun s t => t.memory = s.memory)

theorem control_put (i : CpuId) (s : State) (c : Cpu) (done : Bool) :
    ((put i s c done).cpus i).control = done := by simp [put, replaceCpu]; rfl

theorem single {i : CpuId} {eval : Cpu → Option Cpu} {init : State} {result : Cpu}
    (post : Cpu → Cpu → Prop) (memory : State → State → Prop)
    (start : (init.cpus i).control = false) (ok : eval (cpu i init) = some result)
    (ret : post (cpu i init) result) (mem : memory init (put i init result true)) :
    (machine i eval).step init .tau (put i init result true) ∧
    ContractSatisfied (machine i eval) init (effectContract i init post memory) := by
  have reach : ∀ t, Reachable (machine i eval) init t → t = init ∨ t = put i init result true := by
    apply Reachable.invariant_induction
    · exact Or.inl rfl
    rintro s l t (rfl | rfl) ⟨active, _, c, eq, rfl⟩
    · rw [ok] at eq; cases eq; exact Or.inr rfl
    · simp [control_put] at active
  refine ⟨⟨start, rfl, result, ok, rfl⟩, rfl, ?_, ?_, ?_⟩
  · rintro s l t hr ⟨active, _, c, eq, rfl⟩
    rcases reach s hr with rfl | rfl
    · rw [ok] at eq; cases eq
      exact ⟨by rwa [cpu_put], mem⟩
    · simp [control_put] at active
  · intro t hr
    rcases reach t hr with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rwa [cpu_put])
  · intro tr t path
    cases path with
    | refl => exact Nat.zero_le _
    | step h rest =>
      obtain ⟨_, _, c, _, rfl⟩ := h
      cases rest with
      | refl => exact Nat.le_refl _
      | step h _ =>
        have active := h.1
        simp [control_put] at active

/-- The relation includes the actual entry and the common exit. Both
machines stop at the invocation boundary even if the caller re-enters. -/
def simulation (i : CpuId) (eval : Cpu → Option Cpu) (effect : Cpu → Cpu) (init : State)
    (eq : eval (cpu i init) = some (effect (cpu i init))) :
    ForwardSim (machine i eval) (machine i (fun c => some (effect c))) some where
  rel s t := s = t ∧ (s = init ∨ (s.cpus i).control = true)
  sim := by
    rintro s l t u ⟨rfl, h⟩ ⟨active, rfl, c, ok, rfl⟩
    rcases h with rfl | done
    · rw [eq] at ok
      cases ok
      exact ⟨_, Steps.single ⟨active, rfl, _, rfl, rfl⟩, rfl, Or.inr (control_put ..)⟩
    · simp [done] at active

def Verified (f : File) (idx : Nat) (g : Segment) (r : Span) : Prop :=
  segment f idx = some g ∧
  ∃ nodes, lift r.exit r.len (Image.fetch (bytes f g) r.pc r.len) = some nodes ∧
    ∀ (i : CpuId) (s : State), let init := entry f g r i s
      (match r.exit with | .ret => canonical (saved (cpu i init)) | _ => true) = true →
      let M := machine i (run r.exit r.len r.len)
      M.step init .tau (put i init (graph r.exit nodes (cpu i init)) true) ∧
      ContractSatisfied M init (contract r i init) ∧
      ∃ sim : ForwardSim M (machine i (fun c => some (graph r.exit nodes c))) some,
        sim.rel init init

theorem verified {f : File} {idx : Nat} {g : Segment} {r : Span}
    (header : segment f idx = some g) (checked : check f g r = true) :
    Verified f idx g r := by
  obtain ⟨bounds, good⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨lo, hi, limit, pos, admissible⟩ := of_decide_eq_true bounds
  split at good
  · contradiction
  rename_i nodes lifted
  refine ⟨header, nodes, lifted, ?_⟩
  intro i s init valid
  have live : (cpu i init).stopped = false := by unfold init entry loadAt; rw [cpu_put]; rfl
  have pc : (cpu i init).rip.toNat = r.pc := by
    unfold init entry loadAt
    rw [cpu_put]
    exact Nat.mod_eq_of_lt (by omega)
  have fetch : Image.fetch (physical (cpu i init).mem) (cpu i init).rip.toNat r.len =
      Image.fetch (bytes f g) r.pc r.len := by
    rw [pc]
    unfold init entry loadAt
    rw [cpu_put]
    exact install_fetch _ _ _ _ _ _ lo hi limit
  have same := refetch (cpu i init) live (len := r.len) (by omega) (fetch.symm ▸ lifted)
  have ends : (cpu i init).rip + BitVec.ofNat 64 (extent r.exit nodes) = r.endPC := by
    rw [lift_extent lifted, fetch_length, Span.endPC, BitVec.ofNat_add, ← pc,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have dest : canonical (r.exit.target r.endPC (cpu i init)) := by
    unfold Span.admissible at admissible
    cases he : r.exit <;> rw [he] at valid admissible <;> first | exact valid | exact admissible
  obtain ⟨effects, ret⟩ := block_sound r.exit nodes (lift_safe lifted) _ live _ ends dest
  rw [effects] at same
  have coherent : init.memory = physical (cpu i init).mem := by
    unfold init entry loadAt
    rw [cpu_put]; rfl
  obtain ⟨step, sat⟩ := single (Transfers r.exit r.endPC) (fun a b => b.memory = a.memory)
    (i := i) (init := init) (eval := run r.exit r.len r.len) (control_put ..) same ret
    (congrArg physical ret.1 |>.trans coherent.symm)
  exact ⟨step, sat, simulation i _ (graph r.exit nodes) init same, rfl, Or.inl rfl⟩

theorem batch {f : File} {idx : Nat} {g : Segment} {rows : List Span}
    (header : segment f idx = some g) (checked : rows.all (check f g) = true) :
    ∀ r ∈ rows, Verified f idx g r :=
  fun _ mem => verified header (List.all_eq_true.mp checked _ mem)

end Solver.EndToEnd.LinkedLeaf
