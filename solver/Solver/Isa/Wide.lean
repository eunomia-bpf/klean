import Solver.Isa.Dispatch

/-! Register forms of double-width arithmetic in long mode. A failed
division has a restart PC and no register writes. Fetch permissions,
gate selection and the physical exception stack remain platform duties. -/
namespace Solver.Isa.Wide
open X86 Solver.Core Solver.Machine.Arch.X86 EnvSpec

structure Code where
  kind : MulDivKind
  wide : Bool
  src : GPR
  deriving DecidableEq

namespace Code

def size (k : Code) : Size := if k.wide then .q else .d

def bytes (k : Code) : List (BitVec 8) :=
  let field := match k.kind with
    | .mul => 4 | .imul => 5 | .div => 6 | .idiv => 7
  let r := k.src.index.val
  let rex := 64 + (if k.wide then 8 else 0) + r / 8
  (if rex = 64 then [] else [BitVec.ofNat 8 rex]) ++
    [0xf7, BitVec.ofNat 8 (192 + field * 8 + r % 8)]

def instr (k : Code) : Instr := ⟨.muldiv k.kind k.size (.reg k.src), k.bytes.length⟩

/-- Only canonical register encodings, with no extra prefixes or trailing bytes. -/
private def parse (bs : List (BitVec 8)) : Option Code := do
  let (rex, rm) ← match bs with
    | [0xf7, m] => some (64, m.toNat)
    | [r, 0xf7, m] => some (r.toNat, m.toNat)
    | _ => none
  let kind ← [MulDivKind.mul, .imul, .div, .idiv][rm / 8 - 28]?
  let src := GPR.ofIndex ⟨rm % 8 + 8 * (rex % 2), by omega⟩
  let k : Code := ⟨kind, rex ≥ 72, src⟩
  pure k

def decode (bs : List (BitVec 8)) : Option Code :=
  (parse bs).bind fun k => if k.bytes = bs then some k else none

theorem roundtrip (k : Code) : decode k.bytes = some k := by
  obtain ⟨op, width, src⟩ := k
  cases op <;> cases width <;> cases src <;> decide +kernel

theorem decode_exact {bs : List (BitVec 8)} {k : Code} (h : decode bs = some k) :
    k.bytes = bs := by
  unfold decode at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h
    assumption
  · contradiction

def result (k : Code) (s : Cpu) : Option (Val × Val) :=
  let a := s.getReg k.size .rax
  let b := s.getReg k.size k.src
  match k.kind with
  | .mul => some (Value.mulPair k.size a b)
  | .imul => some (Value.imulPair k.size a b)
  | .div => Value.divPairU k.size (s.mdHi k.size) a b
  | .idiv => Value.divPairS k.size (s.mdHi k.size) a b

def FlagResult (k : Code) (s : Cpu) (f : Flags) : Prop :=
  let a := s.getReg k.size .rax
  let b := s.getReg k.size k.src
  f.df = s.flags.df ∧ match k.kind with
    | .mul => f.cf = Value.mulOverflow k.size a b ∧ f.of = f.cf
    | .imul => f.cf = Value.imulOverflow k.size a b ∧ f.of = f.cf
    | .div | .idiv => True

/-- The data contract leaves undefined flags unconstrained. The concrete
interpreter still threads the entire flag state and oracle through issue. -/
def Writes (k : Code) (s t : Cpu) (v : Val × Val) : Prop :=
  t.stopped = false ∧ t.rip = s.rip + BitVec.ofNat 64 k.bytes.length ∧
  t.regs = (s.setMdPair k.size v.1 v.2).regs ∧ t.mem = s.mem ∧ k.FlagResult s t.flags

def Outcome (k : Code) (s t : Cpu) : Prop :=
  match k.result s with
  | none => t.stopped = true ∧ t.rip = s.rip ∧ t.regs = s.regs ∧ t.mem = s.mem ∧
      t.flags = s.flags ∧ t.oracle = s.oracle
  | some v => k.Writes s t v

theorem checked (k : Code) (s : Cpu) (live : s.stopped = false) :
    k.Outcome s (X86.step k.instr s) := by
  have run : s.ms = none := by simpa [Cpu.stopped] using live
  have write (u : Cpu) (lo hi : Val) (ok : u.stopped = false) (regs : u.regs = s.regs)
      (mem : u.mem = s.mem) (flagsOk : k.FlagResult s u.flags) :
      k.Writes s ((u.setMdPair k.size lo hi).setRip (s.rip + BitVec.ofNat 64 k.bytes.length))
        (lo, hi) := by
    unfold Writes
    cases h : k.size <;> exact ⟨ok, rfl, by simp [Cpu.setMdPair, Cpu.setReg, regs], mem, flagsOk⟩
  have legal (m : MulDivKind) :
      (Op.muldiv m k.size (.reg k.src)).lockIllegal = false := rfl
  cases h : k.kind <;>
    simp only [Outcome, result, instr, h, X86.step, live, Bool.false_eq_true, ite_false,
      legal, Cpu.readOperand]
  all_goals
    try split <;> rename_i eq <;> rw [eq]
  all_goals
    first
    | apply write <;> simp [Cpu.stopped, Cpu.undefBit, Cpu.setFlags, run, FlagResult,
        h, Flags.mulFlags, Flags.divFlags, Flags.allSixUndef]
    | simp [Cpu.halt, run, Cpu.stopped]

theorem frame (k : Code) (s t : Cpu) (v : Val × Val) (h : k.Writes s t v) :
    t.regs.get .rax = Value.writeView k.size (s.regs.get .rax) v.1 ∧
    t.regs.get .rdx = Value.writeView k.size (s.regs.get .rdx) v.2 ∧
    ∀ r, r ≠ .rax → r ≠ .rdx → t.regs.get r = s.regs.get r := by
  rw [h.2.2.1]
  cases w : k.wide <;>
    simp [size, w, Cpu.setMdPair, Cpu.setReg, Regs.get_set_ne] <;>
    intro r a d <;> simp [Regs.get_set_ne, Ne.symm a, Ne.symm d]

/-- The guard covers both a zero divisor and an out-of-range quotient.
Signed division truncates toward zero and has an asymmetric range. -/
theorem divide_error (k : Code) (s : Cpu) :
    let width := k.size
    let hi := s.mdHi width
    let lo := s.getReg width .rax
    let b := s.getReg width k.src
    k.result s = none ↔ match k.kind with
      | .mul | .imul => False
      | .div => Value.uval width b = 0 ∨
          Value.dividendU width hi lo / Value.uval width b ≥ 2 ^ width.bits
      | .idiv =>
        let q := (Value.dividendS width hi lo).tdiv (Value.sval width b)
        let limit : Int := 2 ^ (width.bits - 1)
        Value.sval width b = 0 ∨ q < -limit ∨ q > limit - 1 := by
  cases h : k.kind <;> simp [result, h, Value.divPairU, Value.divPairS] <;>
    grind

def fetch (s : Cpu) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun j => s.mem.read (s.rip + BitVec.ofNat 64 j)

def Bound (k : Code) (s : Cpu) : Prop :=
  s.stopped = false ∧ decode (fetch s k.bytes.length) = some k

/-- The interpreter's stop is classified as a divide error only for this
decoded family on a running CPU. The handler starts from the input state. -/
def issue (k : Code) (site : Asm.Site) (g : Gate) (i : CpuId) (a : State) : Label × State :=
  let t := X86.step k.instr a.isa
  if t.stopped then (.vis (.exceptionEnter i 0 0), enter a g 0 none)
  else (marker site i, retire a t)

def Post (k : Code) (site : Asm.Site) (g : Gate) (i : CpuId) (a : State)
    (out : Label × State) : Prop :=
  match k.result a.isa with
  | none => out = (.vis (.exceptionEnter i 0 0), enter a g 0 none)
  | some v => ∃ t, k.Writes a.isa t v ∧ out = (marker site i, retire a t)

theorem sound (k : Code) (site : Asm.Site) (g : Gate) (i : CpuId) (a : State)
    (live : a.isa.stopped = false) : k.Post site g i a (k.issue site g i a) := by
  have h := k.checked a.isa live
  unfold Outcome at h
  unfold Post issue
  cases eq : k.result a.isa <;> rw [eq] at h
  · rw [ite_eq_left h.1]
  · exact ⟨_, h, by simp only [h.1, Bool.false_eq_true, ite_false]⟩

variable {p : Platform}

def entry (k : Code) (site : Asm.Site) (gate : CpuId → State → Gate) :
    Dispatch.Entry (platform p) where
  actual i c l d :=
    let a : State := c.arch
    let out := k.issue site (gate i a) i a
    k.Bound a.isa ∧ l = out.1 ∧ d = { c with arch := out.2 }
  effect i c l d :=
    let a : State := c.arch
    k.Bound a.isa ∧ k.Post site (gate i a) i a (l, d.arch) ∧
      d.control = c.control ∧ d.tlb = c.tlb ∧ d.pending = c.pending
  sound := by
    rintro i c _ _ ⟨h, rfl, rfl⟩
    exact ⟨h, k.sound site _ i _ h.1, rfl, rfl, rfl⟩

theorem precise (k : Code) (site : Asm.Site) (gate : CpuId → State → Gate)
    (i : CpuId) (c d : CpuState (platform p)) (l : Label)
    (bad : k.result (c.arch : State).isa = none)
    (step : (k.entry site gate).actual i c l d) :
    let a : State := c.arch
    let b : State := d.arch
    l = .vis (.exceptionEnter i 0 0) ∧ l ≠ marker site i ∧
    b.frames = ⟨a.mode, a.isa.rip, a.isa.regs.get .rsp, flags a, 0, none⟩ :: a.frames ∧
    b.isa.regs.get .rax = a.isa.regs.get .rax ∧ b.isa.regs.get .rdx = a.isa.regs.get .rdx ∧
    b.isa.mem = a.isa.mem ∧ b.cr = a.cr ∧ b.shadow = false ∧ d.control = c.control := by
  obtain ⟨_, post, ctrl, _⟩ := (k.entry site gate).sound i c l d step
  simp only [Post, bad] at post
  dsimp only
  have lbl : l = _ := congrArg Prod.fst post
  have arch : (d.arch : State) = enter c.arch (gate i c.arch) 0 none := congrArg Prod.snd post
  rw [lbl, arch]
  cases h : (gate i c.arch).mask <;>
    simp [enter, h, cli, ctrl, marker, Cpu.setReg, Regs.get_set_ne] <;> split <;> simp

/-- Insert checked entries into a mixed instruction table. A malformed
row cannot fall through to another decoder. Each issue rechecks fetch. -/
abbrev Table := Val → Option (List (BitVec 8) × Asm.Site)

def lookup (table : Table) (gate : CpuId → State → Gate)
    (other : Dispatch.Lookup (platform p)) : Dispatch.Lookup (platform p) :=
  fun i c => match table (c.arch : State).isa.rip with
    | none => other i c
    | some (bs, site) => (decode bs).map fun k => k.entry site gate

/-- One certificate covers both outcomes on every input state with the
specified bytes at the current PC, in any surrounding dispatch table. -/
def Effect (k : Code) (bs : List (BitVec 8)) : Prop :=
  decode bs = some k ∧ k.bytes = bs ∧
  ∀ {base : Platform} (table : Table) (gate : CpuId → State → Gate)
    (other : Dispatch.Lookup (platform base)) (site : Asm.Site) (i : CpuId)
    (s : MachineState (platform base)),
    let a : State := (s.cpus i).arch
    let out := k.issue site (gate i a) i a
    table a.isa.rip = some (bs, site) → fetch a.isa bs.length = bs → a.isa.stopped = false →
    k.Post site (gate i a) i a out ∧
    (CpuRule.machine (Dispatch.issue (lookup table gate other) Dispatch.Entry.actual)).step
      s out.1 (replaceCpu s i { s.cpus i with arch := out.2 })

theorem effect (k : Code) {bs : List (BitVec 8)} (ok : decode bs = some k) : k.Effect bs := by
  refine ⟨ok, decode_exact ok, ?_⟩
  intro base table gate other site i s a out found fetched live
  have bound : k.Bound a.isa := ⟨live, by rw [decode_exact ok, fetched, ok]⟩
  refine ⟨k.sound site _ i a live, i, _, ⟨k.entry site gate, ?_, bound, rfl, rfl⟩, rfl⟩
  change table (s.cpus i).arch.isa.rip = _ at found
  simp [lookup, found, ok]

/-- Only the selected CPU's architecture changes. The frame applies to
arbitrary projections, including non-injective register and byte maps. -/
theorem mapped {V A : Type} (regs : V → GPR) (mem : A → Val)
    (k : Code) (site : Asm.Site) (gate : CpuId → State → Gate)
    (i : CpuId) (c d : CpuState (platform p)) (l : Label) (v : Val × Val)
    (ok : k.result (c.arch : State).isa = some v)
    (step : (k.entry site gate).actual i c l d) :
    let a : State := c.arch
    let b : State := d.arch
    l = marker site i ∧ b.shadow = false ∧ irqEnabled b = irqEnabled a ∧
    d.control = c.control ∧
    (∀ x, b.isa.mem.read (mem x) = a.isa.mem.read (mem x)) ∧
    ∀ r, b.isa.regs.get (regs r) =
      if regs r = .rax then Value.writeView k.size (a.isa.regs.get .rax) v.1
      else if regs r = .rdx then Value.writeView k.size (a.isa.regs.get .rdx) v.2
      else a.isa.regs.get (regs r) := by
  obtain ⟨_, post, ctrl, _⟩ := (k.entry site gate).sound i c l d step
  simp only [Post, ok] at post
  obtain ⟨t, data, eq⟩ := post
  have arch : (d.arch : State) = retire c.arch t := congrArg Prod.snd eq
  dsimp only
  rw [arch]
  refine ⟨congrArg Prod.fst eq, rfl, rfl, ctrl, fun x => ?_, fun r => ?_⟩
  · simp only [retire, data.2.2.2.1]
  · obtain ⟨lo, hi, other⟩ := k.frame _ _ _ data
    split
    · next h => simpa only [retire, h] using lo
    next low =>
      split
      · next h => simpa only [retire, h] using hi
      next high => exact other _ low high

end Code
end Solver.Isa.Wide
