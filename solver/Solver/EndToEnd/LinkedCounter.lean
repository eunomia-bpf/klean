import Solver.Resource.Shared
import Solver.Resource.MoverBridge
import Solver.EndToEnd.LinkedInline

/-! A balanced pair of RIP-relative GS updates on the sequential byte machine.
The local counter is a full word. A nonzero original value excludes the
out-of-line zero case and headroom excludes arithmetic wraparound. -/
namespace Solver.EndToEnd.LinkedCounter
open Solver.Resource Solver.Resource.Shared MoverLogic
open Solver.EndToEnd.LinkedInline (Window)
open _root_.Iris _root_.Iris.OFE _root_.Iris.ORA

def block : Block := ⟨[.acq 1, .rel 1], [], true, [0]⟩
def thread : Thread := ⟨0, ⟨⟨0, 1, [0]⟩, [block]⟩, block, 0⟩
def tree : Tree := .leaf thread.root thread.fn

def raised (n : Nat) : World := ⟨n, false, [[⟨0, 0, [.rel 1]⟩]]⟩
def released (n : Nat) : World := ⟨n, false, [[⟨0, 0, []⟩]]⟩
def finished (n : Nat) : World := ⟨n, false, [[]]⟩

/-- The observations are readings of the same word before, between and
after the updates. The frame belongs to the rest of the system. -/
structure Balance (before peak after : Nat) : Prop where
  restored : after = before
  bounded : Shared.Safe before [thread] (raised peak)
  returned : Shared.Safe before [thread] (finished after)
  steps : Shared.Steps tree (start before [thread]) (finished after)
  acquire : ∀ R : UPred (Auth Nat), UPred.ownM (view before 0) ∗ R ⊢
    |==> (UPred.ownM (view peak 1) ∗ R)
  release : ∀ R : UPred (Auth Nat), UPred.ownM (view peak 1) ∗ R ⊢
    |==> (UPred.ownM (view after 0) ∗ R)
  owned : ∀ (cell : Tid → Var), (∀ i j, cell i = cell j → i = j) →
    Valid (counterMovers cell) ∧ ∀ (i : Tid) (σ : Store), σ (cell i) = before →
      bump cell i σ (upd σ (cell i) peak) ∧
      drop cell i (upd σ (cell i) peak) (upd σ (cell i) after)

theorem balance {n h m : Nat} (up : h = n + 1) (down : m = h - 1) :
    Balance n h m := by
  subst h
  have eq : m = n := by omega
  subst m
  have ok : check tree = true := by decide
  have valid : ∀ th ∈ [thread], th.Checked tree := by
    simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, Nat.le_refl 0⟩
  have first : Shared.Step tree (start n [thread]) (raised (n+1)) :=
    .thread [] [] (.acq (n := 1) (c := n))
  have second : Shared.Step tree (raised (n+1)) (released n) :=
    .thread [] [] (.rel (n := 1) (c := n+1) (by omega))
  have last : Shared.Step tree (released n) (finished n) :=
    .thread [] [] (.ret (F := thread.fn) (B := block) rfl rfl rfl)
  have one := Shared.Steps.tail (.refl _) first
  have all := (one.tail second).tail last
  refine ⟨rfl, sound_shared ok valid one, sound_shared ok valid all, all,
    view_update (by omega), view_update (by omega), ?_⟩
  intro cell inj
  refine ⟨counter_valid cell inj, ?_⟩
  intro i σ read
  simp [bump, drop, upd, read]
  funext v
  by_cases h : v = cell i <;> simp [upd, h]

open Solver.Core Solver.Binary Solver.Machine.Arch.X86 _root_.X86
open Klean.Isa.IsaDischarge

def operandAt (d : Val) : Operand := .mem { seg := some .gs, ripRel := true, disp := d }

def update (k : UnKind) (d : Val) : Instr := ⟨.un k .q (operandAt d), 8⟩

def ops (inc dec jump : Val) : List Insn :=
  [.user ⟨.endbr64, 4⟩, .user (update .inc inc), .user (update .dec dec),
   .user ⟨.jcc .e jump, 2⟩, .user ⟨.ret, 1⟩]

def word (addr : Val) (c : Cpu) := c.readMem .q addr

def change (k : Rmw) (addr : Val) (c : Cpu) := (k.effect .q addr c).advance 8

theorem inc_step (c : Cpu) (live : c.stopped = false) (d : Val) :
    X86.step (update .inc d) c = change .inc (c.gsBase + (c.rip + 8 + d)) c := by
  simp [update, operandAt, X86.step, live, change, Rmw.effect, Cpu.readOperand,
    Cpu.writeOperand, Ea.addr, Ea.offset]
  <;> rfl

theorem dec_step (c : Cpu) (live : c.stopped = false) (d : Val) :
    X86.step (update .dec d) c = change .dec (c.gsBase + (c.rip + 8 + d)) c := by
  simp [update, operandAt, X86.step, live, change, Rmw.effect, Cpu.readOperand,
    Cpu.writeOperand, Ea.addr, Ea.offset]
  <;> rfl

theorem read_inc (a : Val) (c : Cpu) : word a (change .inc a c) = word a c + 1 := by
  change (c.mem.writeSize .q a (Flags.addResult .q (word a c) 1)).readSize .q a = _
  rw [readBack, Flags.addResult, Value.trunc_q]

theorem read_dec (a : Val) (c : Cpu) : word a (change .dec a c) = word a c - 1 := by
  change (c.mem.writeSize .q a (Flags.subResult .q (word a c) 1)).readSize .q a = _
  rw [readBack, Flags.subResult, Value.trunc_q]

abbrev Arch := Solver.Machine.Arch.X86.State

def landing (c : Cpu) := c.advance 4
def high (a : Val) (c : Cpu) := change .inc a (landing c)
def low (a : Val) (c : Cpu) := change .dec a (high a c)
def result (a : Val) (c : Cpu) := X86.step ⟨.ret, 1⟩ ((low a c).advance 2)

theorem values (a : Val) (c : Cpu) :
    word a (high a c) = word a c + 1 ∧ word a (low a c) = word a c := by
  have h : word a (high a c) = word a c + 1 := read_inc a (landing c)
  exact ⟨h, by rw [low, read_dec, h, BitVec.add_sub_cancel]⟩

theorem nonzero (a : Val) (c : Cpu) (nz : word a c ≠ 0) :
    (low a c).flags.zf = false := by
  change Value.isZero .q (Flags.subResult .q (word a (high a c)) 1) = false
  rw [Flags.subResult, Value.trunc_q, (values a c).1, BitVec.add_sub_cancel]
  simp [Value.isZero]
  exact nz

theorem return_word (a : Val) (c : Cpu) (live : c.stopped = false) :
    word a (result a c) = word a c := by
  have keep (u : Cpu) (h : u.stopped = false) :
      (X86.step ⟨.ret, 1⟩ u).mem = u.mem := by
    simp [X86.step, h]
    split
    · rfl
    · simp [Cpu.halt, show u.ms = none by simpa [Cpu.stopped] using h]
  change (X86.step ⟨.ret, 1⟩ ((low a c).advance 2)).mem.readSize .q a = _
  rw [keep _ (show ((low a c).advance 2).stopped = false from live)]
  exact (values a c).2

def graph (pc inc dec jump : Val) := chain pc (ops inc dec jump)

/-- The actual DEC flags force fall-through. RET includes the architectural
noncanonical-target fault case, which also preserves memory. -/
theorem path (i : CpuId) (s : Arch) (slot inc dec jump : Val)
    (live : s.isa.stopped = false)
    (a1 : (landing s.isa).rip + 8 + inc = slot)
    (a2 : (landing s.isa).rip + 8 + 8 + dec = slot)
    (nz : word (s.isa.gsBase + slot) s.isa ≠ 0) :
    Path (graph s.isa.rip inc dec jump) i s [.tau, .tau, .tau, .tau, .tau]
      (retire s (result (s.isa.gsBase + slot) s.isa)) := by
  let a := s.isa.gsBase + slot
  let b := retire s (landing s.isa)
  let c := retire s (high a s.isa)
  let d := retire s (low a s.isa)
  let e := retire s (d.isa.advance 2)
  refine Path.next (op := .user ⟨.endbr64, 4⟩) (b := b) (.head _)
    ⟨live, by simp⟩ ?_ ?_
  · simp [effect, X86.step, live, b, landing, Cpu.advance]
    rfl
  refine Path.next (op := .user (update .inc inc)) (b := c) (.tail _ (.head _))
    ⟨live, by simp⟩ ?_ ?_
  · change (Label.tau, retire b (X86.step (update .inc inc) (landing s.isa))) = _
    rw [inc_step (landing s.isa) live, a1]
    rfl
  refine Path.next (op := .user (update .dec dec)) (b := d) (.tail _ (.tail _ (.head _)))
    ⟨live, by simp⟩ ?_ ?_
  · change (Label.tau, retire c (X86.step (update .dec dec) (high a s.isa))) = _
    rw [dec_step (high a s.isa) live, show (high a s.isa).rip + 8 + dec = slot from a2]
    rfl
  refine Path.next (op := .user ⟨.jcc .e jump, 2⟩) (b := e)
    (.tail _ (.tail _ (.tail _ (.head _)))) ⟨live, by simp⟩ ?_ ?_
  · have l : d.isa.stopped = false := live
    have z : d.isa.flags.zf = false := nonzero a _ nz
    simp [effect, X86.step, l, Cc.eval, z, e, Cpu.advance]
    rfl
  exact Path.next (op := .user ⟨.ret, 1⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ⟨live, by simp⟩ rfl (.done _)

private theorem unique {g : Graph} (nd : (g.map Prod.fst).Nodup)
    {pc : Nat} {x y : Insn} (a : (pc, x) ∈ g) (b : (pc, y) ∈ g) : x = y := by
  induction g with
  | nil => contradiction
  | cons h t ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl | ha <;> rcases List.mem_cons.mp b with eq | hb
    · exact (Prod.mk.inj eq).2.symm
    · exact (nd.1 (List.mem_map.mpr ⟨_, hb, rfl⟩)).elim
    · subst h
      exact (nd.1 (List.mem_map.mpr ⟨_, ha, rfl⟩)).elim
    · exact ih nd.2 ha hb

/-- Arbitrary paths of equal length on this CPU cannot choose a different
outcome. The check rejects conflicting instruction boundaries. -/
theorem deterministic {g : Graph} {i : CpuId} {s t u : Arch} {tr tr' : Trace}
    (nd : (g.map Prod.fst).Nodup) (left : Path g i s tr t)
    (right : Path g i s tr' u) (same : tr.length = tr'.length) : t = u := by
  induction left generalizing u tr' with
  | done => cases right <;> simp_all
  | next hit _ eq _ ih =>
    cases right with
    | done => simp at same
    | next hit' _ eq' tail =>
      rw [unique nd hit hit', eq'] at eq
      cases eq
      exact ih tail (Nat.succ.inj same)

def Closed (pc slot : Val) (xs : Control.Body) : Prop :=
  ∀ {p : Platform} (s : MachineState (platform p)) (i : CpuId) (u : Arch),
    (s.cpus i).arch = u → Window pc xs.flatten s.memory →
    u.isa.rip = pc → u.isa.stopped = false →
    let a := u.isa.gsBase + slot
    let v := word a u.isa
    v ≠ 0 → v.toNat + 1 < 2^64 →
    (∀ g, lift (layout pc.toNat xs) = some g → ∀ tr z,
      Path g i u tr z → tr.length = 5 → word a z.isa = v) ∧
    ∃ t, Solver.Core.Steps (machine p (fromBytes (layout pc.toNat xs))) s
        [.tau, .tau, .tau, .tau, .tau] t ∧
      (t.cpus i).arch = retire u (result a u.isa) ∧
      Balance v.toNat (word a (high a u.isa)).toNat
        (word a ((t.cpus i).arch : Arch).isa).toNat

theorem replay {pc slot : Val} {xs : Control.Body} (inc dec jump : Val)
    (decoded : lift (layout pc.toNat xs) = some (graph pc inc dec jump))
    (nd : ((graph pc inc dec jump).map Prod.fst).Nodup)
    (incAddr : pc + 4 + 8 + inc = slot) (decAddr : pc + 4 + 8 + 8 + dec = slot) :
    Closed pc slot xs := by
  intro p s i u cpu bind rip live a v nz room
  have run := path i u slot inc dec jump live
    (by rw [← rip] at incAddr; exact incAddr)
    (by rw [← rip] at decAddr; exact decAddr) nz
  rw [rip] at run
  constructor
  · intro g lifted tr z other len
    rw [decoded] at lifted
    cases lifted
    rw [deterministic nd other run len]
    exact return_word a u.isa live
  obtain ⟨t, steps, last⟩ := run.steps decoded s (Control.bound_chunks bind.fetched) cpu
  refine ⟨t, steps, last, ?_⟩
  rw [last]
  change Balance v.toNat (word a (high a u.isa)).toNat (word a (result a u.isa)).toNat
  rw [return_word a _ live, (values a u.isa).1]
  have up : (v + 1).toNat = v.toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  exact balance up (by rw [show (word a u.isa + 1).toNat = v.toNat + 1 from up]; rfl)

end Solver.EndToEnd.LinkedCounter
