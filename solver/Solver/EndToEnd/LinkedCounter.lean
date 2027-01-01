import Solver.Certificate.CounterTransfer
import Solver.Certificate.LinkedArray
import Solver.Isa.AsmDischarge

/-! Validate a GS-relative acquire/release pair at a named ELF entry.
A nonzero incoming word rules out the out-of-line zero case. Headroom
makes the transient value a natural-number ownership increment. -/
namespace Solver.EndToEnd.LinkedCounter
open Solver.Core Solver.Binary Solver.Machine.Arch.X86 _root_.X86
open Solver.Certificate.CounterTransfer Solver.Certificate.LinkedArray
open Klean.Isa.IsaDischarge Klean.Flow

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

def fall (a : Val) (c : Cpu) := (low a c).advance 2

/-- Preserve the interior cut after INC and both SSA block boundaries. -/
theorem path (i : CpuId) (s : Arch) (slot inc dec jump : Val)
    (live : s.isa.stopped = false)
    (a1 : s.isa.rip + 4 + 8 + inc = slot)
    (a2 : s.isa.rip + 4 + 8 + 8 + dec = slot)
    (nz : word (s.isa.gsBase + slot) s.isa ≠ 0) :
    let a := s.isa.gsBase + slot
    let g := graph s.isa.rip inc dec jump
    let h := retire s (high a s.isa)
    let u := retire s (fall a s.isa)
    Path g i s [.tau, .tau] h ∧ Path g i h [.tau, .tau] u ∧
      Path g i u [.tau] (retire s (result a s.isa)) := by
  intro a g h u
  let b := retire s (landing s.isa)
  let d := retire s (low a s.isa)
  refine ⟨.next (op := .user ⟨.endbr64, 4⟩) (b := b) (.head _)
    ⟨live, by simp⟩ ?_ (.next (op := .user (update .inc inc)) (.tail _ (.head _))
      ⟨live, by simp⟩ ?_ (.done _)), ?_, ?_⟩
  · simp [effect, X86.step, live, b, landing, Cpu.advance]
    rfl
  · change (Label.tau, retire b (X86.step (update .inc inc) (landing s.isa))) = _
    rw [inc_step (landing s.isa) live, show (landing s.isa).rip + 8 + inc = slot from a1]
    rfl
  · refine .next (op := .user (update .dec dec)) (b := d) (.tail _ (.tail _ (.head _)))
      ⟨live, by simp⟩ ?_ (.next (op := .user ⟨.jcc .e jump, 2⟩)
        (.tail _ (.tail _ (.tail _ (.head _)))) ⟨live, by simp⟩ ?_ (.done _))
    · change (Label.tau, retire h (X86.step (update .dec dec) (high a s.isa))) = _
      rw [dec_step (high a s.isa) live, show (high a s.isa).rip + 8 + dec = slot from a2]
      rfl
    · have l : d.isa.stopped = false := live
      have z : d.isa.flags.zf = false := nonzero a _ nz
      simp [effect, X86.step, l, Cc.eval, z, u, fall, Cpu.advance]
      rfl
  · exact .next (op := .user ⟨.ret, 1⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ⟨live, by simp⟩ rfl (.done _)

theorem unique {g : Graph} (nd : (g.map Prod.fst).Nodup)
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

/-- A popped stack or a halted RET ends this invocation even if the
return address happens to equal an instruction address in the body. -/
def location (entry dst : Nat) (c x : Cpu) : Option Nat :=
  if x.stopped || x.regs.get .rsp != c.regs.get .rsp then none
  else if x.rip = c.rip then some entry else some dst

theorem returned (entry dst : Nat) (a : Val) (c : Cpu) (live : c.stopped = false) :
    location entry dst c (result a c) = none := by
  change location _ _ c (X86.step ⟨.ret, 1⟩ (fall a c)) = _
  have l : (fall a c).stopped = false := live
  have sp : (fall a c).regs.get .rsp = c.regs.get .rsp := rfl
  simp [X86.step, l]
  split
  · simp [location, Cpu.setReg, Value.writeView, sp]
  · simp [location, Cpu.halt, show (fall a c).ms = none by simpa [Cpu.stopped] using l,
      Cpu.stopped]

variable {p : Platform} {xs : Control.Body} {pc : Val}

theorem bound_after {s t : MachineState (platform p)} {tr : Trace}
    (bound : Bound (Binary.layout pc.toNat xs) s.memory)
    (run : Steps (machine p (fromBytes (Binary.layout pc.toNat xs))) s tr t) :
    Bound (Binary.layout pc.toNat xs) t.memory :=
  run.invariant_induction (Inv := fun x => Bound (Binary.layout pc.toNat xs) x.memory)
    (fun _ _ _ h step => by rw [text_preserved step]; exact h) bound

open Solver.Machine.Image Solver.Binary.Artifact

def Closed (img : Image) (pc slot : Val) (xs : Control.Body)
    (cfg : Cfg) (dst : Nat) (key : String) : Prop :=
  ∀ {p : Platform} (s : MachineState (platform p)) (i : CpuId) (x : Arch),
    (s.cpus i).arch = x → Solver.Machine.Image.Loaded img s.memory →
    x.isa.rip = pc → x.isa.stopped = false →
    let a := x.isa.gsBase + slot
    let v := word a x.isa
    v ≠ 0 → v.toNat + 1 < 2^64 →
    let M := machine p (fromBytes (Binary.layout pc.toNat xs))
    ∃ h u t, Steps M s [.tau, .tau] h ∧ Steps M h [.tau, .tau] u ∧ Steps M u [.tau] t ∧
      (∀ g, lift (Binary.layout pc.toNat xs) = some g → ∀ tr z, Path g i x tr z →
        (tr.length = 2 → z = (h.cpus i).arch) ∧ (tr.length = 4 → z = (u.cpus i).arch) ∧
        (tr.length = 5 → z = (t.cpus i).arch)) ∧
      Transfer cfg key i s h u t (fun y => location cfg.entry dst x.isa (y.cpus i).arch.isa)
        (fun y => (word a (y.cpus i).arch.isa).toNat)

theorem closed {img : Image} {slot : Val} {cfg : Cfg} {dst : Nat} {key : String} {inv : Inv}
    (inc dec jump : Val)
    (decoded : lift (Binary.layout pc.toNat xs) = some (graph pc inc dec jump))
    (nd : ((graph pc inc dec jump).map Prod.fst).Nodup)
    (incAddr : pc + 4 + 8 + inc = slot) (decAddr : pc + 4 + 8 + 8 + dec = slot)
    (checked : checkInvE cfg inv [] [] = true) (ok : accepts cfg dst key = true)
    (fetch : ∀ m, Solver.Machine.Image.Loaded img m → Bound (Binary.layout pc.toNat xs) m) :
    Closed img pc slot xs cfg dst key := by
  intro p s i x cpu loaded rip live a v nz room M
  have bound := fetch _ loaded
  have run := path i x slot inc dec jump live (by rw [rip]; exact incAddr)
    (by rw [rip]; exact decAddr) nz
  rw [rip] at run
  obtain ⟨first, second, last⟩ := run
  obtain ⟨h, sh, peak⟩ := first.steps decoded s bound cpu
  obtain ⟨u, hu, branch⟩ := second.steps decoded h (bound_after bound sh) peak
  obtain ⟨t, ut, after⟩ := last.steps decoded u (bound_after (bound_after bound sh) hu) branch
  refine ⟨h, u, t, sh, hu, ut, ?_, ?_⟩
  · intro g lifted tr z other
    rw [decoded] at lifted
    cases lifted
    rw [peak, branch, after]
    exact ⟨deterministic nd other first, deterministic nd other (first.append second),
      deterministic nd other ((first.append second).append last)⟩
  apply transfer checked ok
  · simp [cpu, location, live]
  · rw [branch]
    have diff : (fall a x.isa).rip ≠ x.isa.rip := by
      change x.isa.rip + 4 + 8 + 8 + 2 ≠ x.isa.rip
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      simp
    change location _ _ _ (fall a x.isa) = _
    simp [location, diff, show (fall a x.isa).stopped = false from live,
      show (fall a x.isa).regs.get .rsp = x.isa.regs.get .rsp from rfl]
  · rw [after]; exact returned _ _ _ _ live
  · rw [peak, cpu]
    change (word a (high a x.isa)).toNat = v.toNat + 1
    rw [(values a x.isa).1, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  · rw [branch, cpu]
    exact congrArg BitVec.toNat (values a x.isa).2
  · rw [after, branch]
    exact congrArg BitVec.toNat ((return_word a x.isa live).trans (values a x.isa).2.symm)

/-! ### Preemption between the instructions

The Iris bridge is instantiated with the two real counter actions. Between any
two selected instructions an outside step may change other data memory and
other CPUs. It keeps this CPU's registers and flags, the text, and the counter
word. That last clause is a rely, not a consequence of the bytes. No fairness,
and no atomicity against another writer of this word, is claimed. -/

/-- One selected instruction while RSP is still the entry value, or an outside
step that respects the rely. -/
def preempted (p : Platform) (i : CpuId) (code : List Solver.Binary.Slice) (a sp : Val) :
    MachineSemantics (platform p) where
  step s l t :=
    (((s.cpus i).arch : Arch).isa.regs.get .rsp = sp ∧
      ∃ op, fromBytes code s.memory ((s.cpus i).arch : Arch).isa.rip.toNat op ∧
        Solver.Binary.ready op (s.cpus i).arch ∧ l = (Solver.Binary.effect op i (s.cpus i).arch).1 ∧
        t = replaceCpu s i { s.cpus i with arch := (Solver.Binary.effect op i (s.cpus i).arch).2 }) ∨
    (t.memory = s.memory ∧ ∃ m : _root_.X86.Mem,
      ((t.cpus i).arch : Arch) =
        { ((s.cpus i).arch : Arch) with isa := { ((s.cpus i).arch : Arch).isa with mem := m } } ∧
      word a { ((s.cpus i).arch : Arch).isa with mem := m } =
        word a ((s.cpus i).arch : Arch).isa)

def pair : Resource.Block := ⟨[.acq 1, .rel 1], [], true, [0]⟩

def summary : Resource.Fn := ⟨⟨0, 1, [0]⟩, [pair]⟩

def invocation (held : Nat) : Solver.Resource.Shared.Thread := ⟨0, summary, pair, held⟩

/-- The abstract call stack is read from RIP, and is empty once RSP moved. -/
def stack (pc : Val) (c x : Cpu) : List Resource.Frame :=
  if x.stopped = true ∨ x.regs.get .rsp ≠ c.regs.get .rsp then []
  else if x.rip = pc + 4 + 8 then [⟨0, 0, [.rel 1]⟩]
  else if x.rip = pc + 4 + 8 + 8 ∨ x.rip = pc + 4 + 8 + 8 + 2 then [⟨0, 0, []⟩]
  else [⟨0, 0, [.acq 1, .rel 1]⟩]

def observe (i : CpuId) (pc a : Val) (c : Cpu) (s : MachineState (platform p)) : Solver.Resource.Shared.World :=
  ⟨(word a ((s.cpus i).arch : Arch).isa).toNat, false,
    [stack pc c ((s.cpus i).arch : Arch).isa]⟩

private def At (pc a : Val) (c x : Cpu) : Prop :=
  (x.stopped = false ∧ x.regs.get .rsp = c.regs.get .rsp ∧ x.gsBase = c.gsBase ∧
    ((x.rip = pc ∧ word a x = word a c) ∨
     (x.rip = pc + 4 ∧ word a x = word a c) ∨
     (x.rip = pc + 4 + 8 ∧ word a x = word a c + 1) ∨
     (x.rip = pc + 4 + 8 + 8 ∧ x.flags.zf = false ∧ word a x = word a c) ∨
     (x.rip = pc + 4 + 8 + 8 + 2 ∧ word a x = word a c))) ∨
  ((x.stopped = true ∨ x.regs.get .rsp ≠ c.regs.get .rsp) ∧ word a x = word a c)

private theorem apart (pc : Val) :
    pc ≠ pc + 4 + 8 ∧ pc + 4 ≠ pc + 4 + 8 ∧
    pc ≠ pc + 4 + 8 + 8 ∧ pc + 4 ≠ pc + 4 + 8 + 8 ∧
    pc ≠ pc + 4 + 8 + 8 + 2 ∧ pc + 4 ≠ pc + 4 + 8 + 8 + 2 ∧
    pc + 4 + 8 + 8 ≠ pc + 4 + 8 ∧ pc + 4 + 8 + 8 + 2 ≠ pc + 4 + 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

private theorem stack_before {pc : Val} {c x : Cpu} (live : x.stopped = false)
    (rsp : x.regs.get .rsp = c.regs.get .rsp) (at_ : x.rip = pc ∨ x.rip = pc + 4) :
    stack pc c x = [⟨0, 0, [.acq 1, .rel 1]⟩] := by
  have d := apart pc
  unfold stack
  rw [ite_eq_right (by simp [live, rsp])]
  rcases at_ with h | h <;> rw [h]
  · rw [ite_eq_right d.1, ite_eq_right (not_or.mpr ⟨d.2.2.1, d.2.2.2.2.1⟩)]
  · rw [ite_eq_right d.2.1, ite_eq_right (not_or.mpr ⟨d.2.2.2.1, d.2.2.2.2.2.1⟩)]

private theorem stack_held {pc : Val} {c x : Cpu} (live : x.stopped = false)
    (rsp : x.regs.get .rsp = c.regs.get .rsp) (at_ : x.rip = pc + 4 + 8) :
    stack pc c x = [⟨0, 0, [.rel 1]⟩] := by
  unfold stack
  rw [ite_eq_right (by simp [live, rsp]), ite_eq_left at_]

private theorem stack_after {pc : Val} {c x : Cpu} (live : x.stopped = false)
    (rsp : x.regs.get .rsp = c.regs.get .rsp)
    (at_ : x.rip = pc + 4 + 8 + 8 ∨ x.rip = pc + 4 + 8 + 8 + 2) :
    stack pc c x = [⟨0, 0, []⟩] := by
  have d := apart pc
  have other : x.rip ≠ pc + 4 + 8 := by
    rcases at_ with h | h <;> rw [h]
    · exact d.2.2.2.2.2.2.1
    · exact d.2.2.2.2.2.2.2
  unfold stack
  rw [ite_eq_right (by simp [live, rsp]), ite_eq_right other, ite_eq_left at_]

private theorem ret_moves (a : Val) (x : Cpu) (live : x.stopped = false) :
    let y := X86.step ⟨.ret, 1⟩ x
    (y.stopped = true ∨ y.regs.get .rsp ≠ x.regs.get .rsp) ∧ word a y = word a x := by
  have m : x.ms = none := by simpa [Cpu.stopped] using live
  simp [X86.step, live]
  split
  · simp [word, Cpu.readMem, Cpu.setReg, Value.writeView]
  · simp [word, Cpu.readMem, Cpu.halt, m, Cpu.stopped]

/-- The loaded acquire/release pair refines the two counter actions of
`summary` under preemption, for every split of the incoming word. -/
def Preempted (img : Image) (pc slot : Val) (xs : Control.Body) : Prop :=
  ∀ {p : Platform} (s : MachineState (platform p)) (i : CpuId) (x : Arch),
    (s.cpus i).arch = x → Solver.Machine.Image.Loaded img s.memory →
    x.isa.rip = pc → x.isa.stopped = false →
    let a := x.isa.gsBase + slot
    let v := word a x.isa
    v ≠ 0 → v.toNat + 1 < 2^64 → ∀ frame held, v.toNat = frame + held →
    Solver.Resource.Shared.Adequate (preempted p i (Binary.layout pc.toNat xs) a (x.isa.regs.get .rsp)) s
      (observe i pc a x.isa) frame (invocation held)

theorem preempt {img : Image} {slot : Val} (inc dec jump : Val)
    (decoded : lift (Binary.layout pc.toNat xs) = some (graph pc inc dec jump))
    (nd : ((graph pc inc dec jump).map Prod.fst).Nodup)
    (incAddr : pc + 4 + 8 + inc = slot) (decAddr : pc + 4 + 8 + 8 + dec = slot)
    (fetch : ∀ m, Solver.Machine.Image.Loaded img m → Bound (Binary.layout pc.toNat xs) m) :
    Preempted img pc slot xs := by
  intro p s i x cpu loaded rip live a v nz room frame held split
  apply Solver.Resource.Shared.adequate (t := .leaf 0 summary) (by decide) ⟨rfl, rfl, Nat.zero_le _⟩ rfl
  let c := x.isa
  let M := preempted p i (Binary.layout pc.toNat xs) a (c.regs.get .rsp)
  let Inv := fun u : MachineState (platform p) =>
    Bound (Binary.layout pc.toNat xs) u.memory ∧ At pc a c ((u.cpus i).arch : Arch).isa
  have one : ∀ u l w, Inv u → M.step u l w →
      Inv w ∧ Solver.Resource.Shared.Steps (.leaf 0 summary) (observe i pc a c u) (observe i pc a c w) := by
    rintro u l w ⟨bound, here⟩ (⟨sp, op, sel, ready, _, rfl⟩ | ⟨same, m, arch, kept⟩)
    · generalize hy : ((u.cpus i).arch : Arch).isa = y at here sp sel
      have member : (y.rip.toNat, op) ∈ graph pc inc dec jump := by
        rw [lift_exact decoded]
        obtain ⟨z, hz, at_, dec'⟩ := sel
        exact ⟨z, hz, at_, by simpa [bound z hz] using dec'⟩
      have running : y.stopped = false := by rw [← hy]; exact ready.1
      have next : ∀ q : Instr, op = .user q →
          (((replaceCpu u i { u.cpus i with
            arch := (Solver.Binary.effect op i (u.cpus i).arch).2 }).cpus i).arch : Arch).isa =
              X86.step q y := by
        rintro q rfl
        rw [← hy]
        simp [replaceCpu, Solver.Binary.effect]
        rfl
      have only : ∀ q : Instr, (y.rip.toNat, Insn.user q) ∈ graph pc inc dec jump →
          op = .user q := fun q hit => unique nd member hit
      unfold Inv observe
      rw [hy]
      rcases here with ⟨_, rsp, gs, at0 | at1 | at2 | at3 | at4⟩ | ⟨moved, _⟩
      · obtain ⟨pos, val⟩ := at0
        have eq := next _ (only ⟨.endbr64, 4⟩ (by rw [pos]; exact .head _))
        have run : X86.step ⟨.endbr64, 4⟩ y = y.advance 4 := by
          simp [X86.step, running, Cpu.advance]
          rfl
        rw [eq, run]
        have pos' : (y.advance 4).rip = pc + 4 := by change y.rip + 4 = _; rw [pos]
        refine ⟨⟨bound, .inl ⟨running, rsp, gs, .inr (.inl ⟨pos', val⟩)⟩⟩, ?_⟩
        have st : stack pc c (y.advance 4) = stack pc c y :=
          (stack_before (x := y.advance 4) running rsp (.inr pos')).trans
            (stack_before running rsp (.inl pos)).symm
        rw [st]
        exact .refl _
      · obtain ⟨pos, val⟩ := at1
        have eq := next _ (only (update .inc inc) (by rw [pos]; exact .tail _ (.head _)))
        have addr : y.gsBase + (y.rip + 8 + inc) = a := by rw [gs, pos, incAddr]
        rw [eq, inc_step y running, addr]
        have pos' : (change .inc a y).rip = pc + 4 + 8 := by change y.rip + 8 = _; rw [pos]
        have val' : word a (change .inc a y) = word a c + 1 := by rw [read_inc, val]
        refine ⟨⟨bound, .inl ⟨running, rsp, gs, .inr (.inr (.inl ⟨pos', val'⟩))⟩⟩, ?_⟩
        have st := stack_before (c := c) running rsp (.inr pos)
        have st' := stack_held (c := c) (x := change .inc a y) running rsp pos'
        have up : (word a c + 1).toNat = (word a c).toNat + 1 := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt room
        rw [st, st', val', val, up]
        exact .tail (.refl _) (.thread [] [] .acq)
      · obtain ⟨pos, val⟩ := at2
        have eq := next _ (only (update .dec dec)
          (by rw [pos]; exact .tail _ (.tail _ (.head _))))
        have addr : y.gsBase + (y.rip + 8 + dec) = a := by rw [gs, pos, decAddr]
        rw [eq, dec_step y running, addr]
        have pos' : (change .dec a y).rip = pc + 4 + 8 + 8 := by change y.rip + 8 = _; rw [pos]
        have val' : word a (change .dec a y) = word a c := by
          rw [read_dec, val, BitVec.add_sub_cancel]
        have zf : (change .dec a y).flags.zf = false := by
          change Value.isZero .q (Flags.subResult .q (word a y) 1) = false
          rw [Flags.subResult, Value.trunc_q, val, BitVec.add_sub_cancel]
          simp [Value.isZero]
          exact nz
        refine ⟨⟨bound, .inl ⟨running, rsp, gs, .inr (.inr (.inr (.inl ⟨pos', zf, val'⟩)))⟩⟩, ?_⟩
        have st := stack_held (c := c) running rsp pos
        have st' := stack_after (c := c) (x := change .dec a y) running rsp (.inl pos')
        have up : (word a c + 1).toNat = (word a c).toNat + 1 := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt room
        rw [st, st', val', val, up]
        refine .tail (.refl _) (.thread [] [] ?_)
        simpa using Resource.Step.rel (t := .leaf 0 summary) (c := (word a c).toNat + 1)
          (f := 0) (b := 0) (n := 1) (r := []) (k := []) (Nat.le_add_left _ _)
      · obtain ⟨pos, zf, val⟩ := at3
        have eq := next _ (only ⟨.jcc .e jump, 2⟩
          (by rw [pos]; exact .tail _ (.tail _ (.tail _ (.head _)))))
        have run : X86.step ⟨.jcc .e jump, 2⟩ y = y.advance 2 := by
          simp [X86.step, running, Cc.eval, zf, Cpu.advance]
          rfl
        rw [eq, run]
        have pos' : (y.advance 2).rip = pc + 4 + 8 + 8 + 2 := by change y.rip + 2 = _; rw [pos]
        refine ⟨⟨bound, .inl ⟨running, rsp, gs, .inr (.inr (.inr (.inr ⟨pos', val⟩)))⟩⟩, ?_⟩
        have st : stack pc c (y.advance 2) = stack pc c y :=
          (stack_after (x := y.advance 2) running rsp (.inr pos')).trans
            (stack_after running rsp (.inl pos)).symm
        rw [st]
        exact .refl _
      · obtain ⟨pos, val⟩ := at4
        have eq := next _ (only ⟨.ret, 1⟩
          (by rw [pos]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        obtain ⟨gone, mem⟩ := ret_moves a y running
        rw [rsp] at gone
        rw [eq]
        refine ⟨⟨bound, .inr ⟨gone, mem.trans val⟩⟩, ?_⟩
        have st := stack_after (c := c) running rsp (.inr pos)
        have st' : stack pc c (X86.step ⟨.ret, 1⟩ y) = [] := ite_eq_left gone
        rw [st, st', mem]
        exact .tail (.refl _) (.thread [] [] (.ret (F := summary) (B := pair) rfl rfl rfl))
      · rcases moved with halted | away
        · simp [running] at halted
        · exact absurd sp away
    · have isa : ((w.cpus i).arch : Arch).isa = { ((u.cpus i).arch : Arch).isa with mem := m } :=
        congrArg Solver.Machine.Arch.X86.State.isa arch
      refine ⟨⟨same ▸ bound, ?_⟩, ?_⟩
      · rw [isa]
        unfold At at here ⊢
        rw [kept]
        exact here
      · have eq : observe i pc a c w = observe i pc a c u := by
          unfold observe
          rw [isa, kept]
          rfl
        rw [eq]
        exact .refl _
  have entry : Inv s := by
    refine ⟨fetch _ loaded, ?_⟩
    rw [cpu]
    exact .inl ⟨live, rfl, rfl, .inl ⟨rip, rfl⟩⟩
  refine ⟨?_, fun u l w reach step => ?_, trivial⟩
  · change _ = Solver.Resource.Shared.start frame [invocation held]
    have st := stack_before (c := c) (x := x.isa) live rfl (.inl rip)
    have count : (word a x.isa).toNat = frame + held := split
    simp only [observe, cpu]
    change Solver.Resource.Shared.World.mk (word a x.isa).toNat false [stack pc c x.isa] = _
    rw [st, count]
    rfl
  · have inv : Inv u := Reachable.invariant_induction (M := M) (init := s) (Inv := Inv) entry
      (fun u l w h step => (one u l w h step).1) u reach
    exact (one u l w inv step).2

/-- Both named symbols, the executable mapping and the Flow certificate
belong to the same receipt. Only the entry prefix through RET is executed. The Iris bridge under
preemption is over the same image and bytes. -/
def Receipt (f : File) (fn obj : Symbol) (xs : Control.Body) (cfg : Cfg)
    (dst : Nat) (key : String) : Prop :=
  fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8 ∧
  xs.flatten.length ≤ fn.size ∧ accepts cfg dst key = true ∧
  ∃ img, parse f.bytes false = some img ∧
    Closed img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs cfg dst key ∧
    Preempted img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs

theorem replay {f : File} {img : Image} {r : Mapping} {fn obj : Symbol}
    {cfg : Cfg} {dst : Nat} {key : String}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (mem : r.segment f ∈ img.segments)
    (sym : fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8)
    (extent : r.base ≤ fn.addr ∧ fn.addr + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (fn.addr-r.base)) xs.flatten.length = xs.flatten)
    (size : xs.flatten.length ≤ fn.size ∧ fn.addr < 2^64)
    (ok : accepts cfg dst key = true)
    (proof : (∀ m, Loaded img m → Bound (Binary.layout (BitVec.ofNat 64 fn.addr).toNat xs) m) →
      Closed img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs cfg dst key)
    (shared : (∀ m, Loaded img m → Bound (Binary.layout (BitVec.ofNat 64 fn.addr).toNat xs) m) →
      Preempted img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs) :
    Receipt f fn obj xs cfg dst key := by
  have bound : ∀ m, Loaded img m →
      Bound (Binary.layout (BitVec.ofNat 64 fn.addr).toNat xs) m := by
    intro m loaded
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt size.2]
    exact Control.bound_chunks ((fetch_slice valid mem loaded extent.1 extent.2).trans raw)
  exact ⟨sym.1, sym.2.1, sym.2.2, size.1, ok, img, parsed, proof bound, shared bound⟩

end Solver.EndToEnd.LinkedCounter
