import Solver.CallGraph.SccSummary
import Solver.Certificate.LinkedFlow
import Solver.Certificate.LinkedPointer

/-! Call summaries on the existing byte-to-graph simulation. A cut ends at
the caller's continuation. Each nested call consumes stack space and passes
the continuation proof to its callee. Equal-rank back edges consume a step.
The sequential port separates executable text from local ISA data. -/
namespace Solver.CallGraph.Linked
open Solver.Core Solver.Binary Solver.Machine.Arch.X86 X86
open Solver.Certificate.LinkedFlow (classify Action scalar_frame saved)

abbrev Marks := List (Nat × Nat × Nat)

def mark (ms : Marks) (pc : Nat) : Nat × Nat := (ms.lookup pc).getD (0, 0)

def edge (g : Binary.Graph) (ms : Marks) (pc : Nat) (dst : Val) (push := 0) : Bool :=
  let src := mark ms pc
  let tgt := mark ms dst.toNat
  canonical dst && (g.lookup dst.toNat).isSome &&
    decide (tgt.1 ≤ src.1 ∧ tgt.2 + push ≤ src.2)

def edges (g : Binary.Graph) (ms : Marks) (pc : Nat) (nr : Val) : Action → Bool
  | .plain d op => op.valid && decide (d ≠ .rsp) && edge g ms pc nr
  | .jump k => edge g ms pc (nr + k)
  | .branch _ k => edge g ms pc (nr + k) && edge g ms pc nr
  | .countZero _ k => edge g ms pc (nr + k) && edge g ms pc nr
  | .countLoop _ _ k => edge g ms pc (nr + k) && edge g ms pc nr
  | .call k => edge g ms pc (nr + k) 8 && edge g ms pc nr
  | .ret => true
  | _ => false

def node (g : Binary.Graph) (ms : Marks) (pc : Nat) : Insn → Bool
  | .trap => false
  | .user u => (classify u.op).any fun a =>
    decide (a.op = u.op) && !a.op.lockIllegal &&
      edges g ms pc (BitVec.ofNat 64 pc + BitVec.ofNat 64 u.len) a

def body (g : Binary.Graph) (ms : Marks) (site : Nat) : Bool :=
  g.all fun (pc, op) => pc != site && g.lookup pc == some op && node g ms pc op

def sp (a : Cpu) := a.regs.get .rsp

/-- The caller's bytes, including older continuations, remain intact. -/
def Above (a b : Cpu) : Prop :=
  ∀ x : Val, (sp a).toNat ≤ x.toNat → b.mem.read x = a.mem.read x

private theorem write_below (m : Mem) (v x y : Val) (n : Nat) (lt : y.toNat+n ≤ x.toNat) :
    (m.writeN y v n).read x = m.read x := by
  induction n generalizing m v y with
  | zero => rfl
  | succ n ih =>
    rw [Mem.writeN, ih, Mem.read_write_ne]
    · intro eq; subst y; omega
    · rw [BitVec.toNat_add, show (1 : Val).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega

private theorem pushed (a : Cpu) (k dst : Val) (space : 8 ≤ (sp a).toNat) :
    let b := (a.push .q k).setRip dst
    sp b = sp a - 8 ∧ (sp b).toNat = (sp a).toNat - 8 ∧
      saved b = k ∧ Above a b := by
  have sub : (sp a - 8).toNat = (sp a).toNat - 8 := by
    rw [BitVec.toNat_sub, show (8 : Val).toNat = 8 from rfl]; omega
  have eq : sp ((a.push .q k).setRip dst) = sp a - 8 := by
    simp [sp, Cpu.push, Cpu.setRip, Cpu.setReg, Value.writeView, Size.bytes]
  refine ⟨eq, by rw [eq, sub], ?_, fun x hx => ?_⟩
  · simp [saved, Cpu.push, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.setReg,
      Value.writeView, readBack]
  · change (a.mem.writeN (sp a - 8) k 8).read x = _
    exact write_below _ _ _ _ _ (by omega)

private theorem read_above {a b : Cpu} (keep : Above a b) (x : Val) (n : Nat)
    (lo : (sp a).toNat ≤ x.toNat) (hi : x.toNat+n ≤ 2^64) :
    b.mem.readN x n = a.mem.readN x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Mem.readN, Mem.readN, keep x lo]
    cases n with
    | zero => rfl
    | succ n =>
      have eq : (x+1).toNat = x.toNat+1 := by
        rw [BitVec.toNat_add, show (1 : Val).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [ih _ (by omega) (by omega)]

def Returns (a b : Cpu) : Prop :=
  b.stopped = false ∧ b.rip = saved a ∧ sp b = sp a + 8 ∧ Above a b

/-- Weakest precondition for a finite prefix. At an interior cut the
instruction must exist, be unique and preserve the stack write frame. -/
def Safe (g : Binary.Graph) (exit : Cpu → Prop) : Nat → Cpu → Prop
  | 0, _ => True
  | n+1, a => a.stopped = false ∧
    (exit a ∨ ∃ u : Instr, (∀ op, (a.rip.toNat, op) ∈ g ↔ op = .user u) ∧
      Solver.Certificate.LinkedFlow.frame true a (X86.step u a) ∧ Safe g exit n (X86.step u a))

def Claim (full g : Binary.Graph) (ms : Marks) (pc n : Nat) : Prop :=
  ∀ a : Cpu, a.rip.toNat = pc → (g.lookup pc).isSome = true → a.stopped = false →
    canonical (saved a) = true → (mark ms pc).2 ≤ (sp a).toNat →
    (sp a).toNat + 8 ≤ 2^64 → ∀ exit,
    (∀ m ≤ n, ∀ b, Returns a b → Safe full exit m b) → Safe full exit n a

private theorem lookup_mem {g : Binary.Graph} {pc op} (h : g.lookup pc = some op) :
    (pc, op) ∈ g := by
  obtain ⟨xs, ys, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem return_same {a b c : Cpu} (hmem : b.mem = a.mem) (hsp : sp b = sp a)
    (h : Returns b c) : Returns a c := by
  unfold sp at hsp
  simpa only [Returns, Above, saved, Cpu.readMem, sp, hmem, hsp] using h

private theorem return_call {a b c : Cpu} (hs : sp b = sp a)
    (bound : (sp a).toNat + 8 ≤ 2^64) (keep : Above a b) (h : Returns b c) :
    Returns a c := by
  have eq : saved b = saved a := by
    change b.mem.readN (sp b) 8 = a.mem.readN (sp a) 8
    rw [hs, read_above keep _ _ (Nat.le_refl _) bound]
  refine ⟨h.1, h.2.1.trans eq, by rw [h.2.2.1, hs], fun x hx =>
    (h.2.2.2 x (hs.symm ▸ hx)).trans (keep x hx)⟩

set_option maxHeartbeats 2500000 in
theorem summaries {g : Binary.Graph} {ms : Marks} {site : Nat} (root : Insn)
    (ok : body g ms site = true) :
    ∀ pc n, Claim ((site, root) :: g) g ms pc n := by
  apply bottomUp (fun pc => (mark ms pc).1)
  intro pc n prior shorter a rip found live canon space bound exit resume
  cases n with
  | zero => trivial
  | succ n =>
    subst pc
    obtain ⟨op, hit⟩ := Option.isSome_iff_exists.mp found
    have row := List.all_eq_true.mp ok _ (lookup_mem hit)
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at row
    obtain ⟨⟨ne, _⟩, valid⟩ := row
    cases op with
    | trap => contradiction
    | user u =>
      refine ⟨live, .inr ⟨u, ?_, ?_⟩⟩
      · intro op
        simp only [List.mem_cons, Prod.mk.injEq, ne, false_and, false_or]
        constructor
        · intro h
          have same := List.all_eq_true.mp ok _ h
          simp only [hit, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at same
          exact same.1.2.symm
        · rintro rfl; exact lookup_mem hit
      have use {dst : Val} {k m : Nat} (e : edge g ms a.rip.toNat dst k = true)
          (le : m ≤ n) (b : Cpu) (atPC : b.rip = dst) (alive : b.stopped = false)
          (valid : canonical (saved b) = true)
          (room : (mark ms dst.toNat).2 ≤ (sp b).toNat)
          (top : (sp b).toNat + 8 ≤ 2^64) :=
        (show Claim ((site, root) :: g) g ms dst.toNat m from by
          have lt := (of_decide_eq_true (Bool.and_eq_true_iff.mp e).2).1
          rcases Nat.lt_or_eq_of_le lt with lt | eq
          · exact prior _ lt m
          exact shorter _ eq m (by omega)) b (congrArg BitVec.toNat atPC)
            (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).2 alive valid room top exit
      have next {dst : Val} (e : edge g ms a.rip.toNat dst = true)
          (b : Cpu) (mem : b.mem = a.mem) (atPC : b.rip = dst)
          (alive : b.stopped = false) (hs : sp b = sp a) :
          Solver.Certificate.LinkedFlow.frame true a b ∧ Safe ((site, root) :: g) exit n b := by
        refine ⟨.inl mem, use e (Nat.le_refl _) b atPC alive ?_ ?_ (by rw [hs]; exact bound)
          (fun m le c back => resume m (by omega) c (return_same mem hs back))⟩
        · change canonical (b.mem.readSize .q (sp b)) = true
          rw [hs, mem]; exact canon
        · rw [hs]
          exact Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp e).2).2 space
      cases u with
      | mk op len =>
        simp only [node, BitVec.ofNat_toNat, BitVec.setWidth_eq] at valid
        cases h : classify op with
        | none => simp [h] at valid
        | some act =>
          simp only [h, Option.any, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
          obtain ⟨⟨rfl, legal⟩, checked⟩ := valid
          cases act with
          | plain d i =>
            simp only [edges, Bool.and_eq_true, decide_eq_true_eq] at checked
            obtain ⟨mem, nr, alive, hs⟩ := scalar_frame d i len a live legal checked.1.1
            exact next checked.2 _ mem nr alive (hs checked.1.2)
          | jump k =>
            have can := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
            simp only [Action.op, X86.step, live, Cpu.setRipChecked, can, ↓reduceIte]
            exact next checked _ rfl rfl live rfl
          | branch c k =>
            obtain ⟨taken, skip⟩ := Bool.and_eq_true_iff.mp checked
            have can := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp taken).1).1
            simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
            simp only [Action.op, Cpu.setRipChecked, can, ↓reduceIte]
            split
            · exact next taken _ rfl rfl live rfl
            · exact next skip _ rfl rfl live rfl
          | countZero _ k =>
            obtain ⟨taken, skip⟩ := Bool.and_eq_true_iff.mp checked
            have can := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp taken).1).1
            simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
            simp only [Action.op, Cpu.setRipChecked, can, ↓reduceIte]
            split <;> split
            · exact next taken _ rfl rfl live rfl
            · exact next skip _ rfl rfl live rfl
            · exact next taken _ rfl rfl live rfl
            · exact next skip _ rfl rfl live rfl
          | countLoop kind addr32 disp =>
            obtain ⟨taken, skip⟩ := Bool.and_eq_true_iff.mp checked
            have can := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp taken).1).1
            have h := Solver.Certificate.LinkedFlow.loop_frame (k := kind) (a32 := addr32) a
              live legal can
            rcases h with ⟨mem, alive, rsp, rip⟩
            simp only [Action.op] at rsp ⊢
            cases rip with
            | inl hrip =>
              exact next taken _ mem hrip alive (by simp only [sp]; exact rsp)
            | inr hrip =>
              exact next skip _ mem hrip alive (by simp only [sp]; exact rsp)
          | ret =>
            unfold saved at canon
            simp only [Action.op, X86.step, live, canon, ↓reduceIte]
            refine ⟨.inl rfl, resume n (by omega) _ ⟨live, rfl, ?_, fun _ _ => rfl⟩⟩
            simp [sp, Cpu.setReg, Value.writeView]
          | call k =>
            obtain ⟨target, cont⟩ := Bool.and_eq_true_iff.mp checked
            have can := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp target).1).1
            have req := (of_decide_eq_true (Bool.and_eq_true_iff.mp target).2).2
            let nr := a.rip + BitVec.ofNat 64 len
            let b := (a.push .q nr).setRip (nr+k)
            obtain ⟨hs, depth, word, keep⟩ := pushed a nr (nr+k) (by omega)
            simp only [Action.op, X86.step, live, can, ↓reduceIte]
            refine ⟨.inr ⟨rfl, nr, rfl⟩, use target (Nat.le_refl _) b rfl live ?_ ?_ ?_ ?_⟩
            · rw [word]; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cont).1).1
            · rw [depth]; omega
            · rw [depth]; omega
            intro m le c back
            have restore : sp c = sp a := by rw [back.2.2.1, hs, BitVec.sub_add_cancel]
            have kept : Above a c := fun x hx =>
              (back.2.2.2 x (by rw [depth]; omega)).trans (keep x hx)
            refine use cont le c (back.2.1.trans word) back.1 ?_ ?_ (by rw [restore]; exact bound)
              (fun j hj d ret => resume j (by omega) d (return_call restore bound kept ret))
            · change canonical (c.mem.readN (sp c) 8) = true
              rw [restore, read_above kept _ _ (Nat.le_refl _) bound]; exact canon
            · rw [restore]
              exact Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp cont).2).2 space
          | push _ | pop _ | leave => contradiction

open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd
open Solver.EndToEnd.LinkedBlock (mirror)

/-- Use the same little-endian fold as the ISA's readN. -/
def word : List UInt8 → Val
  | [] => 0
  | b :: bs => (word bs <<< 8) ||| b.toBitVec.setWidth 64

def pointer (addr : Nat) : LinkedTable.Layout :=
  ⟨addr, 8, 8, 1, fun _ bs => (word bs).toNat⟩

private theorem read_word (m : Mem) (addr n : Nat) :
    m.readN (BitVec.ofNat 64 addr) n = word (fetch (mirror m) addr n) := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    rw [Mem.readN, fetch, word, ← ih, BitVec.ofNat_add]
    rfl

structure Call where
  site : Nat
  bytes : List UInt8
  continuation : List UInt8
  slots : List (Nat × Nat)
  targets : List Nat
  peak : Nat
  rows : List (Nat × Nat × Nat × List UInt8)
  indexed : Bool := false

def Call.next (r : Call) : Val := BitVec.ofNat 64 r.site + BitVec.ofNat 64 r.bytes.length
def Call.code (r : Call) : List Slice :=
  ⟨r.site, r.bytes⟩ :: r.rows.map fun (pc, _, _, bs) => ⟨pc, bs⟩
def Call.after (r : Call) : Slice := ⟨r.next.toNat, r.continuation⟩
def Call.marks (r : Call) : Marks := r.rows.map fun (pc, rank, depth, _) => (pc, rank, depth)
def Call.table (r : Call) : Table := ⟨r.slots.map Prod.snd, [], r.targets⟩

def Call.dispatch (r : Call) : JmpTarget → Bool
  | .rel k => r.slots.isEmpty && !r.indexed && r.targets == [(r.next + k).toNat]
  | .indirect (.mem ea) => r.table.check &&
    (r.indexed || (ea.ripRel && ea.seg.isNone && r.slots.any (·.1 == (r.next + ea.disp).toNat)))
  | _ => false

/-- Only indexed addressing requires a runtime selector bound. Fixed
RIP-relative slots and direct calls have no such premise. -/
def Call.Selector (r : Call) (a : Cpu) : JmpTarget → Prop
  | .indirect (.mem ea) => r.indexed = true → ∃ v, ((ea.addr a r.next).toNat, v) ∈ r.slots
  | _ => True

def destination (a : Cpu) (nr : Val) : JmpTarget → Val
  | .rel k => nr + k
  | .indirect o => a.readOperand .q nr o

def Slots (r : Call) (m : Mem) : Prop :=
  ∀ pair ∈ r.slots, (pointer pair.1).load (mirror m) 0 = pair.2

theorem included {r : Call} {a : Cpu} {t : JmpTarget}
    (ok : r.dispatch t = true) (bound : Slots r a.mem) (sel : r.Selector a t) :
    (destination a r.next t).toNat ∈ r.targets := by
  cases t with
  | rel k =>
    simp only [Call.dispatch, Bool.and_eq_true, beq_iff_eq] at ok
    simp [ok.2, destination]
  | indirect o =>
    cases o with
    | reg _ _ | imm _ => contradiction
    | mem ea =>
      obtain ⟨table, valid⟩ := Bool.and_eq_true_iff.mp ok
      have slot : ∃ v, ((ea.addr a r.next).toNat, v) ∈ r.slots := by
        rcases Bool.or_eq_true_iff.mp valid with dynamic | fixed
        · exact sel dynamic
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true,
          beq_iff_eq] at fixed
        obtain ⟨⟨rip, seg⟩, ⟨addr, v⟩, mem, eq⟩ := fixed
        change addr = _ at eq
        subst addr
        exact ⟨v, by simpa only [Ea.addr, Ea.offset, seg, rip, ↓reduceIte] using mem⟩
      obtain ⟨v, mem⟩ := slot
      have load := bound _ mem
      change (word (fetch (mirror a.mem) (ea.addr a r.next).toNat 8)).toNat = v at load
      rw [← read_word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at load
      change (a.mem.readN (ea.addr a r.next) 8).toNat ∈ r.targets
      rw [load]
      exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp table).2 v
        (List.mem_append_left _ (List.mem_map.mpr ⟨_, mem, rfl⟩)))

def Call.accept (r : Call) (t : JmpTarget) (g : Binary.Graph) (throughReturn := true) : Bool :=
  r.dispatch t && !(X86.Op.call t).lockIllegal && canonical r.next &&
    r.next.toNat != r.site && g.all (·.1 != r.next.toNat) &&
    (Binary.decode r.continuation).isSome && (!throughReturn || body g r.marks r.site) &&
    r.targets.all fun pc => decide (pc < 2^64) && canonical (BitVec.ofNat 64 pc) &&
      (!throughReturn || (g.lookup pc).isSome) && decide ((mark r.marks pc).2 + 8 ≤ r.peak)

def Call.root (r : Call) (t : JmpTarget) : Insn := .user ⟨.call t, r.bytes.length⟩

def Call.check (r : Call) (throughReturn := true) : Bool :=
  match lift r.code with
  | some ((site, .user ⟨.call t, n⟩) :: g) =>
    site == r.site && n == r.bytes.length && r.accept t g throughReturn
  | _ => false

def Done (r : Call) (a b : Cpu) : Prop :=
  b.rip = r.next ∧ sp b = sp a ∧ Above a b

theorem enter {throughReturn : Bool} {r : Call} {g : Binary.Graph} {t : JmpTarget} {a : Cpu}
    (ok : r.accept t g throughReturn = true) (start : a.rip.toNat = r.site)
    (live : a.stopped = false) (space : r.peak ≤ (sp a).toNat)
    (bound : Slots r a.mem) (sel : r.Selector a t) :
    let dst := destination a r.next t
    dst.toNat ∈ r.targets ∧
    X86.step ⟨.call t, r.bytes.length⟩ a = (a.push .q r.next).setRip dst ∧
    (throughReturn = true → ∀ n, Safe ((r.site, r.root t) :: g) (Done r a) n a) := by
  simp only [Call.accept, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨dispatch, legal⟩, canon⟩, _⟩, _⟩, _⟩, graph⟩, targets⟩ := ok
  let dst := destination a r.next t
  have mem := included dispatch bound sel
  have tgt := List.all_eq_true.mp targets _ mem
  simp only [Bool.and_eq_true, BitVec.ofNat_toNat, BitVec.setWidth_eq, decide_eq_true_eq] at tgt
  obtain ⟨⟨⟨_, can⟩, hit⟩, depth⟩ := tgt
  change (mark r.marks dst.toNat).2 + 8 ≤ r.peak at depth
  have nr : a.rip + BitVec.ofNat 64 r.bytes.length = r.next := by
    simp [Call.next, ← start]
  have step : X86.step ⟨.call t, r.bytes.length⟩ a = (a.push .q r.next).setRip dst := by
    simp only [X86.step, legal, live, Bool.false_eq_true, ite_false, nr]
    cases t <;> simp only [destination] at can <;> simp only [can, ↓reduceIte] <;> rfl
  refine ⟨mem, step, fun complete n => ?_⟩
  simp only [complete, Bool.not_true, Bool.false_or] at graph hit
  cases n with
  | zero => trivial
  | succ n =>
    refine ⟨live, .inr ⟨⟨.call t, r.bytes.length⟩, ?_, ?_⟩⟩
    · intro op
      have absent : (r.site, op) ∉ g := by
        intro h
        exact (bne_iff_ne.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (List.all_eq_true.mp graph _ h)).1).1) rfl
      simp [start, absent, Call.root]
    rw [step]
    obtain ⟨hs, size, savedWord, keep⟩ := pushed a r.next dst (by omega)
    refine ⟨.inr ⟨rfl, _, rfl⟩, summaries (r.root t) graph dst.toNat n ((a.push .q r.next).setRip dst) rfl hit live
      (by rw [savedWord]; exact canon) (by rw [size]; omega) (by rw [size]; omega) _ ?_⟩
    intro m _ b back
    cases m with
    | zero => trivial
    | succ m =>
      exact ⟨back.1, .inl ⟨back.2.1.trans savedWord,
        by rw [back.2.2.1, hs, BitVec.sub_add_cancel],
        fun x hx => (back.2.2.2 x (by rw [size]; omega)).trans (keep x hx)⟩⟩

variable {p : Platform}

def cpu (s : MachineState (platform p)) (i : CpuId) : Cpu :=
  let a : State := (s.cpus i).arch
  a.isa

def Call.summary (r : Call) (t : JmpTarget) (g : Binary.Graph) (p : Platform) :
    Summary (platform p) CpuId where
  rely _ _ := True
  contract i init := {
    pre := fun s => let a := cpu s i
      a.rip.toNat = r.site ∧ a.stopped = false ∧ r.peak ≤ (sp a).toNat ∧
      Slots r a.mem ∧ r.Selector a t ∧ Bound r.code s.memory
    post := fun s => let b := cpu s i
      b.stopped = false ∧ (∀ n, Safe g (Done r (cpu init i)) n b) ∧
      (Done r (cpu init i) b ∨
        (b.rip ≠ r.next ∧ ∃ u : Instr, fromBytes r.code s.memory b.rip.toNat (.user u)))
    rely := fun _ _ => True
    guarantee := fun s v => s.memory = v.memory ∧
      Solver.Certificate.LinkedFlow.frame true (cpu s i) (cpu v i)
    traceSafe := fun _ => True }

private theorem preserve {g : Binary.Graph} {i : CpuId} {s v : MachineState (platform p)}
    {l : Label} {exit : Cpu → Prop}
    (outside : ∀ a, exit a → ∀ op, (a.rip.toNat, op) ∉ g)
    (inv : ∀ n, Safe g exit n (cpu s i)) (step : (machine p (fromGraph g)).step s l v) :
    Solver.Certificate.LinkedFlow.frame true (cpu s i) (cpu v i) ∧
      ∀ n, Safe g exit n (cpu v i) := by
  obtain ⟨j, op, hit, _, _, rfl⟩ := step
  by_cases eq : i = j
  · subst j
    change ((cpu s i).rip.toNat, op) ∈ g at hit
    have one (n : Nat) : ∃ u : Instr, op = .user u ∧
        Solver.Certificate.LinkedFlow.frame true (cpu s i) (X86.step u (cpu s i)) ∧
        Safe g exit n (X86.step u (cpu s i)) := by
      rcases (inv (n+1)).2 with done | ⟨u, unique, rest⟩
      · exact False.elim (outside _ done _ hit)
      exact ⟨u, (unique op).mp hit, rest⟩
    obtain ⟨u, rfl, frameOk, _⟩ := one 0
    simp only [cpu, replaceCpu, ↓reduceIte, effect, retire]
    refine ⟨frameOk, fun n => ?_⟩
    obtain ⟨w, eq, _, safe⟩ := one n
    cases eq
    exact safe
  · simp only [cpu, replaceCpu, eq, ↓reduceIte]
    exact ⟨.inl rfl, inv⟩

theorem verified {r : Call} {t : JmpTarget} {g : Binary.Graph}
    (lifted : lift r.code = some ((r.site, r.root t) :: g)) (ok : r.accept t g = true) :
    (r.summary t ((r.site, r.root t) :: g) p).Valid (machine p (fromBytes r.code)) := by
  intro i init pre _
  obtain ⟨start, live, space, slots, sel, bytes⟩ := pre
  apply Binary.verified lifted bytes
  have safe := (enter ok start live space slots sel).2.2 rfl
  let full := (r.site, r.root t) :: g
  let exit := Done r (cpu init i)
  have outside (a : Cpu) (eq : a.rip = r.next) (op : Insn) : (a.rip.toNat, op) ∉ full := by
    have valid := ok
    simp only [Call.accept, Bool.and_eq_true, bne_iff_ne] at valid
    obtain ⟨⟨⟨⟨⟨_, ne⟩, other⟩, _⟩, _⟩, _⟩ := valid
    rw [eq]
    intro h
    rcases List.mem_cons.mp h with hit | hit
    · exact ne (congrArg Prod.fst hit)
    exact (bne_iff_ne.mp (List.all_eq_true.mp other _ hit)) rfl
  have out : ∀ a, exit a → ∀ op, (a.rip.toNat, op) ∉ full := fun a h => outside a h.1
  have inv : ∀ s, Reachable (machine p (fromGraph full)) init s →
      Bound r.code s.memory ∧ ∀ n, Safe full exit n (cpu s i) := by
    apply Reachable.invariant_induction
    · exact ⟨bytes, safe⟩
    rintro s l v ⟨b, ih⟩ edge
    exact ⟨by rw [text_preserved edge]; exact b, (preserve out ih edge).2⟩
  refine ⟨⟨start, live, space, slots, sel, bytes⟩, fun s _ _ hr edge =>
    ⟨(text_preserved edge).symm, (preserve out (inv s hr).2 edge).1⟩, ?_, fun _ _ _ => trivial⟩
  intro s hr
  obtain ⟨bound, all⟩ := inv s hr
  refine ⟨(all 1).1, all, ?_⟩
  rcases (all 1).2 with done | ⟨u, unique, _⟩
  · exact .inl done
  have mem := (unique _).mpr rfl
  obtain ⟨x, hx, pc, dec⟩ := (lift_exact lifted _ _).mp mem
  exact .inr ⟨fun eq => outside _ eq _ mem, u, x, hx, pc, by rw [bound x hx]; exact dec⟩

def inspect (f : File) (text data : Mapping) (r : Call) (throughReturn := true) : Bool :=
  r.check throughReturn && decide (r.site + r.bytes.length = r.next.toNat) &&
    ((r.after :: r.code).all fun x =>
      decide (text.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ text.base + text.len) &&
      f.slice (text.off + (x.pc - text.base)) x.bytes.length == x.bytes) &&
    (r.targets.all fun dst => decide (text.base ≤ dst ∧ dst + 1 ≤ text.base + text.len)) &&
    r.slots.all fun (addr, dst) =>
      decide (data.base ≤ addr ∧ addr + 8 ≤ data.base + data.len) &&
      (word (f.slice (data.off + (addr - data.base)) 8)).toNat == dst

/-- Both ports may be initialized from the same image. The code port
stays immutable. The data port reads the selected slot before the push.
Transfer proofs end at the callee entry. With throughReturn, the cut
includes the callee and stops before executing the caller's continuation. -/
def Receipt (f : File) (img : Image) (r : Call) (throughReturn := true) : Prop :=
  parse f.bytes false = some img ∧
  ∃ t g, lift r.code = some ((r.site, r.root t) :: g) ∧
    r.site + r.bytes.length = r.next.toNat ∧
    (∀ a, r.indexed = false → r.Selector a t) ∧
    ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a := cpu s i
    Loaded img s.memory → Loaded img (mirror a.mem) → a.rip.toNat = r.site →
    a.stopped = false → r.peak ≤ (sp a).toNat → r.Selector a t →
    let dst := destination a r.next t
    dst.toNat ∈ r.targets ∧
    (∃ v, (machine p (fromBytes r.code)).step s .tau v ∧
      cpu v i = (a.push .q r.next).setRip dst ∧ saved (cpu v i) = r.next ∧
      ∃ text : Mapping, text.ok f ∧ text.segment f ∈ img.segments ∧
        text.base ≤ dst.toNat ∧ dst.toNat + 1 ≤ text.base + text.len ∧
        fetch v.memory dst.toNat 1 = f.slice (text.off + (dst.toNat - text.base)) 1) ∧
    (∃ op, fromBytes [r.after] s.memory r.next.toNat op) ∧
    (throughReturn = true →
    ContractSatisfied (machine p (fromBytes r.code)) s
      ((r.summary t ((r.site, r.root t) :: g) p).contract i s) ∧
    ∀ v, Reachable (machine p (fromBytes r.code)) s v → (cpu v i).rip = r.next →
      Done r a (cpu v i) ∧ ∃ op, fromBytes [r.after] v.memory r.next.toNat op)

private theorem checked {r : Call} {mode : Bool} (ok : r.check mode = true) :
    ∃ t g, lift r.code = some ((r.site, r.root t) :: g) ∧ r.accept t g mode = true := by
  unfold Call.check at ok
  split at ok
  · rename_i site t n g eq
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, rfl⟩, h⟩ := ok
    exact ⟨t, g, eq, h⟩
  · contradiction

theorem batch (throughReturn : Bool) {f : File} {img : Image} {text data : Mapping} {exec : Bool} {rs : List Call}
    (parsed : parse f.bytes false = some img)
    (tx : text.ok f) (tm : text.segment f ∈ img.segments)
    (dx : data.ok f) (dm : data.segment f exec ∈ img.segments)
    (ok : rs.all (fun r => inspect f text data r throughReturn) = true) :
    ∀ r ∈ rs, Receipt f img r throughReturn := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨good, nr⟩, slices⟩, landings⟩, fields⟩ := h
  obtain ⟨t, g, lifted, valid⟩ := checked good
  refine ⟨parsed, t, g, lifted, nr, ?_, ?_⟩
  · intro a fixed
    cases t with
    | rel _ => trivial
    | indirect o => cases o <;> simp [Call.Selector, fixed]
  intro p s i a textLoaded dataLoaded start live space selector
  have slots : Slots r a.mem := by
    rintro ⟨addr, dst⟩ mem
    have field := List.all_eq_true.mp fields _ mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at field
    change (word (fetch (mirror a.mem) addr 8)).toNat = dst
    rw [fetch_slice dx dm dataLoaded field.1.1 field.1.2]
    exact field.2
  have all : Bound (r.after :: r.code) s.memory := by
    intro x hx
    have bytes := List.all_eq_true.mp slices x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bytes
    rw [fetch_slice tx tm textLoaded bytes.1.1 bytes.1.2]
    exact bytes.2
  have bound : Bound r.code s.memory := fun x hx => all x (List.mem_cons_of_mem _ hx)
  obtain ⟨mem, step, _⟩ := enter valid start live space slots selector
  have dec := valid
  simp only [Call.accept, Bool.and_eq_true] at dec
  obtain ⟨op, found⟩ := Option.isSome_iff_exists.mp dec.1.1.2
  have cont : fromBytes [r.after] s.memory r.next.toNat op :=
    ⟨r.after, .head _, rfl, by rw [all r.after (.head _)]; exact found⟩
  refine ⟨mem, ?_, ⟨op, cont⟩, ?_⟩
  · let v := replaceCpu s i { s.cpus i with arch :=
      (effect (r.root t) i (s.cpus i).arch).2 }
    let dst := destination a r.next t
    have cpuEq : cpu v i = (a.push .q r.next).setRip dst := by
      simpa only [v, dst, a, cpu, replaceCpu, ↓reduceIte, Call.root, effect, retire] using step
    refine ⟨v, (step_iff lifted bound).mpr ⟨i, r.root t, ?_, ⟨live, by simp [Call.root]⟩,
      rfl, rfl⟩, cpuEq, ?_, ?_⟩
    · change (a.rip.toNat, r.root t) ∈ _
      rw [start]; exact .head _
    · have need := (of_decide_eq_true (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp dec.2 _ mem)).2)
      rw [cpuEq]
      exact (pushed a r.next dst (by omega)).2.2.1
    · obtain ⟨lo, hi⟩ := of_decide_eq_true (List.all_eq_true.mp landings _ mem)
      exact ⟨text, tx, tm, lo, hi, fetch_slice tx tm textLoaded lo hi⟩
  rintro rfl
  have cert := verified lifted valid i s ⟨start, live, space, slots, selector, bound⟩ trivial
  refine ⟨cert, ?_⟩
  intro v reach rip
  have done := (cert.reachPost v reach).2.2.resolve_right (fun h => h.1 rip)
  have stable : v.memory = s.memory := by
    exact Reachable.invariant_induction (Inv := fun u => u.memory = s.memory) rfl
      (fun _ _ _ ih e => (text_preserved e).trans ih) v reach
  exact ⟨done, op, stable.symm ▸ cont⟩

end Solver.CallGraph.Linked
