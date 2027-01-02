import Solver.EndToEnd.SyscallEntry
import Solver.Binary.Save

/-! Between traps, fetch user instructions through the executing CPU's
effective translations. As in the stub machine, data operands use the
ISA's virtual store. Its writes are not writes to physical RAM. -/
namespace Solver.EndToEnd.UserSegment
open Solver.Core Solver.Machine Solver.Machine.Privilege
open TranslatedBlock (tlb)
open LinkedBlock (cpu)

theorem read_written (m : X86.Mem) (a v : X86.Val) :
    (m.writeSize .q a v).readSize .q a = v := by
  have apart (x y : X86.Val) (h : x ≠ y) : a + x ≠ a + y :=
    fun e => h ((BitVec.add_right_inj _).mp e)
  have first (y : X86.Val) (h : 0 ≠ y) : a ≠ a + y := by
    exact fun e => apart 0 y h ((BitVec.add_zero a).trans e)
  simp only [X86.Mem.readSize, X86.Mem.writeSize, show X86.Size.q.bytes = 8 by rfl,
    X86.Mem.readN, X86.Mem.writeN, BitVec.add_assoc]
  simp (disch := (first | apply apart; decide | apply first; decide)) only
    [X86.Mem.read_write_same, X86.Mem.read_write_ne]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  have range : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases range with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) [decide_eq_true, decide_eq_false] <;> congr 1 <;> omega

def machine (p : Platform) (space : Space) (i : CpuId) (cuts : List Binary.Slice) :
    MachineSemantics (LinkedBlock.platform p) where
  step s l t := ∃ op : _root_.X86.Instr,
    SyscallEntry.select space (tlb s i) cuts s.memory (cpu s i).rip.toNat (.user op) ∧
    (cpu s i).stopped = false ∧ l = .tau ∧
    t = replaceCpu s i { s.cpus i with
      arch := Arch.X86.retire (s.cpus i).arch (_root_.X86.step op (cpu s i)) }

variable {p : Platform} {space : Space} {i : CpuId} {cuts : List Binary.Slice}

def frame (i : CpuId) (s : LinkedBlock.State p) :=
  (s.memory, tlb s i, (s.cpus i).arch.mode, ((s.cpus i).arch.read .efer)[0])

theorem frame_step {s t : LinkedBlock.State p} {l : Label}
    (step : (machine p space i cuts).step s l t) : frame i t = frame i s := by
  obtain ⟨_, _, _, _, rfl⟩ := step
  unfold frame tlb
  simp only [replaceCpu, ↓reduceIte]
  rfl

def contract (i : CpuId) (s : LinkedBlock.State p) : Contract (LinkedBlock.platform p) where
  pre t := frame i t = frame i s
  post t := frame i t = frame i s
  rely _ _ := True
  guarantee a b := frame i b = frame i a
  traceSafe tr := ∀ l ∈ tr, l = .tau

theorem verified (space : Space) (i : CpuId) (cuts : List Binary.Slice) (s : LinkedBlock.State p) :
    ContractSatisfied (machine p space i cuts) s (contract i s) := by
  refine ⟨rfl, fun _ _ _ _ h => frame_step h, ?_, ?_⟩
  · exact View.frameLift_sound (M := machine p space i cuts) (frame (p := p) i) (fun _ _ _ => False)
      (fun _ _ _ h => .inl (frame_step h)) (init := s) (Inv := fun f => f = frame i s)
      rfl (fun _ _ _ _ h => h.elim)
  · intro tr t path
    change ∀ l ∈ tr, l = .tau
    induction path with
    | refl => simp
    | step h _ ih =>
      obtain ⟨_, _, _, rfl, _⟩ := h
      simpa using ih

/-- Forget the user-only restriction and replay with the starting TLB.
No stack or register values are supplied by the simulation. -/
def simulation (p : Platform) (space : Space) (i : CpuId) (cuts : List Binary.Slice) (cache : Tlb) :
    ForwardSim (machine p space i cuts) (SyscallEntry.stubMachine p space cache cuts) some where
  rel s t := s = t ∧ tlb s i = cache
  sim := by
    rintro s l t _ ⟨rfl, rfl⟩ h
    have same := congrArg (fun f => f.2.1) (frame_step h)
    obtain ⟨op, hit, live, rfl, rfl⟩ := h
    exact ⟨_, Steps.single ⟨i, .user op, hit, ⟨live, by simp⟩, rfl, rfl⟩, rfl, same⟩

theorem replay {s t : LinkedBlock.State p} {tr : Trace}
    (path : Steps (machine p space i cuts) s tr t) :
    Steps (SyscallEntry.stubMachine p space (tlb s i) cuts) s tr t ∧
    t.memory = s.memory ∧ tlb t i = tlb s i ∧
    (t.cpus i).arch.mode = (s.cpus i).arch.mode ∧
    ((t.cpus i).arch.read .efer)[0] = ((s.cpus i).arch.read .efer)[0] := by
  obtain ⟨_, run, rfl, _⟩ := Binary.replay_steps (simulation p space i cuts (tlb s i))
    path (s₂ := s) ⟨rfl, rfl⟩
  have kept : frame i t = frame i s := (verified space i cuts s).reachPost t ⟨tr, path⟩
  exact ⟨run, by simpa only [frame, Prod.mk.injEq] using kept⟩

/-- The user machine cannot program the syscall target or replace the
proposed kernel instruction boundaries. -/
theorem handler {s t : LinkedBlock.State p} {tr : Trace}
    (path : Steps (machine p space i cuts) s tr t) :
    (t.cpus i).arch.read .lstar = (s.cpus i).arch.read .lstar ∧
    LinkedBlock.code t i = LinkedBlock.code s i := by
  induction path with
  | refl => exact ⟨rfl, rfl⟩
  | step first _ ih =>
    obtain ⟨_, _, _, _, rfl⟩ := first
    simp only [LinkedBlock.code, replaceCpu, ↓reduceIte] at ih ⊢
    exact ih

theorem return_cache {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    (step : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u) :
    tlb u i = tlb w i := by
  obtain ⟨_, _, j, c, ⟨op, ⟨rfl, rfl⟩, _, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := Arch.X86.sysret (w.cpus j).arch } = c at state
  subst c
  funext v
  simp [tlb, replaceCpu]

/-- Construct the actual pre-trap path, including any virtual stack
accesses. Each proposed move must be fetched again at its running PC. -/
theorem shuffle {g : Binary.Graph} (lifted : Binary.lift cuts = some g)
    (ms : List Binary.Stub.Move) {a : Arch.X86.State}
    (chain : Binary.chain a.isa.rip (Binary.Stub.entry ms) ⊆ g)
    {s : LinkedBlock.State p} (start : (s.cpus i).arch = a)
    (live : a.isa.stopped = false)
    (bound : SyscallEntry.BoundText space (tlb s i) s.memory cuts) :
    ∃ t, Steps (machine p space i cuts) s (List.replicate ms.length .tau) t ∧
      (t.cpus i).arch = Binary.Stub.shuffle ms a := by
  induction ms generalizing a s with
  | nil => exact ⟨s, .refl _, start⟩
  | cons m ms ih =>
    have hit : (a.isa.rip.toNat, m.insn) ∈ g :=
      chain (by simp [Binary.Stub.entry, Binary.chain])
    obtain ⟨x, hx, pc, dec⟩ := (Binary.lift_exact lifted _ _).mp hit
    obtain ⟨pa, maps, bytes⟩ := bound x hx
    obtain ⟨last, got⟩ := TranslatedBlock.read_mapped s.memory maps
    rw [bytes, pc] at got
    let u := replaceCpu s i { s.cpus i with arch := m.apply a }
    have one : (machine p space i cuts).step s .tau u := by
      have effect := m.correct i a live
      cases op : m.insn with
      | trap => simp [Binary.Stub.Move.insn] at op
      | user inst =>
        rw [op] at effect dec
        refine ⟨inst, ?_, ?_, rfl, ?_⟩
        · unfold cpu
          rw [start]
          exact ⟨x, hx, pc, x.bytes, last, got, dec⟩
        · unfold cpu
          rw [start]
          exact live
        · have eq := congrArg Prod.snd effect
          change Arch.X86.retire a (_root_.X86.step inst a.isa) = m.apply a at eq
          simp only [u, cpu, start, eq]
    have cache := congrArg (fun f => f.2.1) (frame_step one)
    change tlb u i = tlb s i at cache
    obtain ⟨t, path, result⟩ := ih (a := m.apply a) (s := u)
      (by unfold Binary.Stub.Move.apply; cases m.action <;>
            exact fun _ h => chain (List.mem_cons_of_mem _ h))
      (by simp [u, replaceCpu]; rfl)
      (by unfold Binary.Stub.Move.apply; cases m.action <;> exact live)
      (by rw [cache]; exact bound)
    rw [List.length_cons, List.replicate_succ]
    exact ⟨t, .step one path, result⟩

theorem return_live {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    (step : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u) :
    (cpu u i).stopped = false := by
  obtain ⟨live, _, j, c, ⟨op, ⟨rfl, rfl⟩, _, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := Arch.X86.sysret (w.cpus j).arch } = c at state
  subst c
  simp only [cpu, replaceCpu, ↓reduceIte]
  exact live

theorem returned {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    (step : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u) :
    (u.cpus i).arch.mode = .user ∧ ((u.cpus i).arch.read .efer)[0] = true := by
  obtain ⟨_, _, j, c, ⟨op, ⟨rfl, rfl⟩, ok, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := Arch.X86.sysret (w.cpus j).arch } = c at state
  subst c
  simp only [replaceCpu, ↓reduceIte]
  exact ⟨rfl, ok.2.1⟩

theorem append_cuts (more : List Binary.Slice) {s t : LinkedBlock.State p} {tr : Trace}
    (run : Steps (machine p space i cuts) s tr t) :
    Steps (machine p space i (cuts ++ more)) s tr t := by
  induction run with
  | refl => exact .refl _
  | step h _ ih =>
    obtain ⟨op, ⟨x, hx, fetch⟩, rest⟩ := h
    exact .step ⟨op, ⟨x, List.mem_append_left _ hx, fetch⟩, rest⟩ ih

/-- Execute an ordered list of user cuts. Branches use the actual flags,
stack and TLS. The next proposed PC must agree with the ISA result.
There is no postcondition check on the last state. -/
def follow (i : CpuId) : List Binary.Slice → LinkedBlock.State p → Option (LinkedBlock.State p)
  | [], s => some s
  | x :: xs, s =>
    if (cpu s i).rip.toNat = x.pc ∧ (cpu s i).stopped = false then
      match Binary.decode x.bytes with
      | some (.user op) => follow i xs (replaceCpu s i { s.cpus i with
          arch := Arch.X86.retire (s.cpus i).arch (_root_.X86.step op (cpu s i)) })
      | _ => none
    else none

theorem follow_append (xs ys : List Binary.Slice) (s : LinkedBlock.State p) :
    follow i (xs ++ ys) s = (follow i xs s).bind (follow i ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, follow]
    split <;> try rfl
    split <;> try rfl
    apply ih

/-- A successful replay starts at its first proposed PC. -/
theorem follow_head {x : Binary.Slice} {xs : List Binary.Slice} {s t : LinkedBlock.State p}
    (path : follow i (x :: xs) s = some t) : (cpu s i).rip.toNat = x.pc := by
  rw [follow] at path
  split at path
  · rename_i ok; exact ok.1
  · contradiction

/-- Project away only RIP between cuts, retaining the effects of calls,
loads and stores. A conditional jump can be skipped in this projection
when its taken target is canonical. -/
def project (c : _root_.X86.Cpu) (x : Binary.Slice) : _root_.X86.Cpu :=
  let a := { c with rip := BitVec.ofNat 64 x.pc, ms := none }
  match Binary.decode x.bytes with
  | some (.user op) =>
    let next := _root_.X86.step op a
    let out := match op.op with
      | .call (.rel d) =>
        if _root_.X86.canonical (BitVec.ofNat 64 x.pc + BitVec.ofNat 64 op.len + d) then
          a.push .q (a.rip + BitVec.ofNat 64 op.len) else next
      | .jmp (.rel d) =>
        if _root_.X86.canonical (BitVec.ofNat 64 x.pc + BitVec.ofNat 64 op.len + d) then a else next
      | .jcc _ d =>
        if _root_.X86.canonical (BitVec.ofNat 64 x.pc + BitVec.ofNat 64 op.len + d) then a else next
      | _ => next
    { out with rip := 0 }
  | _ => c

/-- A jump writes no register, even when its target comes from memory and
the projection cannot decide whether that target is canonical. -/
theorem project_jmp (c : _root_.X86.Cpu) {x : Binary.Slice}
    (jump : ∃ op target, Binary.decode x.bytes = some (.user op) ∧ op.op = .jmp target) :
    (project c x).regs = c.regs := by
  obtain ⟨op, target, dec, kind⟩ := jump
  have keep : (_root_.X86.step op { c with rip := BitVec.ofNat 64 x.pc, ms := none }).regs =
      c.regs := by
    unfold _root_.X86.step
    rw [kind]
    cases target <;>
      simp only [_root_.X86.Cpu.setRipChecked] <;>
      repeat' (first | rfl | split)
  simp only [project, dec]
  split
  · rename_i h; cases kind.symm.trans h
  · split <;> first | rfl | exact keep
  · rename_i h; cases kind.symm.trans h
  · exact keep

private theorem project_step {x : Binary.Slice} {op : _root_.X86.Instr} {c : _root_.X86.Cpu}
    (dec : Binary.decode x.bytes = some (.user op))
    (pc : c.rip.toNat = x.pc) (live : c.stopped = false) :
    project { c with rip := 0 } x = { _root_.X86.step op c with rip := 0 } := by
  have ms : c.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp live)
  have eq : { c with rip := BitVec.ofNat 64 x.pc, ms := none } = c := by
    simp [← pc, ← ms]
  simp only [project, dec, eq]
  split
  · rename_i disp h
    split
    · rename_i canon
      have legal : (_root_.X86.Op.call (.rel disp)).lockIllegal = false := rfl
      simp [← pc] at canon
      simp only [_root_.X86.step, live, legal, h, Bool.false_eq_true, ↓reduceIte,
        canon]
      simp [← pc, _root_.X86.Cpu.setRip]
    · rfl
  · rename_i disp h
    split
    · rename_i canon
      have legal : (_root_.X86.Op.jmp (.rel disp)).lockIllegal = false := rfl
      simp [← pc] at canon
      simp only [_root_.X86.step, live, legal, h, Bool.false_eq_true, ↓reduceIte,
        _root_.X86.Cpu.setRipChecked, canon]
    · rfl
  · rename_i cond disp h
    split
    · rename_i canon
      have legal : (_root_.X86.Op.jcc cond disp).lockIllegal = false := rfl
      simp [← pc] at canon
      simp only [_root_.X86.step, live, legal, h, Bool.false_eq_true,
        ↓reduceIte, _root_.X86.Cpu.setRipChecked, canon]
      split <;> rfl
    · rfl
  · rfl

theorem follow_sound {s t : LinkedBlock.State p} {xs : List Binary.Slice}
    (path : follow i xs s = some t)
    (bound : SyscallEntry.BoundText space (tlb s i) s.memory xs) (sub : xs ⊆ cuts) :
    Steps (machine p space i cuts) s (List.replicate xs.length .tau) t ∧
    xs.foldl project { cpu s i with rip := 0 } = { cpu t i with rip := 0 } := by
  induction xs generalizing s with
  | nil =>
    simp only [follow, Option.some.injEq] at path
    subst t
    exact ⟨.refl _, rfl⟩
  | cons x xs ih =>
    rw [follow] at path
    split at path <;> try contradiction
    rename_i ok
    split at path <;> try contradiction
    rename_i op dec
    obtain ⟨pa, maps, bytes⟩ := bound x (.head _)
    obtain ⟨last, got⟩ := TranslatedBlock.read_mapped s.memory maps
    rw [bytes, ← ok.1] at got
    let u := replaceCpu s i { s.cpus i with
      arch := Arch.X86.retire (s.cpus i).arch (_root_.X86.step op (cpu s i)) }
    have first : (machine p space i cuts).step s .tau u :=
      ⟨op, ⟨x, sub (.head _), ok.1.symm, x.bytes, last, got, dec⟩, ok.2, rfl, rfl⟩
    have cache : tlb u i = tlb s i := congrArg (fun f => f.2.1) (frame_step first)
    obtain ⟨rest, result⟩ := ih (s := u) path
      (by rw [cache]; exact fun y hy => bound y (.tail _ hy))
      (fun _ h => sub (.tail _ h))
    rw [List.length_cons, List.replicate_succ, List.foldl_cons, project_step dec ok.1 ok.2]
    refine ⟨.step first rest, Eq.trans ?_ result⟩
    simp only [u, cpu, replaceCpu, ↓reduceIte]
    rfl

/-- Replay just the ISA component, including the real branch targets and flags. -/
def run : List Binary.Slice → _root_.X86.Cpu → Option _root_.X86.Cpu
  | [], a => some a
  | x :: xs, a =>
    if a.rip.toNat = x.pc ∧ a.stopped = false then
      match Binary.decode x.bytes with
      | some (.user op) => run xs (_root_.X86.step op a)
      | _ => none
    else none

theorem run_eq (xs : List Binary.Slice) (s : LinkedBlock.State p) :
    run xs (cpu s i) = (follow i xs s).map (fun t => cpu t i) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [run, follow]
    split <;> try rfl
    split <;> try rfl
    rw [← ih]
    simp only [cpu, replaceCpu, ↓reduceIte]
    rfl

/-- Turn a register-level computation into fetched steps in the original state. -/
theorem run_sound {xs : List Binary.Slice} {s : LinkedBlock.State p} {a : _root_.X86.Cpu}
    (result : run xs (cpu s i) = some a)
    (bound : SyscallEntry.BoundText space (tlb s i) s.memory xs) (sub : xs ⊆ cuts) :
    ∃ t, Steps (machine p space i cuts) s (List.replicate xs.length .tau) t ∧ cpu t i = a := by
  rw [run_eq, Option.map_eq_some_iff] at result
  obtain ⟨t, path, eq⟩ := result
  exact ⟨t, (follow_sound path bound sub).1, eq⟩

theorem run_append (xs ys : List Binary.Slice) (a : _root_.X86.Cpu) :
    run (xs ++ ys) a = (run xs a).bind (run ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    split <;> try rfl
    split <;> try rfl
    apply ih

/-- The final transfer reaches its destination for every running input.
No stack contents or branch outcomes are supplied by the caller here. -/
def Lands (first : Binary.Slice) (rest : List Binary.Slice) (dest : Nat) : Prop :=
  ∀ a : _root_.X86.Cpu, ∃ b,
    run (first :: rest) { a with rip := BitVec.ofNat 64 first.pc, ms := none } = some b ∧
    b.rip.toNat = dest ∧ b.stopped = false

theorem Lands.result {first : Binary.Slice} {rest xs : List Binary.Slice} {dest : Nat}
    {a b : _root_.X86.Cpu} (lands : Lands first rest dest)
    (path : run (xs ++ first :: rest) a = some b) :
    b.rip.toNat = dest ∧ b.stopped = false := by
  rw [run_append, Option.bind_eq_some_iff] at path
  obtain ⟨c, _, last⟩ := path
  obtain ⟨d, calcPath, hit⟩ := lands c
  have valid : c.rip.toNat = first.pc ∧ c.stopped = false := by
    apply Classical.byContradiction
    intro h
    simp [run, h] at last
  have ms : c.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp valid.2)
  simp only [← valid.1, BitVec.ofNat_toNat, ← ms] at calcPath
  have eq : b = d := Option.some.inj (last.symm.trans calcPath)
  exact eq.symm ▸ hit

/-! ### Stack frames of fetched PUSH and POP instructions -/

open Solver.Binary
open _root_.X86 (GPR Operand Op Regs)

/-- The operation of a user instruction whose lock prefix, if any, is legal. -/
def opAt (q : Binary.Slice) : Option Op :=
  match Binary.decode q.bytes with
  | some (.user i) => if i.op.lockIllegal then none else some i.op
  | _ => none

theorem opAt_decode {q : Binary.Slice} {op : Op} (h : opAt q = some op) :
    Binary.decode q.bytes = some (.user ⟨op, q.bytes.length⟩) ∧ op.lockIllegal = false := by
  unfold opAt at h
  split at h <;> try contradiction
  rename_i i hit
  split at h <;> try contradiction
  rename_i legal
  cases h
  refine ⟨?_, by simpa using legal⟩
  have size : i.len = q.bytes.length := by
    unfold Binary.decode at hit
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
    obtain ⟨_, _, hit⟩ := hit
    split at hit
    · simp [pure] at hit
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hit
      obtain ⟨_, _, hit⟩ := hit
      cases hit
      rfl
  rw [hit, ← size]

/-- The cuts are adjacent, starting at `pc`. -/
def Straight : Nat → List Binary.Slice → Prop
  | _, [] => True
  | pc, q :: qs => q.pc = pc ∧ pc + q.bytes.length < 2^64 ∧ Straight (pc + q.bytes.length) qs

instance : ∀ pc qs, Decidable (Straight pc qs)
  | _, [] => isTrue trivial
  | pc, q :: qs =>
    have := instDecidableStraight (pc + q.bytes.length) qs
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def stop (pc : Nat) (qs : List Binary.Slice) : Nat := qs.foldl (fun n q => n + q.bytes.length) pc

theorem run_one {q : Binary.Slice} {qs : List Binary.Slice} {op : Op} {a : _root_.X86.Cpu}
    (dec : opAt q = some op) (pc : a.rip.toNat = q.pc) (live : a.stopped = false) :
    run (q :: qs) a = run qs (_root_.X86.step ⟨op, q.bytes.length⟩ a) := by
  rw [run, ite_eq_left ⟨pc, live⟩, (opAt_decode dec).1]

private theorem next_pc {a : _root_.X86.Cpu} {pc n : Nat} (at_ : a.rip.toNat = pc)
    (fits : pc + n < 2^64) : (a.rip + BitVec.ofNat 64 n).toNat = pc + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, at_, Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt fits]

/-- The stack slot written by push number `i`, relative to the entry RSP. -/
def slot (i : Nat) : X86.Val := -BitVec.ofNat 64 (8 * (i + 1))

/-- Sources whose value does not depend on RSP: another register, an
immediate, or a memory operand with neither base nor index. -/
def independent : Operand → Bool
  | .reg r h8 => decide (r ≠ .rsp) && !h8
  | .imm _ => true
  | .mem ea => ea.base.isNone && ea.index.isNone

/-- The value a push at `q` would read in state `a`. -/
def pushValue (a : _root_.X86.Cpu) (q : Binary.Slice × Operand) : X86.Val :=
  a.readOperand .q (BitVec.ofNat 64 (q.1.pc + q.1.bytes.length)) q.2

/-- A memory source stays outside every slot of the frame being built. -/
def Clear (a : _root_.X86.Cpu) (sp : X86.Val) (n : Nat) (q : Binary.Slice × Operand) : Prop :=
  match q.2 with
  | .mem ea => ∀ i < n,
      Save.Separate (ea.addr a (BitVec.ofNat 64 (q.1.pc + q.1.bytes.length))) (sp + slot i)
  | _ => True

def words (d : Nat) (vs : List X86.Val) : Save.Words :=
  (vs.zipIdx d).map fun v => (slot v.2, v.1)

private theorem write_apart (sp q : X86.Val) (m : X86.Mem) (ws : Save.Words)
    (apart : ∀ w ∈ ws, Save.Separate q (sp + w.1)) :
    (Save.write sp m ws).readSize .q q = m.readSize .q q := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [Save.write, ih _ (fun x h => apart x (.tail _ h))]
    exact Save.preserved m q sp w.1 w.2 (apart w (.head _))

structure Pushed (a : _root_.X86.Cpu) (sp : X86.Val) (d : Nat) (vs : List X86.Val)
    (pc : Nat) (b : _root_.X86.Cpu) : Prop where
  rsp : b.regs.get .rsp = sp - BitVec.ofNat 64 (8 * (d + vs.length))
  regs : ∀ r, r ≠ GPR.rsp → b.regs.get r = a.regs.get r
  mem : b.mem = Save.write sp a.mem (words d vs)
  rip : b.rip.toNat = pc
  live : b.stopped = false
  gs : b.gsBase = a.gsBase
  fs : b.fsBase = a.fsBase

theorem pushes (sp : X86.Val) (n : Nat) (xs : List (Binary.Slice × Operand))
    (tail : List Binary.Slice) (d : Nat) (bound : d + xs.length ≤ n)
    (dec : ∀ x ∈ xs, opAt x.1 = some (.push .q x.2) ∧ independent x.2 = true)
    {pc : Nat} (straight : Straight pc (xs.map Prod.fst))
    (a : _root_.X86.Cpu) (live : a.stopped = false) (at_ : a.rip.toNat = pc)
    (top : a.regs.get .rsp = sp - BitVec.ofNat 64 (8 * d))
    (clear : ∀ x ∈ xs, Clear a sp n x) :
    ∃ b, run (xs.map Prod.fst ++ tail) a = run tail b ∧
      Pushed a sp d (xs.map (pushValue a)) (stop pc (xs.map Prod.fst)) b := by
  induction xs generalizing d pc a with
  | nil => exact ⟨a, rfl, by simpa using top, fun _ _ => rfl, rfl, at_, live, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨op, free⟩ := dec x (.head _)
    obtain ⟨here, fits, later⟩ := straight
    have start : a.rip.toNat = x.1.pc := at_.trans here.symm
    have next : a.rip + BitVec.ofNat 64 x.1.bytes.length =
        BitVec.ofNat 64 (x.1.pc + x.1.bytes.length) := by
      rw [BitVec.ofNat_add, ← start, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    let v := pushValue a x
    let b : _root_.X86.Cpu :=
      (a.push .q v).setRip (a.rip + BitVec.ofNat 64 x.1.bytes.length)
    have one : _root_.X86.step ⟨.push .q x.2, x.1.bytes.length⟩ a = b := by
      simp only [_root_.X86.step, live, (opAt_decode op).2, Bool.false_eq_true, ↓reduceIte, b, v,
        pushValue, next]
    have sp' : a.regs.get .rsp - BitVec.ofNat 64 X86.Size.q.bytes = sp + slot d := by
      rw [top, show X86.Size.q.bytes = 8 by rfl, slot, ← BitVec.sub_eq_add_neg, BitVec.sub_sub,
        ← BitVec.ofNat_add, Nat.mul_add]
    have mem : b.mem = a.mem.writeSize .q (sp + slot d) v := by
      change a.mem.writeSize .q (a.regs.get .rsp - BitVec.ofNat 64 X86.Size.q.bytes) v = _
      rw [sp']
    have top' : b.regs.get .rsp = sp - BitVec.ofNat 64 (8 * (d + 1)) := by
      change (a.regs.set .rsp (a.regs.get .rsp - BitVec.ofNat 64 X86.Size.q.bytes)).get .rsp = _
      rw [X86.Regs.get_set_same, sp', slot, ← BitVec.sub_eq_add_neg]
    have keep : ∀ r, r ≠ GPR.rsp → b.regs.get r = a.regs.get r := fun r ne => by
      change (a.regs.set .rsp _).get r = _
      exact X86.Regs.get_set_ne _ _ _ _ (Ne.symm ne)
    have same : ∀ y ∈ xs, pushValue b y = pushValue a y ∧ Clear b sp n y := by
      intro y hy
      have free' := (dec y (.tail _ hy)).2
      have safe := clear y (.tail _ hy)
      cases h : y.2 with
      | reg r h8 =>
        simp only [h, independent, Bool.and_eq_true, Bool.not_eq_true'] at free'
        have other : r ≠ .rsp := of_decide_eq_true free'.1
        refine ⟨?_, by simp [Clear, h]⟩
        simp only [pushValue, h, _root_.X86.Cpu.readOperand, free'.2, _root_.X86.Cpu.getReg,
          keep r other]
      | imm w => exact ⟨by simp [pushValue, h, _root_.X86.Cpu.readOperand], by simp [Clear, h]⟩
      | mem ea =>
        simp only [h, independent, Bool.and_eq_true, Option.isNone_iff_eq_none] at free'
        simp only [Clear, h] at safe ⊢
        have addr : ∀ nr, ea.addr b nr = ea.addr a nr := fun nr => by
          simp only [_root_.X86.Ea.addr, _root_.X86.Ea.offset, free'.1, free'.2]
          rfl
        refine ⟨?_, fun i lt => addr _ ▸ safe i lt⟩
        simp only [pushValue, h, _root_.X86.Cpu.readOperand, addr, _root_.X86.Cpu.readMem, mem]
        exact Save.preserved _ _ _ _ _ (safe d (by simp at bound; omega))
    obtain ⟨c, path, out⟩ := ih (d + 1) (by simp at bound ⊢; omega)
      (fun y hy => dec y (.tail _ hy)) later b live (next_pc at_ fits) top'
      (fun y hy => (same y hy).2)
    have values : xs.map (pushValue b) = xs.map (pushValue a) :=
      List.map_congr_left fun y hy => (same y hy).1
    rw [values] at out
    refine ⟨c, ?_, ?_, fun r ne => (out.regs r ne).trans (keep r ne), ?_, out.rip, out.live,
      out.gs, out.fs⟩
    · rw [List.map_cons, List.cons_append, run_one op start live, one]
      exact path
    · rw [out.rsp]
      congr 2
      simp only [List.length_cons, List.map_cons]
      omega
    · rw [out.mem, mem]
      rfl

structure Popped (a : _root_.X86.Cpu) (rs : List GPR) (pc : Nat) (b : _root_.X86.Cpu) : Prop where
  rsp : b.regs.get .rsp = a.regs.get .rsp + BitVec.ofNat 64 (8 * rs.length)
  loaded : ∀ j (h : j < rs.length),
    b.regs.get rs[j] = a.mem.readSize .q (a.regs.get .rsp + BitVec.ofNat 64 (8 * j))
  kept : ∀ r, r ≠ GPR.rsp → r ∉ rs → b.regs.get r = a.regs.get r
  mem : b.mem = a.mem
  rip : b.rip.toNat = pc
  live : b.stopped = false
  gs : b.gsBase = a.gsBase
  fs : b.fsBase = a.fsBase

theorem pops (xs : List (Binary.Slice × GPR)) (tail : List Binary.Slice)
    (dec : ∀ x ∈ xs, opAt x.1 = some (.pop .q (.reg x.2)))
    (nodup : (xs.map Prod.snd).Nodup) (stack : GPR.rsp ∉ xs.map Prod.snd)
    {pc : Nat} (straight : Straight pc (xs.map Prod.fst))
    (a : _root_.X86.Cpu) (live : a.stopped = false) (at_ : a.rip.toNat = pc) :
    ∃ b, run (xs.map Prod.fst ++ tail) a = run tail b ∧
      Popped a (xs.map Prod.snd) (stop pc (xs.map Prod.fst)) b := by
  induction xs generalizing pc a with
  | nil =>
    exact ⟨a, rfl, by simp, by simp, fun _ _ _ => rfl, rfl, at_, live, rfl, rfl⟩
  | cons x xs ih =>
    have op := dec x (.head _)
    obtain ⟨here, fits, later⟩ := straight
    have start : a.rip.toNat = x.1.pc := at_.trans here.symm
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [List.map_cons, List.mem_cons, not_or] at stack
    let sp := a.regs.get .rsp
    let b : _root_.X86.Cpu :=
      { a with regs := (a.regs.set .rsp (sp + 8)).set x.2 (a.mem.readSize .q sp)
               rip := a.rip + BitVec.ofNat 64 x.1.bytes.length }
    have one : _root_.X86.step ⟨.pop .q (.reg x.2), x.1.bytes.length⟩ a = b := by
      simp only [_root_.X86.step, live, (opAt_decode op).2, Bool.false_eq_true, ↓reduceIte, b,
        _root_.X86.Cpu.popValue, _root_.X86.Cpu.writeOperand, _root_.X86.Cpu.setReg,
        _root_.X86.Cpu.setRip, _root_.X86.Cpu.readMem, sp]
      rfl
    have top : b.regs.get .rsp = sp + 8 := by
      change ((a.regs.set .rsp (sp + 8)).set x.2 _).get .rsp = _
      rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm stack.1), X86.Regs.get_set_same]
    have keep : ∀ r, r ≠ GPR.rsp → r ≠ x.2 → b.regs.get r = a.regs.get r := fun r ne other => by
      change ((a.regs.set .rsp (sp + 8)).set x.2 _).get r = _
      rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm other), X86.Regs.get_set_ne _ _ _ _ (Ne.symm ne)]
    obtain ⟨c, path, out⟩ := ih (fun y hy => dec y (.tail _ hy)) nodup.2 stack.2 later b live
      (next_pc at_ fits)
    have step8 : ∀ j, sp + 8 + BitVec.ofNat 64 (8 * j) = sp + BitVec.ofNat 64 (8 * (j + 1)) := by
      intro j
      rw [BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_comm 8]
      rfl
    refine ⟨c, ?_, ?_, ?_, ?_, out.mem, out.rip, out.live, out.gs, out.fs⟩
    · rw [List.map_cons, List.cons_append, run_one op start live, one]
      exact path
    · rw [out.rsp, top, List.map_cons, List.length_cons, step8]
    · intro j h
      cases j with
      | zero =>
        simp only [List.map_cons, List.getElem_cons_zero, Nat.mul_zero, BitVec.add_zero]
        rw [out.kept x.2 (Ne.symm stack.1) nodup.1]
        change ((a.regs.set .rsp (sp + 8)).set x.2 _).get x.2 = _
        exact X86.Regs.get_set_same ..
      | succ j =>
        have lt : j < (xs.map Prod.snd).length := by simpa using h
        simp only [List.map_cons, List.getElem_cons_succ]
        rw [out.loaded j lt, top, step8]
    · intro r ne out'
      rw [List.map_cons, List.mem_cons, not_or] at out'
      exact (out.kept r ne out'.2).trans (keep r ne out'.1)

end Solver.EndToEnd.UserSegment
