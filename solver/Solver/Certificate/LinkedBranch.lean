import Solver.Certificate.LinkedStack
import Solver.Certificate.LinkedValue

/-! Exact first conditional transfer, or first direct call with a constant
integer argument. Track the stack window across every instruction up to
and including the transfer. No assumption about either successor. -/
namespace Solver.Certificate.LinkedBranch
open Solver.Core Solver.Certificate.LinkedValue X86
open LinkedStack (Action Ctx preserves allowed targets update intact)

inductive Result where
  | branch (taken fallthrough : Nat)
  | call (destination resume argument : Nat)
  deriving DecidableEq, Repr

def Result.post (r : Result) (a : Cpu) : Prop :=
  a.stopped = false ∧ match r with
  | .branch dst next => a.rip.toNat = dst ∨ a.rip.toNat = next
  | .call dst next arg => a.rip.toNat = dst ∧ (a.regs.get .rdi).toNat = arg ∧
      (LinkedFlow.saved a).toNat = next

def arg (a : Cpu) (x : Option Val) : Prop := ∀ v, x = some v → a.regs.get .rdi = v

def track (x : Option Val) : Action → Option Val
  | .simple d i => if d = .rdi then
      match i with
      | .mov .d false (.imm v) => some (Value.trunc .d v)
      | _ => none
    else x
  | .pop _ => none
  | _ => x

def linear : Action → Bool
  | .simple .. | .adjust .. | .store .. | .push .. | .pop .. => true
  | _ => false

def finish (nr : Val) (x : Option Val) : Action → Option Result
  | .branch _ k => some (.branch (nr+k).toNat nr.toNat)
  | .call k => x.map fun v => .call (nr+k).toNat nr.toNat v.toNat
  | _ => none

def check (peak : Nat) (pc : Val) (off : Val) (x : Option Val) : Chunks → Option Result
  | [] => none
  | bs :: rest => do
    let .user u ← Solver.Binary.decode bs | none
    let i ← LinkedStack.classify u.op
    let nr := pc + BitVec.ofNat 64 bs.length
    guard (pc.toNat + bs.length < 2^64)
    guard (u = ⟨i.op, bs.length⟩ ∧ i.op.lockIllegal = false ∧
      allowed peak false (off, []) nr i = true)
    if rest.isEmpty then finish nr x i else
      guard (linear i)
      let c ← update (off, []) nr i
      check peak nr c.1 (track x i) rest

private def exits (c : Ctx) (nr : Val) (i : Action) : LinkedStack.Graph :=
  (targets c nr i).map (fun k => (k, []))

private theorem atExit {c : Ctx} {nr : Val} {i : Action} {k : LinkedStack.Key} :
    ((exits c nr i).lookup k).isSome = true ↔ k ∈ targets c nr i := by
  rcases k with ⟨pc, off, slots⟩
  simp [exits]
  constructor
  · rintro ⟨_, _, _, _, mem, ⟨rfl, rfl, rfl⟩, _⟩
    exact mem
  · exact fun mem => ⟨[], pc, off, slots, mem, ⟨rfl, rfl, rfl⟩, rfl⟩

private theorem advance {base off : Val} {peak : Nat} (a : Cpu) (i : Action) (n : Nat)
    (live : a.stopped = false) (sp : a.regs.get .rsp = base + off)
    (legal : i.op.lockIllegal = false)
    (permit : allowed peak false (off, []) (a.rip + BitVec.ofNat 64 n) i = true) :
    let nr := a.rip + BitVec.ofNat 64 n
    let b := X86.step ⟨i.op, n⟩ a
    preserves base peak a.mem b.mem ∧
      LinkedStack.ready (exits (off, []) nr i) base b (update (off, []) nr i) := by
  have run : i ≠ .syscall := by intro h; subst i; contradiction
  exact LinkedStack.advanceFrom a i n live sp (by simp [intact]) run legal permit
    (List.all_eq_true.mpr fun _ hit => atExit.mpr hit)

set_option maxHeartbeats 1500000 in
private theorem track_step {a : Cpu} {i : Action} {n peak off x}
    (live : a.stopped = false) (h : arg a x)
    (legal : i.op.lockIllegal = false)
    (permit : allowed peak false (off, []) (a.rip + BitVec.ofNat 64 n) i = true)
    (plain : linear i = true) :
    arg (X86.step ⟨i.op, n⟩ a) (track x i) := by
  intro v hv
  cases i <;> simp only [linear, Bool.false_eq_true] at plain
  case simple d s =>
    by_cases eq : d = .rdi
    · subst d
      simp only [track, ↓reduceIte] at hv
      split at hv <;> try contradiction
      cases hv
      simp [Action.op, LinkedFlow.Scalar.op, X86.step, live, Cpu.setReg, Cpu.writeOperand,
        Cpu.setRip, Cpu.readOperand, Value.writeView, Value.trunc, wellFormed2, Operand.isMem,
        BitVec.and_assoc]
    · simp only [track, eq, ↓reduceIte] at hv
      have keep := (LinkedFlow.scalar_frame d s n a live legal
        (Bool.and_eq_true_iff.mp permit).1 .rdi).2.2.2 eq
      exact keep.trans (h v hv)
  case pop => contradiction
  case adjust sub k => cases sub <;> simp only [Action.op, X86.step, live, Bool.false_eq_true,
      ↓reduceIte] <;> exact h v hv
  case push => simp only [Action.op] at legal; simp only [Action.op, X86.step, live, legal,
      Bool.false_eq_true, ite_false]; exact h v hv
  case store z k src =>
    have form : wellFormed2 (.mem {base := some .rsp, disp := k}) src = true :=
      (Bool.and_eq_true_iff.mp permit).1
    simp only [Action.op] at legal
    simp only [Action.op, X86.step, live, legal, form, Bool.not_true, Bool.false_eq_true, ite_false]
    exact h v hv

private theorem straight {base off : Val} {a : Cpu} {i : Action} {n peak x c}
    (live : a.stopped = false) (sp : a.regs.get .rsp = base + off) (h : arg a x)
    (legal : i.op.lockIllegal = false)
    (permit : allowed peak false (off, []) (a.rip + BitVec.ofNat 64 n) i = true)
    (plain : linear i = true) (upd : update (off, []) (a.rip + BitVec.ofNat 64 n) i = some c) :
    let b := X86.step ⟨i.op, n⟩ a
    b.stopped = false ∧ b.rip = a.rip + BitVec.ofNat 64 n ∧
      b.regs.get .rsp = base + c.1 ∧ arg b (track x i) := by
  have after := (advance a i n live sp legal permit).2
  rw [upd] at after
  refine ⟨after.1, ?_, after.2.2.1, track_step live h legal permit plain⟩
  have only := atExit.mp after.2.1
  simp only [targets, upd] at only
  apply BitVec.eq_of_toNat_eq
  cases i <;> simp [linear] at plain <;> simpa using only

set_option maxHeartbeats 1500000 in
private theorem last {base off : Val} {a : Cpu} {i : Action} {n peak x r}
    (live : a.stopped = false) (sp : a.regs.get .rsp = base + off) (h : arg a x)
    (legal : i.op.lockIllegal = false)
    (permit : allowed peak false (off, []) (a.rip + BitVec.ofNat 64 n) i = true)
    (result : finish (a.rip + BitVec.ofNat 64 n) x i = some r) :
    r.post (X86.step ⟨i.op, n⟩ a) := by
  have after := (advance a i n live sp legal permit).2
  cases i <;> simp only [finish, reduceCtorEq, Option.some.injEq] at result
  case branch =>
    subst r
    refine ⟨after.1, ?_⟩
    simpa [targets, update] using atExit.mp after.2.1
  case call k =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp result
    refine ⟨after.1, ?_, ?_, ?_⟩
    · simpa [targets, update] using atExit.mp after.2.1
    · have canon := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp permit).1).1
      simp only [Action.op, X86.step, live, canon, ↓reduceIte]
      exact congrArg BitVec.toNat (h v hv)
    · unfold LinkedFlow.saved Cpu.readMem
      rw [after.2.2.1]
      have saved := after.2.2.2 (off - 8, a.rip + BitVec.ofNat 64 n) (by simp)
      exact congrArg BitVec.toNat saved

def safe (base : Val) (peak : Nat) (s t : System) : Prop :=
  t.memory = s.memory ∧ preserves base peak (arch s).isa.mem (arch t).isa.mem

inductive Run (base : Val) (peak : Nat) : System → Nat → System → Prop
  | done {s} : widths s = [] → Run base peak s 0 s
  | next {s t z n} : issue s = some (.tau, t) → safe base peak s t →
      Run base peak t n z → Run base peak s (n+1) z

set_option maxHeartbeats 1500000 in
theorem execute {s : System} {base off peak x xs r}
    (ok : check peak (arch s).isa.rip off x xs = some r)
    (bound : Covers (bytes s) (arch s).isa.rip.toNat xs)
    (lens : widths s = xs.map List.length)
    (live : (arch s).isa.stopped = false) (sp : (arch s).isa.regs.get .rsp = base + off)
    (value : arg (arch s).isa x) :
    ∃ z, Run base peak s xs.length z ∧ r.post (arch z).isa := by
  induction xs generalizing s off x with
  | nil => contradiction
  | cons bs rest ih =>
    obtain ⟨code, more⟩ := bound
    have fetched := Option.some.inj code
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at ok
    obtain ⟨op, dec, ok⟩ := ok
    cases op with
    | trap => contradiction
    | user u =>
      simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨i, _, _, size, _, permit, ok⟩ := ok
      split at size <;> try contradiction
      rename_i fits
      split at permit <;> try contradiction
      rename_i allowed
      obtain ⟨rfl, legal, permit⟩ := allowed
      let a := arch s
      let b := X86.step ⟨i.op, bs.length⟩ a.isa
      let t := put s (Solver.Machine.Arch.X86.retire a b) (rest.map List.length)
      have after : (arch t).isa = b := by simp [arch, t, put]; rfl
      have edge : issue s = some (.tau, t) := by
        simp [issue, lens, live, fetched, dec, guard, Solver.Binary.effect, t, a, b]
      have frame : safe base peak s t := ⟨rfl, after.symm ▸ (advance _ i _ live sp legal permit).1⟩
      have lens' : widths t = rest.map List.length := by simp [widths, t, put]
      cases rest with
      | nil =>
        refine ⟨t, .next edge frame (.done lens'), ?_⟩
        rw [after]
        exact last live sp value legal permit ok
      | cons hd tail =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at ok
        obtain ⟨_, plain, c, upd, next⟩ := ok
        split at plain <;> try contradiction
        rename_i linear
        obtain ⟨alive, rip, stack, arg'⟩ := straight live sp value legal permit linear upd
        have pc : (arch t).isa.rip = (arch s).isa.rip + BitVec.ofNat 64 bs.length := by
          rw [after]; exact rip
        rw [← pc] at next
        have cover : Covers (bytes t) (arch t).isa.rip.toNat (hd :: tail) := by
          rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length < 2^64 by omega),
            Nat.mod_eq_of_lt fits]
          exact more
        obtain ⟨z, run, post⟩ := ih next cover lens' (after.symm ▸ alive) (after.symm ▸ stack)
          (after.symm ▸ arg')
        exact ⟨z, .next edge frame run, post⟩

theorem Run.steps {s z n base peak} (h : Run base peak s n z) :
    Steps machine s (List.replicate n .tau) z := by
  induction h with
  | done => exact .refl _
  | next edge _ _ ih => rw [List.replicate_succ]; exact .step edge ih

def contract (base : Val) (peak : Nat) (r : Result) (s : System) : Contract port where
  pre t := t = s
  post t := safe base peak s t ∧ (widths t = [] → r.post (arch t).isa)
  rely _ _ := True
  guarantee := safe base peak
  traceSafe _ := True

theorem Run.satisfies {s z n base peak} {r : Result} (h : Run base peak s n z)
    (post : r.post (arch z).isa) : ContractSatisfied machine s (contract base peak r s) := by
  have progress : ∀ t, Reachable machine s t → safe base peak s t ∧ ∃ k, Run base peak t k z := by
    apply Reachable.invariant_induction
    · exact ⟨⟨rfl, fun _ _ => rfl⟩, n, h⟩
    · rintro t l u ⟨⟨text, data⟩, k, run⟩ edge
      change issue t = some (l, u) at edge
      cases run with
      | done stop => simp [issue, stop] at edge
      | next step frame tail =>
        cases Option.some.inj (step.symm.trans edge)
        exact ⟨⟨frame.1.trans text, fun q hq => (frame.2 q hq).trans (data q hq)⟩, _, tail⟩
  refine ⟨rfl, ?_, ?_, fun _ _ _ => trivial⟩
  · intro t l u reach edge
    change issue t = some (l, u) at edge
    obtain ⟨_, k, run⟩ := progress t reach
    cases run with
    | done stop => simp [issue, stop] at edge
    | next step frame _ => cases Option.some.inj (step.symm.trans edge); exact frame
  · intro t reach
    obtain ⟨safe, k, run⟩ := progress t reach
    refine ⟨safe, fun stop => ?_⟩
    cases run with
    | done => exact post
    | next step => simp [issue, stop] at step

open Solver.Machine.Image Solver.Machine.Relocation

def Verified (addr bias : Nat) (xs : Chunks) (peak : Nat) (r : Result) : Prop :=
  ∀ file l, LinkedImage.layout file bias = some l →
    LinkedImage.valid l (fun _ => 0) = true → Covers (LinkedImage.project l) (addr + bias) xs →
    ∀ (values : Nat → Val) (s : System), (arch s).isa.stopped = false →
    (arch s).isa.rip.toNat = addr + bias →
    let t := put { s with memory := load (patch l.img (l.fixes values)) s.memory }
      (arch s) (xs.map List.length)
    ContractSatisfied machine t (contract ((arch s).isa.regs.get .rsp) peak r t) ∧
      ∃ z, Steps machine t (List.replicate xs.length .tau) z ∧ r.post (arch z).isa

theorem verified {addr bias peak : Nat} {xs : Chunks} {r : Result}
    (ok : check peak (BitVec.ofNat 64 (addr + bias)) 0 none xs = some r) :
    Verified addr bias xs peak r := by
  intro file l _ valid span values s live rip t
  have eq : arch t = arch s := by simp [arch, t, put]; rfl
  rw [← eq] at live rip
  rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq] at ok
  have cover : Covers (bytes t) (arch t).isa.rip.toNat xs := by
    rw [rip]
    exact loaded s values valid span
  obtain ⟨z, run, post⟩ := execute (base := (arch s).isa.regs.get .rsp) ok cover
    (by simp [t, widths, put]) live (by simp [eq]) (by simp [arg])
  exact ⟨run.satisfies post, z, run.steps, post⟩

/-- Use proposed lengths only. Recheck the entire sequence with the
computed stack window before emitting either kind of observation. -/
def discover (l : LinkedImage.Layout) (width : Nat → Nat) (start extent : Nat) :
    Option (Nat × Result × Chunks) := do
  let mut pc := start
  let mut off : Val := 0
  let mut peak := 0
  let mut chunks := #[]
  for _ in [:extent] do
    let n := width pc
    guard (0 < n && n ≤ 15 && pc+n ≤ start+extent)
    let bs ← LinkedImage.project l pc n
    chunks := chunks.push bs
    let i ← LinkedStack.decode bs
    if let .store _ k _ := i then peak := max peak (-(off+k)).toNat
    let c ← update (off, []) (BitVec.ofNat 64 (pc+n)) i
    off := c.1
    peak := max peak (-off).toNat
    guard (peak < 2^63)
    if !linear i then
      let xs := chunks.toList
      return (peak, ← check peak (BitVec.ofNat 64 start) 0 none xs, xs)
    pc := pc + n
  none

end Solver.Certificate.LinkedBranch
