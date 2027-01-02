import Solver.Certificate.LinkedFlow
import Solver.EndToEnd.LinkedRange

/-! A direct CALL, a scalar callee and its RET, followed by the first
instruction at the resumed address. The callee may branch and jump, but only
to higher addresses inside its symbol, so every run through it ends. Every
instruction fetch spans canonical addresses. The bytes come from one
executable segment of the ELF file and the callee is bound to its symbol. The
callee may not write memory or RSP, so RET consumes the word that CALL pushed.
The statement is about the sequential linked machine: no interrupts, faults or
other CPUs. -/
namespace Solver.EndToEnd.LinkedRoundTrip
open Solver.Core Solver.Machine.Image Solver.Binary.Artifact
open Solver.Certificate.LinkedFlow X86

structure Site where
  pc : Nat
  call : List UInt8
  callee : LinkedExit.Entry
  /-- Proposed callee instructions with their addresses, in any order. -/
  body : List (Nat × List UInt8)
  resume : List UInt8

def Site.next (x : Site) : Nat := x.pc + x.call.length

def bodyRows (body : List (Nat × List UInt8)) : Code :=
  body.map fun r => ((r.1, true), r.2)

/-- The instructions to issue, and the resumed window, which is only fetched. -/
def Site.code (x : Site) : Code :=
  ((x.pc, false), x.call) :: (bodyRows x.body ++ [((x.next, false), x.resume)])

/-- Segment overrides are outside the scalar fragment. -/
def plain (bs : List UInt8) : Bool :=
  match bs with
  | 0x64 :: _ | 0x65 :: _ => false
  | _ => true

/-- A canonical callee instruction at a higher address. -/
def forward (g : Code) (pc : Nat) (target : Val) : Bool :=
  canonical target && decide (pc < target.toNat) && atKey g target true

/-- One callee instruction inside `[lo, hi)`. Each successor is another callee
instruction at a higher address. -/
def checkInner (g : Code) (lo hi pc : Nat) (bs : List UInt8) : Bool :=
  plain bs && span pc bs.length &&
  decide (lo ≤ pc ∧ 0 < bs.length ∧ pc + bs.length ≤ hi ∧ pc + bs.length < 2^64) &&
    match decode bs with
    | some (.plain d i) =>
      i.valid && decide (d ≠ .rsp) && atKey g (BitVec.ofNat 64 (pc + bs.length)) true
    | some (.branch _ k) =>
      forward g pc (BitVec.ofNat 64 (pc + bs.length) + k) &&
        atKey g (BitVec.ofNat 64 (pc + bs.length)) true
    | some (.jump k) => forward g pc (BitVec.ofNat 64 (pc + bs.length) + k)
    | some .ret => true
    | _ => false

def Site.check (x : Site) : Bool :=
  x.code.lookup (x.pc, false) == some x.call && decide (x.next < 2^64) &&
  canonical (BitVec.ofNat 64 x.next) &&
  span x.pc x.call.length && span x.next x.resume.length &&
  (match decode x.call with
    | some (.call k) =>
      canonical (BitVec.ofNat 64 x.next + k) &&
        (BitVec.ofNat 64 x.next + k).toNat == x.callee.base
    | _ => false) &&
  atKey x.code (BitVec.ofNat 64 x.callee.base) true &&
  x.body.all (fun r =>
    checkInner x.code x.callee.base (x.callee.base + x.callee.size) r.1 r.2) &&
  (Solver.Binary.decode x.resume).isSome

private theorem cpu_retire (s : State) (b : Cpu) (k : Option Bool) :
    cpu (retire s b k) = b := by simp [cpu, retire]

private theorem context_retire (s : State) (b : Cpu) (k : Option Bool) :
    context (retire s b k) = k := by simp [context, retire]

private theorem row {g : Code} {key : Nat × Bool} {bs : List UInt8}
    (found : g.lookup key = some bs) : (key, bs) ∈ g := by
  obtain ⟨xs, ys, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  simp

private theorem issued {g : Code} {s : State} {nested : Bool} {pc : Nat}
    {bs : List UInt8} {i : Solver.Certificate.LinkedFlow.Action}
    (bound : Bound g s.memory) (ctx : context s = some nested)
    (live : (cpu s).stopped = false) (rip : (cpu s).rip.toNat = pc)
    (found : g.lookup (pc, nested) = some bs) (dec : decode bs = some i) :
    (machine g).step s .tau
      (retire s (X86.step ⟨i.op, bs.length⟩ (cpu s)) (i.resume nested)) := by
  have bytes : fetch s.memory pc bs.length = bs := bound _ (row found)
  exact ⟨rfl, by simp [issue, ctx, live, guard, rip, found, bytes, dec]⟩

/-- RET restores the saved RIP and releases its slot. -/
structure Popped (next : Val) (s t : State) : Prop where
  context : Solver.Certificate.LinkedFlow.context t = some false
  live : (cpu t).stopped = false
  rip : (cpu t).rip = next
  stack : (cpu t).regs.get .rsp = (cpu s).regs.get .rsp + 8
  mem : (cpu t).mem = (cpu s).mem
  text : t.memory = s.memory

/-- Every callee instruction that can be issued passed `checkInner`. -/
def Closed (g : Code) (lo hi : Nat) : Prop :=
  ∀ pc bs, g.lookup (pc, true) = some bs → checkInner g lo hi pc bs = true

/-- From any checked callee instruction the run reaches RET and returns. Each
step moves to a higher address, which bounds the number of steps. -/
theorem walk {g : Code} {next : Val} {lo hi : Nat} (canon : canonical next = true)
    (closed : Closed g lo hi) :
    ∀ (fuel : Nat) (s : State), hi - (cpu s).rip.toNat ≤ fuel →
      atKey g (cpu s).rip true = true → Bound g s.memory → context s = some true →
      (cpu s).stopped = false → saved (cpu s) = next →
      ∃ n t, n ≤ fuel ∧ Steps (machine g) s (List.replicate n .tau) t ∧ Popped next s t := by
  intro fuel
  induction fuel with
  | zero =>
    intro s left here _ _ _ _
    obtain ⟨bs, found⟩ := Option.isSome_iff_exists.mp here
    have ok := closed _ _ found
    simp only [checkInner, Bool.and_eq_true, decide_eq_true_eq] at ok
    omega
  | succ fuel ih =>
    intro s left here bound ctx live word
    obtain ⟨bs, found⟩ := Option.isSome_iff_exists.mp here
    have ok := closed _ _ found
    simp only [checkInner, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨_, range⟩, ok⟩ := ok
    obtain ⟨_, long, inside, small⟩ := range
    have at' : ((cpu s).rip + BitVec.ofNat 64 bs.length) =
        BitVec.ofNat 64 ((cpu s).rip.toNat + bs.length) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have above : (BitVec.ofNat 64 ((cpu s).rip.toNat + bs.length)).toNat =
        (cpu s).rip.toNat + bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    cases dec : decode bs with
    | none => simp [dec] at ok
    | some i =>
      rw [dec] at ok
      have step := issued bound ctx live rfl found dec
      have legal := legal_decode dec
      -- A step that keeps memory and RSP and moves forward reaches RET by induction.
      have onward : ∀ b : Cpu, X86.step ⟨i.op, bs.length⟩ (cpu s) = b →
          i.resume true = some true → b.mem = (cpu s).mem →
          b.regs.get .rsp = (cpu s).regs.get .rsp → b.stopped = false →
          (cpu s).rip.toNat < b.rip.toNat → atKey g b.rip true = true →
          ∃ n t, n ≤ fuel + 1 ∧ Steps (machine g) s (List.replicate n .tau) t ∧
            Popped next s t := by
        intro b after stay mem sp alive higher there
        rw [after, stay] at step
        let u := retire s b (some true)
        have kept : saved (cpu u) = next := by
          simpa only [u, cpu_retire, saved, Cpu.readMem, sp, mem] using word
        obtain ⟨n, t, short, path, done⟩ := ih u
          (by simp only [u, cpu_retire]; omega) (by simpa only [u, cpu_retire] using there)
          bound (context_retire ..) (by simpa only [u, cpu_retire] using alive) kept
        refine ⟨n + 1, t, by omega, .step step path,
          done.context, done.live, done.rip, ?_, ?_, done.text⟩
        · rw [done.stack]
          simp only [u, cpu_retire, sp]
        · rw [done.mem]
          simp only [u, cpu_retire, mem]
      cases i <;> try contradiction
      case plain d op =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨valid, safe⟩, there⟩ := ok
        obtain ⟨mem, rip, alive, sp⟩ :=
          scalar_frame d op bs.length (cpu s) live legal valid
        refine onward _ rfl rfl mem (sp safe) alive ?_ ?_
        · rw [show (Action.plain d op).op = op.op d from rfl, rip, at', above]
          omega
        · rw [show (Action.plain d op).op = op.op d from rfl, rip, at']
          exact there
      case branch c k =>
        simp only [forward, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨⟨target, higher⟩, there⟩, skip⟩ := ok
        change (Op.jcc c k).lockIllegal = false at legal
        cases taken : c.eval (cpu s).flags
        · refine onward ((cpu s).setRip ((cpu s).rip + BitVec.ofNat 64 bs.length))
            (by simp [Action.op, X86.step, live, taken]) rfl rfl rfl live ?_ ?_
          · simp only [Cpu.setRip, at', above]
            omega
          · simpa only [Cpu.setRip, at'] using skip
        · refine onward ((cpu s).setRip (BitVec.ofNat 64 ((cpu s).rip.toNat + bs.length) + k))
            (by simp [Action.op, X86.step, live, taken, at', Cpu.setRipChecked, Cpu.setRip, target])
            rfl rfl rfl live higher there
      case jump k =>
        simp only [forward, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨target, higher⟩, there⟩ := ok
        exact onward ((cpu s).setRip (BitVec.ofNat 64 ((cpu s).rip.toNat + bs.length) + k))
          (by simp_all [Action.op, X86.step, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip])
          rfl rfl rfl live higher there
      case ret =>
        unfold saved at word
        refine ⟨1, _, by omega, .step step (.refl _), ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
          simp [cpu_retire, context_retire, Solver.Certificate.LinkedFlow.Action.op,
            Solver.Certificate.LinkedFlow.Action.resume, X86.step, live, word, canon,
            Cpu.setReg] <;> exact live

/-- The state at the resumed address. -/
structure Returned (x : Site) (s t : State) : Prop where
  context : Solver.Certificate.LinkedFlow.context t = some false
  live : (cpu t).stopped = false
  rip : (cpu t).rip.toNat = x.next
  stack : (cpu t).regs.get .rsp = (cpu s).regs.get .rsp
  /-- The only data write of the whole trip is CALL's push. -/
  mem : (cpu t).mem = ((cpu s).push .q (BitVec.ofNat 64 x.next)).mem
  /-- The pushed word is still in its slot. -/
  word : (cpu t).readMem .q ((cpu s).regs.get .rsp - 8) = BitVec.ofNat 64 x.next
  text : t.memory = s.memory
  resumed : fetch t.memory (cpu t).rip.toNat x.resume.length = x.resume
  decoded : (Solver.Binary.decode x.resume).isSome = true

private theorem deterministic {g : Code} {s t u : State} {tr : Trace}
    (a : Steps (machine g) s tr t) (b : Steps (machine g) s tr u) : t = u := by
  induction a with
  | refl => cases b; rfl
  | step first _ ih =>
    cases b with
    | step other rest =>
      obtain ⟨_, e₁⟩ := first
      obtain ⟨_, e₂⟩ := other
      cases Option.some.inj (e₁.symm.trans e₂)
      exact ih rest

/-- Some run of the call, a forward path through the callee and its RET ends
at the continuation. The machine is deterministic, so every run of that length
ends in the same state. -/
def RoundTrip (x : Site) : Prop :=
  ∀ s : State, context s = some false → (cpu s).stopped = false →
    (cpu s).rip.toNat = x.pc → Bound x.code s.memory →
    ∃ n t, n ≤ x.callee.size + 1 ∧
      Steps (machine x.code) s (List.replicate n .tau) t ∧ Returned x s t ∧
      ∀ u, Steps (machine x.code) s (List.replicate n .tau) u → u = t

private theorem closed {x : Site} {lo hi : Nat}
    (all : x.body.all (fun r => checkInner x.code lo hi r.1 r.2) = true) :
    Closed x.code lo hi := by
  intro pc bs found
  have member := row found
  simp only [Site.code, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    Prod.mk.injEq] at member
  rcases member with ⟨key, _⟩ | member | ⟨⟨_, no⟩, _⟩
  · simp at key
  · obtain ⟨r, inside, same⟩ := List.mem_map.mp member
    simp only [Prod.mk.injEq] at same
    obtain ⟨⟨rfl, _⟩, rfl⟩ := same
    exact List.all_eq_true.mp all r inside
  · cases no

theorem roundTrip {x : Site} (ok : x.check = true) : RoundTrip x := by
  intro s ctx live rip bound
  simp only [Site.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨found, small⟩, canon⟩, _⟩, _⟩, call⟩, entry⟩, body⟩, resume⟩ := ok
  cases dec : decode x.call with
  | none => simp [dec] at call
  | some i =>
    rw [dec] at call
    cases i <;> try contradiction
    case call k =>
      simp only [Bool.and_eq_true, beq_iff_eq] at call
      obtain ⟨there, target⟩ := call
      have step := issued bound ctx live rip found dec
      have next : (cpu s).rip + BitVec.ofNat 64 x.call.length = BitVec.ofNat 64 x.next := by
        apply BitVec.eq_of_toNat_eq
        have len : x.call.length < 2^64 := by unfold Site.next at small; omega
        rw [BitVec.toNat_add, rip, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt len]
        rfl
      let u := retire s (X86.step ⟨.call (.rel k), x.call.length⟩ (cpu s)) (some true)
      have entered : cpu u = { ((cpu s).push .q (BitVec.ofNat 64 x.next)) with
          rip := BitVec.ofNat 64 x.next + k } := by
        simp only [u, cpu_retire, X86.step, live, Bool.false_eq_true, ite_false]
        simp [Op.lockIllegal, next, there, Cpu.setRip]
      have word : saved (cpu u) = BitVec.ofNat 64 x.next := by
        simp [entered, saved, Cpu.push, Cpu.readMem, Cpu.writeMem, Cpu.setReg,
          Value.writeView, Solver.Machine.Arch.X86.readBack]
      have sp : (cpu u).regs.get .rsp = (cpu s).regs.get .rsp - 8 := by
        simp [entered, Cpu.push, Cpu.writeMem, Cpu.setReg, Value.writeView]
      have kept : (cpu u).mem = ((cpu s).push .q (BitVec.ofNat 64 x.next)).mem := by
        rw [entered]
      have start : (cpu u).rip = BitVec.ofNat 64 x.callee.base := by
        rw [entered]
        apply BitVec.eq_of_toNat_eq
        have low : x.callee.base < 2^64 := by
          rw [← target]; exact (BitVec.ofNat 64 x.next + k).isLt
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt low] using target
      obtain ⟨n, t, short, path, done⟩ := walk canon (closed body)
        x.callee.size u
        (by
          rw [start, BitVec.toNat_ofNat]
          have low : x.callee.base < 2^64 := by
            rw [← target]; exact (BitVec.ofNat 64 x.next + k).isLt
          rw [Nat.mod_eq_of_lt low]
          omega)
        (by rw [start]; exact entry) bound (context_retire ..)
        (by rw [entered]; exact live) word
      have whole : Steps (machine x.code) s (List.replicate (n + 1) .tau) t :=
        .step step path
      have resumeRow : ((x.next, false), x.resume) ∈ x.code :=
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      have at' : (cpu t).rip.toNat = x.next := by
        rw [done.rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      have data : (cpu t).mem = ((cpu s).push .q (BitVec.ofNat 64 x.next)).mem :=
        done.mem.trans kept
      have text : t.memory = s.memory := done.text
      refine ⟨n + 1, t, by omega, whole,
        ⟨done.context, done.live, at', ?_, data, ?_, text, ?_, resume⟩,
        fun v other => deterministic other whole⟩
      · rw [done.stack, sp, BitVec.sub_add_cancel]
      · have := word
        unfold saved Cpu.readMem at this
        rw [sp, kept] at this
        unfold Cpu.readMem
        rw [data]
        exact this
      · rw [at', text]
        exact bound _ resumeRow

/-- Every row is file-backed in one executable segment. -/
def backed (f : File) (r : Mapping) (g : Code) : Bool :=
  g.all fun ((pc, _), bs) =>
    decide (r.base ≤ pc ∧ pc + bs.length ≤ r.base + r.len) &&
      f.slice (r.off + (pc - r.base)) bs.length == bs

def inspect (f : File) (r : Mapping) (x : Site) : Bool :=
  x.callee.valid f && backed f r x.code && x.check

def Receipt (f : File) (img : Image) (x : Site) : Prop :=
  parse f.bytes false = some img ∧ x.callee.valid f = true ∧
  RoundTrip x ∧ ∀ prior, Bound x.code (load img prior)

theorem replay {f : File} {img : Image} {r : Mapping} {x : Site}
    (parsed : parse f.bytes false = some img)
    (valid : r.ok f) (mem : r.segment f true ∈ img.segments)
    (ok : inspect f r x = true) : Receipt f img x := by
  simp only [inspect, Bool.and_eq_true] at ok
  obtain ⟨⟨symbol, bytes⟩, checked⟩ := ok
  refine ⟨parsed, symbol, roundTrip checked, fun prior => ?_⟩
  intro y hy
  have one := List.all_eq_true.mp bytes y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at one
  obtain ⟨⟨lo, hi⟩, same⟩ := one
  exact (fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans same

end Solver.EndToEnd.LinkedRoundTrip
