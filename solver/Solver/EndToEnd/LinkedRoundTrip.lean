import Solver.Certificate.LinkedFlow
import Solver.EndToEnd.LinkedRange

/-! A direct CALL, a straight-line scalar callee and its RET, followed by the
first instruction at the resumed address. Every instruction fetch
spans canonical addresses. The bytes come from one executable segment of the
ELF file and the callee is bound to its symbol. The callee may not write
memory or RSP, so RET consumes the word that CALL pushed. The statement is
about the sequential linked machine: no interrupts, faults or other CPUs. -/
namespace Solver.EndToEnd.LinkedRoundTrip
open Solver.Core Solver.Machine.Image Solver.Binary.Artifact
open Solver.Certificate.LinkedFlow X86

structure Site where
  pc : Nat
  call : List UInt8
  callee : LinkedExit.Entry
  body : List (List UInt8)
  resume : List UInt8

def Site.next (x : Site) : Nat := x.pc + x.call.length

def bodyRows (pc : Nat) : List (List UInt8) → Code
  | [] => []
  | bs :: rest => ((pc, true), bs) :: bodyRows (pc + bs.length) rest

/-- The instructions to issue, and the resumed window, which is only fetched. -/
def Site.code (x : Site) : Code :=
  ((x.pc, false), x.call) ::
    (bodyRows x.callee.base x.body ++ [((x.next, false), x.resume)])

/-- Segment overrides are outside the scalar fragment. -/
def plain (bs : List UInt8) : Bool :=
  match bs with
  | 0x64 :: _ | 0x65 :: _ => false
  | _ => true

def checkBody (g : Code) : Nat → List (List UInt8) → Bool
  | _, [] => false
  | pc, bs :: rest =>
    g.lookup (pc, true) == some bs && plain bs && span pc bs.length &&
      match decode bs with
      | some (.plain d i) =>
        i.valid && decide (d ≠ .rsp) && decide (pc + bs.length < 2^64) &&
          checkBody g (pc + bs.length) rest
      | some .ret => rest.isEmpty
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
  checkBody x.code x.callee.base x.body &&
  decide (x.body.flatten.length ≤ x.callee.size) &&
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

theorem walk {g : Code} {next : Val} (canon : canonical next = true) :
    ∀ (body : List (List UInt8)) (pc : Nat) (s : State),
      checkBody g pc body = true → Bound g s.memory → context s = some true →
      (cpu s).stopped = false → (cpu s).rip.toNat = pc → pc < 2^64 →
      saved (cpu s) = next →
      ∃ t, Steps (machine g) s (List.replicate body.length .tau) t ∧ Popped next s t := by
  intro body
  induction body with
  | nil => simp [checkBody]
  | cons bs rest ih =>
    intro pc s ok bound ctx live rip small word
    simp only [checkBody, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨found, _⟩, _⟩, ok⟩ := ok
    cases dec : decode bs with
    | none => simp [dec] at ok
    | some i =>
      rw [dec] at ok
      have step := issued bound ctx live rip found dec
      cases i <;> try contradiction
      case plain d op =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨⟨valid, safe⟩, below⟩, tail⟩ := ok
        obtain ⟨mem, after, alive, sp⟩ :=
          scalar_frame d op bs.length (cpu s) live (legal_decode dec) valid
        let u := retire s (X86.step ⟨op.op d, bs.length⟩ (cpu s)) (some true)
        have at' : (cpu u).rip.toNat = pc + bs.length := by
          simp only [u, cpu_retire, after]
          rw [BitVec.toNat_add, rip, BitVec.toNat_ofNat]
          omega
        have kept : saved (cpu u) = next := by
          simpa only [u, cpu_retire, saved, Cpu.readMem, sp safe, mem] using word
        obtain ⟨t, path, done⟩ := ih (pc + bs.length) u tail bound (context_retire ..)
          (by simpa only [u, cpu_retire] using alive) at' below kept
        refine ⟨t, .step step path, done.context, done.live, done.rip, ?_, ?_, done.text⟩
        · rw [done.stack]
          simp only [u, cpu_retire, sp safe]
        · rw [done.mem]
          simp only [u, cpu_retire, mem]
      case ret =>
        obtain rfl := List.isEmpty_iff.mp ok
        unfold saved at word
        refine ⟨_, .step step (.refl _), ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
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

/-- Every run of the call, the callee body and its RET ends at the
continuation, and such a run exists. -/
def RoundTrip (x : Site) : Prop :=
  ∀ s : State, context s = some false → (cpu s).stopped = false →
    (cpu s).rip.toNat = x.pc → Bound x.code s.memory →
    ∃ t, Steps (machine x.code) s (List.replicate (x.body.length + 1) .tau) t ∧
      Returned x s t ∧
      ∀ u, Steps (machine x.code) s (List.replicate (x.body.length + 1) .tau) u → u = t

theorem roundTrip {x : Site} (ok : x.check = true) : RoundTrip x := by
  intro s ctx live rip bound
  simp only [Site.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨found, small⟩, canon⟩, _⟩, _⟩, call⟩, body⟩, _⟩, resume⟩ := ok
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
      obtain ⟨t, path, done⟩ := walk canon x.body x.callee.base u body bound
        (context_retire ..) (by rw [entered]; exact live)
        (by rw [entered]; exact target)
        (by rw [← target]; exact (BitVec.ofNat 64 x.next + k).isLt) word
      have whole : Steps (machine x.code) s (List.replicate (x.body.length + 1) .tau) t :=
        .step step path
      have resumeRow : ((x.next, false), x.resume) ∈ x.code :=
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      have at' : (cpu t).rip.toNat = x.next := by
        rw [done.rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      have data : (cpu t).mem = ((cpu s).push .q (BitVec.ofNat 64 x.next)).mem :=
        done.mem.trans kept
      have text : t.memory = s.memory := done.text
      refine ⟨t, whole, ⟨done.context, done.live, at', ?_, data, ?_, text, ?_, resume⟩,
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
