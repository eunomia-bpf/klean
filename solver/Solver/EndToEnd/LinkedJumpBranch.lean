import Solver.EndToEnd.LinkedExit
import Solver.EndToEnd.LinkedWrites

/-! Local paths from a direct jump through a conditional branch. The jump
may land on the branch itself or on a straight-line block before it. -/
namespace Solver.EndToEnd.LinkedJumpBranch
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86

structure Site where
  jump : Slice
  body : List Slice
  branch : Slice
  target : Slice
  fall : Slice

def Site.code (x : Site) := x.jump :: x.branch :: x.target :: x.fall :: x.body

def Site.dest (x : Site) (taken : Bool) := if taken then x.target else x.fall

def nextPC (w : Slice) : Val := BitVec.ofNat 64 w.pc + BitVec.ofNat 64 w.bytes.length

def linear (bs : List UInt8) : Bool :=
  (decodeAs LinkedWrites.classifyOp LinkedWrites.Action.op bs).any fun a =>
    a.valid && !a.last

def follows (exit : Nat) : Val → List Slice → Bool
  | pc, [] => pc.toNat == exit
  | pc, w :: ws => pc.toNat == w.pc && linear w.bytes && follows exit (nextPC w) ws

def run : List Slice → State → State
  | [], a => a
  | w :: ws, a =>
    match decode w.bytes with
    | some (.user u) => run ws (retire a (X86.step u a.isa))
    | _ => a

/-- Replay every intervening instruction, including changes to flags and data.
For an empty block the jump supplies the branch flags directly. -/
theorem traverse {code ws : List Slice} {g : Graph} {exit : Nat}
    (lifted : lift code = some g) (sub : ws ⊆ code)
    (i : CpuId) (a : State) (live : a.isa.stopped = false)
    (ok : follows exit a.isa.rip ws = true) :
    Path g i a (List.replicate ws.length .tau) (run ws a) ∧
      (run ws a).isa.stopped = false ∧ (run ws a).isa.rip.toNat = exit := by
  induction ws generalizing a with
  | nil => exact ⟨.done _, live, beq_iff_eq.mp ok⟩
  | cons w ws ih =>
    simp only [follows, Bool.and_eq_true, beq_iff_eq, linear, Option.any_eq_true,
      Bool.not_eq_true'] at ok
    obtain ⟨⟨pc, act, dec, valid, continuing⟩, tail⟩ := ok
    obtain ⟨ins, legal⟩ := decodeAs_exact dec
    have hit := (lift_exact lifted a.isa.rip.toNat _).mpr
      ⟨w, sub (List.mem_cons_self ..), pc.symm, ins⟩
    let b := retire a (act.run w.bytes.length a.isa)
    obtain ⟨rip, alive⟩ := (act.frame w.bytes.length _ live valid legal).2 continuing
    have next : b.isa.rip = nextPC w := by
      change (act.run w.bytes.length a.isa).rip = _
      rw [rip]
      simp [nextPC, ← pc]
    obtain ⟨path, rest⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) b alive (next ▸ tail)
    simp only [run, ins, List.length_cons, List.replicate_succ]
    exact ⟨.next hit ⟨live, by simp⟩ rfl path, rest⟩

def inspect (f : File) (r : Mapping) (e : LinkedExit.Entry) (x : Site) : Bool :=
  (x.code.all fun w =>
    decide (e.base ≤ w.pc ∧ w.pc + w.bytes.length ≤ e.base + e.size) &&
    f.slice (r.off + (w.pc - r.base)) w.bytes.length == w.bytes) &&
  (lift x.code).isSome && (decode x.target.bytes).isSome && (decode x.fall.bytes).isSome &&
  match decode x.jump.bytes, decode x.branch.bytes with
  | some (.user ⟨.jmp (.rel d), n⟩), some (.user ⟨.jcc _ k, len⟩) =>
    n == x.jump.bytes.length && len == x.branch.bytes.length &&
    canonical (nextPC x.jump + d) && follows x.branch.pc (nextPC x.jump + d) x.body &&
    canonical (nextPC x.branch + k) && (nextPC x.branch + k).toNat == x.target.pc &&
    canonical (nextPC x.branch) && (nextPC x.branch).toNat == x.fall.pc
  | _, _ => false

def Site.arrive (x : Site) (d : Val) (a : State) : State :=
  run x.body (retire a (a.isa.setRip (nextPC x.jump + d)))

def Site.trace (x : Site) : Trace := .tau :: (List.replicate x.body.length .tau ++ [.tau])

def Successor (x : Site) (g : Graph) (d : Val) (cc : Cc) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    let b := x.arrive d a
    let w := x.dest (cc.eval b.isa.flags)
    s.memory = m → a.isa.rip.toNat = x.jump.pc → a.isa.stopped = false →
    b.isa.rip.toNat = x.branch.pc ∧ b.isa.stopped = false ∧
    ∃ t, Steps (machine p (fromBytes x.code)) s x.trace t ∧
      Steps (machine p (fromGraph g)) s x.trace t ∧
      let c : State := (t.cpus i).arch
      c.isa = b.isa.setRip c.isa.rip ∧ c.isa.rip.toNat = w.pc ∧
      fetch t.memory c.isa.rip.toNat w.bytes.length = w.bytes ∧
      ∃ op, decode (fetch t.memory c.isa.rip.toNat w.bytes.length) = some op ∧
        (c.isa.rip.toNat, op) ∈ g

theorem execute {x : Site} {g : Graph} {d k : Val} {cc : Cc} {m : PhysicalMemory}
    (lifted : lift x.code = some g) (bound : Bound x.code m)
    (jump : decode x.jump.bytes = some (.user ⟨.jmp (.rel d), x.jump.bytes.length⟩))
    (branch : decode x.branch.bytes = some (.user ⟨.jcc cc k, x.branch.bytes.length⟩))
    (canon : canonical (nextPC x.jump + d) = true)
    (block : follows x.branch.pc (nextPC x.jump + d) x.body = true)
    (safe : canonical (nextPC x.branch + k) = true)
    (taken : (nextPC x.branch + k).toNat = x.target.pc)
    (fall : (nextPC x.branch).toNat = x.fall.pc)
    (targets : ∀ flag, ∃ op, decode (x.dest flag).bytes = some op) :
    Successor x g d cc m := by
  intro p s i a b w mem rip live
  let u : Instr := ⟨.jmp (.rel d), x.jump.bytes.length⟩
  let start := retire a (a.isa.setRip (nextPC x.jump + d))
  have first : effect (.user u) i a = (.tau, start) := by
    have addr : a.isa.rip + BitVec.ofNat 64 x.jump.bytes.length = nextPC x.jump := by
      simp [nextPC, ← rip]
    have lock : (Op.jmp (.rel d)).lockIllegal = false := rfl
    simp only [effect, u, X86.step, live, lock, Bool.false_eq_true, addr, Cpu.setRipChecked, canon]
    rfl
  have j := (lift_exact lifted a.isa.rip.toNat _).mpr
    ⟨x.jump, by simp [Site.code], rip.symm, jump⟩
  have sub : x.body ⊆ x.code := by
    intro y hy
    simp [Site.code, hy]
  obtain ⟨path, alive, atBranch⟩ := traverse lifted sub i start live block
  change b.isa.rip.toNat = x.branch.pc at atBranch
  change b.isa.stopped = false at alive
  let pc := if cc.eval b.isa.flags then nextPC x.branch + k else nextPC x.branch
  let z := retire b (b.isa.setRip pc)
  let v : Instr := ⟨.jcc cc k, x.branch.bytes.length⟩
  have last : effect (.user v) i b = (.tau, z) := by
    have addr : b.isa.rip + BitVec.ofNat 64 x.branch.bytes.length = nextPC x.branch := by
      simp [nextPC, ← atBranch]
    have lock : (Op.jcc cc k).lockIllegal = false := rfl
    simp only [effect, v, X86.step, alive, lock, Bool.false_eq_true, addr, Cpu.setRipChecked, safe]
    cases h : cc.eval b.isa.flags <;> simp [z, pc, h, Cpu.setRip]
  have br := (lift_exact lifted b.isa.rip.toNat _).mpr
    ⟨x.branch, by simp [Site.code], atBranch.symm, branch⟩
  have full : Path g i a x.trace z :=
    .next j ⟨live, by simp⟩ first
      (path.append (.next br ⟨alive, by simp⟩ last (.done _)))
  have init : Bound x.code s.memory := mem.symm ▸ bound
  obtain ⟨t, bytes, result⟩ := full.steps lifted s init rfl
  obtain ⟨_, graph, rfl, stable⟩ :=
    replay_steps (simulation p lifted) bytes (s₂ := s) ⟨rfl, init⟩
  have hit : pc.toNat = w.pc := by
    cases h : cc.eval b.isa.flags <;> simp [pc, w, Site.dest, h, taken, fall]
  have member : w ∈ x.code := by
    simp only [w, Site.dest]
    split <;> simp [Site.code]
  obtain ⟨op, dec⟩ := targets (cc.eval b.isa.flags)
  refine ⟨atBranch, alive, t, bytes, graph, ?_⟩
  dsimp only
  rw [result]
  change b.isa.setRip pc = b.isa.setRip pc ∧ pc.toNat = w.pc ∧
    fetch t.memory pc.toNat w.bytes.length = w.bytes ∧
    ∃ op, decode (fetch t.memory pc.toNat w.bytes.length) = some op ∧ (pc.toNat, op) ∈ g
  rw [hit, stable _ member]
  exact ⟨rfl, rfl, rfl, op, dec, (lift_exact lifted _ _).mpr ⟨w, member, rfl, dec⟩⟩

def Receipt (f : File) (img : Image) (e : LinkedExit.Entry) (x : Site) : Prop :=
  parse f.bytes false = some img ∧ e.valid f = true ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f ∈ img.segments ∧
    r.base ≤ e.base ∧ e.base + e.size ≤ r.base + r.len) ∧
  (∀ w ∈ x.code, e.base ≤ w.pc ∧ w.pc + w.bytes.length ≤ e.base + e.size) ∧
  ∃ g d cc k, lift x.code = some g ∧
    decode x.jump.bytes = some (.user ⟨.jmp (.rel d), x.jump.bytes.length⟩) ∧
    follows x.branch.pc (nextPC x.jump + d) x.body = true ∧
    decode x.branch.bytes = some (.user ⟨.jcc cc k, x.branch.bytes.length⟩) ∧
    (nextPC x.branch + k).toNat = x.target.pc ∧ (nextPC x.branch).toNat = x.fall.pc ∧
    (∀ flag, ∃ op, decode (x.dest flag).bytes = some op) ∧
    ∀ prior, let m := load img prior
      Bound x.code m ∧ Successor x g d cc m

theorem batch {f : File} {img : Image} {r : Mapping} {e : LinkedExit.Entry} {xs : List Site}
    (parsed : parse f.bytes false = some img)
    (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (symbol : e.valid f && decide (r.base ≤ e.base ∧ e.base + e.size ≤ r.base + r.len) = true)
    (ok : xs.all (inspect f r e) = true) : ∀ x ∈ xs, Receipt f img e x := by
  intro x hx
  have checked := List.all_eq_true.mp ok x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at symbol
  obtain ⟨sym, lo, hi⟩ := symbol
  simp only [inspect, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨⟨windows, g, lifted⟩, target⟩, fall⟩, transfer⟩ := checked
  split at transfer <;> try contradiction
  next d n cc k len jump branch =>
    simp only [Bool.and_eq_true, beq_iff_eq] at transfer
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, canon⟩, block⟩, safe⟩, taken⟩, _⟩, next⟩ := transfer
    have both : ∀ flag, ∃ op, decode (x.dest flag).bytes = some op := by
      rintro (_ | _)
      · exact fall
      · exact target
    refine ⟨parsed, sym, ⟨r, valid, seg, lo, hi⟩, fun w hw => (windows w hw).1,
      g, d, cc, k, lifted, jump, block, branch, taken, next, both, fun prior => ?_⟩
    have bound : Bound x.code (load img prior) := by
      intro w hw
      obtain ⟨⟨wl, wh⟩, bytes⟩ := windows w hw
      exact (fetch_slice valid seg (load_loaded (parse_check parsed) prior)
        (Nat.le_trans lo wl) (Nat.le_trans wh hi)).trans bytes
    exact ⟨bound, execute lifted bound jump branch canon block safe taken next both⟩

end Solver.EndToEnd.LinkedJumpBranch
