import Solver.Binary.Decode
import Solver.Machine.Image
import Solver.Isa.Syscall

/-! A graph has one node per instruction boundary. Its edges use the ISA's
resulting RIP, including taken branches, REP restart and indirect exits.
Execution stops at the boundary of the certified region. The sequential
instruction view uses immutable physical text and local virtual data. Address
translation, text/data coherence and permission checks belong to the caller. -/
namespace Solver.Binary
open Solver.Core Solver.Machine.Image Solver.Machine.Arch.X86 _root_.X86

structure Slice where
  pc : Nat
  bytes : List UInt8
  deriving Repr

def layout (base : Nat) (chunks : List (List UInt8)) : List Slice :=
  let place (acc : Nat × List Slice) (bs : List UInt8) :=
    (acc.1 + bs.length, ⟨acc.1, bs⟩ :: acc.2)
  (chunks.foldl place (base, [])).2.reverse

abbrev Graph := List (Nat × Insn)

def lift (code : List Slice) : Option Graph :=
  code.mapM fun s => do
    guard (s.pc + s.bytes.length ≤ 2 ^ 64)
    return (s.pc, ← decode s.bytes)

/-- Both directions matter: a proposed graph cannot omit a failing cut
or add an instruction not present in the text. -/
theorem lift_exact {code : List Slice} {g : Graph} (ok : lift code = some g)
    (pc : Nat) (op : Insn) :
    (pc, op) ∈ g ↔ ∃ s ∈ code, s.pc = pc ∧ decode s.bytes = some op := by
  unfold lift at ok
  induction code generalizing g with
  | nil => simp at ok; subst g; simp
  | cons s rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at ok
    obtain ⟨_, ⟨_, _, inst, dec, rfl⟩, tail, ht, rfl⟩ := ok
    simp [ih ht, dec, eq_comm]

def Bound (code : List Slice) (mem : PhysicalMemory) : Prop :=
  ∀ s ∈ code, fetch mem s.pc s.bytes.length = s.bytes

theorem bound_image {keep : Nat → Bool} {img : Image} {code : List Slice} {mem : PhysicalMemory}
    (loaded : Loaded img mem)
    (agree : ∀ s ∈ code, window img keep s.pc s.bytes.length = some s.bytes) :
    Bound code mem :=
  fun s hs => (loaded.sealed _).fetch_eq (agree s hs)

theorem bound_elf {keep : Nat → Bool} {file : ByteArray} {img : Image} {code : List Slice}
    (parsed : parse file false = some img) (before : PhysicalMemory)
    (agree : ∀ s ∈ code, window img keep s.pc s.bytes.length = some s.bytes) :
    Bound code (load img before) :=
  bound_image (load_loaded (parse_check parsed) before) agree

def effect (op : Insn) (i : CpuId) (a : State) : Label × State :=
  match op with
  | .user u => (.tau, retire a (X86.step u a.isa))
  | .trap => (.vis (.syscallEnter i (a.isa.regs.get .rax).toNat), syscall a)

def ready (op : Insn) (a : State) : Prop :=
  a.isa.stopped = false ∧ (op = .trap → (a.read .efer)[0] = true)

abbrev Select := PhysicalMemory → Nat → Insn → Prop

def fromBytes (code : List Slice) : Select := fun mem pc op =>
  ∃ s ∈ code, s.pc = pc ∧ decode (fetch mem s.pc s.bytes.length) = some op

def fromGraph (g : Graph) : Select := fun _ pc op => (pc, op) ∈ g

variable {p : Platform}

def machine (p : Platform) (select : Select) : MachineSemantics (platform p) where
  step s l t := ∃ i op,
    let c := s.cpus i
    let a : State := c.arch
    select s.memory a.isa.rip.toNat op ∧ ready op a ∧
    l = (effect op i a).1 ∧ t = replaceCpu s i { c with arch := (effect op i a).2 }

theorem step_iff {code : List Slice} {g : Graph} (ok : lift code = some g)
    {s t : MachineState (platform p)} {l : Label} (bound : Bound code s.memory) :
    (machine p (fromBytes code)).step s l t ↔ (machine p (fromGraph g)).step s l t := by
  have eq : fromBytes code s.memory = fromGraph g s.memory := by
    funext pc op
    apply propext
    rw [fromGraph, lift_exact ok]
    constructor <;> rintro ⟨x, hx, rfl, dec⟩ <;> exact ⟨x, hx, rfl, by simpa [bound x hx] using dec⟩
  simp only [machine, eq]

theorem text_preserved {select : Select} {s t : MachineState (platform p)} {l : Label}
    (h : (machine p select).step s l t) : t.memory = s.memory := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  rfl

def simulation (p : Platform) {code : List Slice} {g : Graph} (ok : lift code = some g) :
    ForwardSim (machine p (fromBytes code)) (machine p (fromGraph g)) some where
  rel s t := s = t ∧ Bound code s.memory
  sim := by
    rintro s l t _ ⟨rfl, bound⟩ h
    exact ⟨t, Steps.single ((step_iff ok bound).mp h), rfl, (text_preserved h).symm ▸ bound⟩

/-- Replay a checked execution without changing labels or instruction counts. -/
theorem replay_steps {P Q : Platform} {M : MachineSemantics P} {N : MachineSemantics Q}
    (sim : ForwardSim M N some) {s t : MachineState P} {tr : Trace}
    (path : Steps M s tr t) {s₂ : MachineState Q} (start : sim.rel s s₂) :
    ∃ u, Steps N s₂ tr u ∧ sim.rel t u := by
  have same : mapTrace some tr = tr := by
    clear path
    induction tr <;> simp_all only [mapTrace]
  simpa only [same] using sim.sound_steps path start

/-- Lift a checked transition to every reachable state. The instruction
port supplies the invariant and the local guarantee, including any
progress obligation in the postcondition. -/
theorem checked_execution {P : Platform} {M : MachineSemantics P} {s : MachineState P}
    {c : Contract P} (init : c.pre s) (post : ∀ u, c.pre u → c.post u)
    (trace : ∀ tr, c.traceSafe tr)
    (one : ∀ u l t, c.pre u → M.step u l t → c.pre t ∧ c.guarantee u t) :
    ContractSatisfied M s c := by
  have inv := Reachable.invariant_induction (M := M) (Inv := c.pre) init
    (fun u l t h step => (one u l t h step).1)
  exact ⟨init, fun u l t reach step => (one u l t (inv u reach) step).2,
    fun u reach => post u (inv u reach), fun tr _ _ => trace tr⟩

/-- Transfer graph contracts, including trace and step obligations, to fresh fetches. -/
theorem verified {code : List Slice} {g : Graph} (ok : lift code = some g)
    {s : MachineState (platform p)} (bound : Bound code s.memory)
    {c : Contract (platform p)} (cert : ContractSatisfied (machine p (fromGraph g)) s c) :
    ContractSatisfied (machine p (fromBytes code)) s c := by
  have replay : ∀ {tr t}, Steps (machine p (fromBytes code)) s tr t →
      Steps (machine p (fromGraph g)) s tr t ∧ Bound code t.memory := by
    intro tr t h
    obtain ⟨_, path, rfl, bt⟩ := replay_steps (simulation p ok) h (s₂ := s) ⟨rfl, bound⟩
    exact ⟨path, bt⟩
  refine ⟨cert.initPre, ?_, ?_, fun tr t h => cert.traceOk tr t (replay h).1⟩
  · rintro u l v ⟨tr, h⟩ step
    exact cert.stepGuar u l v ⟨tr, (replay h).1⟩ ((step_iff ok (replay h).2).mp step)
  · rintro u ⟨tr, h⟩
    exact cert.reachPost u ⟨tr, (replay h).1⟩

/-- A local path retains the RIP check at every node. -/
inductive Path (g : Graph) (i : CpuId) : State → Trace → State → Prop
  | done (a) : Path g i a [] a
  | next {a b z l tr op} :
      (a.isa.rip.toNat, op) ∈ g → ready op a → effect op i a = (l, b) →
      Path g i b tr z → Path g i a (l :: tr) z

theorem Path.append {g : Graph} {i : CpuId} {a b c : State} {tr tr' : Trace}
    (h : Path g i a tr b) (tail : Path g i b tr' c) : Path g i a (tr ++ tr') c := by
  induction h with
  | done => exact tail
  | next hit live eq _ ih => exact .next hit live eq (ih tail)

theorem Path.steps {code : List Slice} {g : Graph} {i : CpuId} {a z tr}
    (h : Path g i a tr z) (ok : lift code = some g)
    (s : MachineState (platform p)) (bound : Bound code s.memory) (start : (s.cpus i).arch = a) :
    ∃ t, Steps (machine p (fromBytes code)) s tr t ∧ (t.cpus i).arch = z := by
  induction h generalizing s with
  | done => exact ⟨s, .refl _, start⟩
  | @next a b z l tr op atPC live eq _ ih =>
    let u := replaceCpu s i { s.cpus i with arch := b }
    have one : (machine p (fromBytes code)).step s l u := by
      apply (step_iff ok bound).mpr
      refine ⟨i, op, ?_⟩
      simp only [start, eq]
      exact ⟨atPC, live, trivial, rfl⟩
    obtain ⟨t, path, last⟩ := ih u bound (by simp [u, replaceCpu]; rfl)
    exact ⟨t, .step one path, last⟩

/-- Contiguous graph fragment, using the decoded instruction lengths. -/
def chain : Val → List Insn → Graph
  | _, [] => []
  | pc, op :: rest => (pc.toNat, op) :: chain (pc + BitVec.ofNat 64 op.length) rest

end Solver.Binary
