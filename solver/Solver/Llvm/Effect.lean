import Solver.Machine.DMA
import Solver.Llvm.Semantics

namespace Klean.Llvm.Effect
open Solver.Core

/-- The current block holds its unexecuted suffix. -/
structure Frame where
  fn : Fn
  block : Block
  rt : Rt

inductive Control where
  | running (frame : Frame)
  | halted (value : Scalar)
  | faulted (reason : String)

def enter (f : Fn) (args : List Word) (r : Rt) : Option Control := do
  let b ← f.blocks.find? (fun b => b.label == "entry")
  return .running ⟨f, b, entryState f args r⟩

/-- A block pointer is never cast to a physical address. The embedding
supplies translation and checks the extent of the entire access. -/
abbrev Resolve := Rt → Word → Nat → Option PhysAddr
abbrev Outcome := LocalOutcome Control Scalar

def fault (why : String) : Outcome :=
  .vis (.fault why) (fun _ => .faulted why)

def resume (f : Frame) (rest : List Stmt) (r : Rt) : Control :=
  .running { f with rt := r, block := { f.block with body := rest } }

def access {α : Type} (resolve : Rt → Word → Nat → Option α) (r : Rt) (ty : Ty) (ptr : Val) :
    Option (α × Nat) := do
  let p ← evalVal r 64 ptr
  let w := typeSize ty
  guard (0 < w && w ≤ 8)
  return (← resolve r p w, w)

/-- Pure steps share the scalar interpreter. Shared memory and external calls suspend
until a response arrives. Poison memory requires a richer handler than the
word-only Core interface, so such stores report an explicit unsupported case. -/
def next (resolve : Resolve) (f : Frame) : Outcome :=
  let r := f.rt
  match f.block.body with
  | [] =>
    match f.block.term with
    | .callbr .. => fault "unsupported callbr"
    | term =>
      match finish r f.fn.ret term with
      | none => fault "invalid terminator"
      | some (.done x) => .ret x
      | some (.jump label) =>
        match f.fn.blocks.find? (fun b => b.label == label) with
        | none => fault "missing target"
        | some b => .tau (.running ⟨f.fn, b, { r with pred := f.block.label }⟩)
  | st :: rest =>
    let cont := resume f rest
    let reply (ty : Option Ty) : EffectResponse → Control
      | .faulted why => .faulted why
      | .unit => if ty.isNone then cont r else .faulted "missing word"
      | .word v =>
        match ty with
        | some t => cont (r.bindResult st.result (.word (maskU t.bits v.toNat)))
        | none => .faulted "expected unit"
    let pureStep (i : Instr) : Outcome :=
      match applyInstr r st.result i with
      | some t => .tau (cont t)
      | none => fault "invalid instruction"
    match st.body with
    | .load ty ptr _ =>
      match access resolve r ty ptr with
      | some (pa, w) => .vis (.load .normal pa w .none) (reply (some ty))
      | none => fault "invalid load"
    | .store ty ptr v _ =>
      match access resolve r ty ptr, evalScalar r ty.bits v with
      | some (pa, w), some (.word x) =>
        .vis (.store .normal pa w (maskU ty.bits x).toUInt64 .none) (reply none)
      | _, some .poison => fault "unsupported poison store"
      | _, _ => fault "invalid store"
    | .call c =>
      if (countCall c).isSome then pureStep (.call c) else
      match c.callee with
      | .fn n => .vis (.call n) (reply c.ret)
      | _ => fault "unsupported call target"
    | i => pureStep i

/-- A successful count never waits for an external word response, even
when the bound value is poison and the next instruction freezes it. -/
theorem next_count {f : Frame} {name : Option String} {c : Call} {rest : List Stmt}
    {t : Rt} (resolve : Resolve) (body : f.block.body = ⟨name, .call c⟩ :: rest)
    (known : (countCall c).isSome = true)
    (step : applyInstr f.rt name (.call c) = some t) :
    next resolve f = .tau (resume f rest t) := by
  simp [next, body, known, step]

abbrev platform (p : Platform) : Platform := { p with ControlState := Control }
abbrev State (p : Platform) := MachineState (platform p)

def setControl {p : Platform} (s : State p) (c : CpuId) (t : Control) : State p :=
  { s with cpus := fun i => if i = c then { s.cpus i with control := t } else s.cpus i }

/-- A handler can inspect arguments, update memory and emit a machine label.
Its correspondence to a target ABI and memory discipline is a separate obligation. -/
abbrev Handler (p : Platform) :=
  State p → CpuId → EffectRequest → EffectResponse → Label → State p → Prop

inductive Step (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId) :
    State p → Label → State p → Prop where
  | tau (s : State p) (f : Frame) (t : Control)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .tau t) :
      Step p resolve handle c s .tau (setControl s c t)
  | ret (s : State p) (f : Frame) (v : Scalar)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .ret v) :
      Step p resolve handle c s .tau (setControl s c (.halted v))
  | vis (s u : State p) (f : Frame) (req : EffectRequest) (k : EffectResponse → Control)
      (response : EffectResponse) (l : Label)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .vis req k)
      (handled : handle s c req response l u) :
      Step p resolve handle c s l (setControl u c (k response))

def machine (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId) :
    MachineSemantics (platform p) := ⟨Step p resolve handle c⟩

/-- Forget the surrounding machine state. A local proof must cover every
response allowed by the abstract effect contract. -/
def project (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId)
    (allowed : EffectRequest → EffectResponse → Label → Prop)
    (sound : ∀ s req res l u, handle s c req res l u → allowed req res l) :
    ForwardSim (machine p resolve handle c)
      (machine p resolve (fun s _ req res l u => allowed req res l ∧ u = s) c) some where
  rel s t := (s.cpus c).control = (t.cpus c).control
  sim s l u t eq hs := by
    cases hs with
    | tau f x pc h =>
      exact ⟨_, Steps.single (M := machine p resolve _ c)
        (.tau t f x (eq.symm.trans pc) h), by simp [setControl]⟩
    | ret f x pc h =>
      exact ⟨_, Steps.single (M := machine p resolve _ c)
        (.ret t f x (eq.symm.trans pc) h), by simp [setControl]⟩
    | vis u f req k res l pc h handled =>
      refine ⟨_, Steps.single (M := machine p resolve _ c)
        (.vis t t f req k res l (eq.symm.trans pc) h ⟨sound s req res l u handled, rfl⟩), ?_⟩
      simp [setControl]

namespace Hardware
open Solver.Machine

/-- Bind an entire scalar access to a CPU virtual address. The platform
decodes the resulting physical address into RAM or a device register. -/
structure Binding where
  locate : Rt → Word → Nat → Option CpuVA
  decode : PhysAddr → Option DeviceId

abbrev System (p : Platform) (d : DeviceSpec) := State (DMA.platform p d)

variable {p : Platform} {d : DeviceSpec}

def operand (b : Binding) : Control → Option CpuVA
  | .running f => match f.block.body with
    | ⟨_, .load ty ptr _⟩ :: _ | ⟨_, .store ty ptr _ _⟩ :: _ =>
      (access b.locate f.rt ty ptr).map Prod.fst
    | _ => none
  | _ => none

/-- A miss with a valid mapping needs a separate page-walk step before
execution. A stale hit remains usable even after unmapping. -/
def resolve (b : Binding) (s : System p d) (c : CpuId) : Resolve :=
  fun rt ptr w => (b.locate rt ptr w).bind (s.cpus c).tlb

def Ready (b : Binding) (s : System p d) (c : CpuId) : Prop :=
  ∀ v, operand b (s.cpus c).control = some v → (s.cpus c).tlb v = none →
    MMU.walk (s.memorySys.tables c) v = none

def request (a : Bus.Access) : EffectRequest :=
  if a.write then .store .normal a.addr a.width a.value .none
  else .load .normal a.addr a.width .none

/-- The RAM fragment shares byte transactions with DMA. MMIO uses the
register width and validates read samples against the current bus queue.
A read behind a posted write must wait for the independent flush. -/
inductive Handle (p : Platform) (d : DeviceSpec) (b : Binding) :
    Handler (DMA.platform p d) where
  | read (s : System p d) (c : CpuId) (v : CpuVA) (pa : PhysAddr)
      (ram : b.decode pa = none) (hit : (s.cpus c).tlb v = some pa) :
      Handle p d b s c (.load .normal pa 1 .none) (.word (s.memory pa).toUInt64)
        (.vis (.memRead c .normal pa 1 (s.memory pa).toUInt64 .none)) s
  | write (s : System p d) (c : CpuId) (v : CpuVA) (pa : PhysAddr) (x : UInt8)
      (ram : b.decode pa = none) (hit : (s.cpus c).tlb v = some pa) :
      Handle p d b s c (.store .normal pa 1 x.toUInt64 .none) .unit
        (.vis (.memWrite c .normal pa 1 x.toUInt64 .none))
        { s with memory := fun a => if a = pa then x else s.memory a }
  | io (s : System p d) (c dev : Nat) (a : Bus.Access) (t : d.State) (q : Bus.Queue)
      (space : a.space = .mmio) (route : b.decode a.addr = some dev)
      (issue : Bus.issue d (s.devices dev) (s.bus dev) a = some (t, q)) :
      Handle p d b s c (request a) (if a.write then .unit else .word a.value)
        (.vis (a.event c dev))
        { s with devices := DMA.update s.devices dev t, bus := DMA.update s.bus dev q }
  | fault (s : System p d) (c : CpuId) (why : String) :
      Handle p d b s c (.fault why) (.faulted why) (.vis (.fault c why)) s

/-- Include all raw hardware interleavings, even early release, stale
translations and late completions. Unsupported requests have no response. -/
inductive Interleave (p : Platform) (d : DeviceSpec) (b : Binding) :
    System p d → Label → System p d → Prop where
  | hardware {s l t} (h : DMA.Step (platform p) d s l t) : Interleave p d b s l t
  | cpu {s l t} (c : CpuId) (ready : Ready (p := p) (d := d) b s c)
      (h : Step (DMA.platform p d) (resolve b s c) (Handle p d b) c s l t) :
      Interleave p d b s l t

def machine (p : Platform) (d : DeviceSpec) (b : Binding) :
    MachineSemantics (DMA.platform (platform p) d) := ⟨Interleave p d b⟩

theorem Handle.refines {b : Binding} {s t : System p d} {c req res l}
    (h : Handle p d b s c req res l t) :
    DMA.Step (platform p) d s l t ∨ (s = t ∧ ∃ why, l = .vis (.fault c why)) := by
  cases h with
  | read =>
    rename_i v pa _ hit
    exact .inl (.cpuRead (base := platform p) (d := d) s c v pa hit)
  | write =>
    rename_i v pa x _ hit
    exact .inl (.cpuWrite (base := platform p) (d := d) s c v pa x hit)
  | io =>
    rename_i dev a t q _ _ issue
    exact .inl (.io (base := platform p) (d := d) s c dev a t q issue)
  | fault => exact .inr ⟨rfl, _, rfl⟩

/-- Every reachable bank and pending posted write respects the register
map, including while LLVM control is suspended or a transfer is pinned. -/
theorem valid_devices {cfg : DeviceConfig} {b : Binding} {init : System p cfg.spec}
    (ok : cfg.validBank = true)
    (start : DMA.ValidDevices (base := platform p) cfg init) :
    ∀ t, Reachable (machine p cfg.spec b) init t →
      DMA.ValidDevices (base := platform p) cfg t := by
  apply Reachable.invariant_induction start
  intro s l t inv h
  cases h with
  | hardware hw => exact DMA.valid_devices_step ok inv hw
  | cpu c _ step =>
    cases step with
    | tau | ret => exact inv
    | vis u f req k res l pc h handled =>
      rcases handled.refines with hw | ⟨rfl, _⟩
      · exact DMA.valid_devices_step (t := u) ok inv hw
      · exact inv

/-- Transferring the invariant to an implementation needs state
correspondence for the observed banks and queues, beyond label agreement. -/
def bankBinding {P : Platform} (actual : MachineSemantics P) (init : MachineState P)
    (observe : MachineState P → DeviceId → Bank × Bus.Queue)
    (p : Platform) (cfg : DeviceConfig) (b : Binding) (start : System p cfg.spec) :
    Assumption :=
  ⟨cfg.name, .deviceSpec, ∃ sim : ForwardSim actual (machine p cfg.spec b) some,
    sim.rel init start ∧ ∀ s t, sim.rel s t →
      ∀ dev, observe s dev = (t.devices dev, t.bus dev)⟩

theorem external_valid_devices {P : Platform} {actual : MachineSemantics P}
    {init : MachineState P} {observe : MachineState P → DeviceId → Bank × Bus.Queue}
    {cfg : DeviceConfig} {b : Binding} {start : System p cfg.spec}
    (holds : AllAssumptionsHold [bankBinding actual init observe p cfg b start])
    (ok : cfg.validBank = true)
    (initial : DMA.ValidDevices (base := platform p) cfg start) :
    ∀ s, Reachable actual init s → ∀ dev,
      Bus.Valid cfg (observe s dev).1 (observe s dev).2 := by
  obtain ⟨sim, related, agree⟩ := holds.1
  refine sim.sound_safety (AbsSafe := DMA.ValidDevices (base := platform p) cfg)
    related ?_ (valid_devices ok initial)
  intro s t rel inv dev
  rw [agree s t rel dev]
  exact inv dev

private theorem control_preserves {s : System p d} {r : Region}
    (safe : DMA.Isolated (base := platform p) (d := d) s r) (c : CpuId) (x : Control) :
    DMA.Isolated (base := platform p) (d := d) (setControl (p := DMA.platform p d) s c x) r := by
  obtain ⟨refs, rights, pending, cpu, io⟩ := safe
  refine ⟨refs, rights, pending, ?_, io⟩
  intro k v pa hit
  apply cpu k v pa
  by_cases h : k = c <;> simpa [setControl, h] using hit

theorem isolated_step {b : Binding} {s t : System p d} {l : Label} {r : Region}
    (safe : DMA.Isolated (base := platform p) (d := d) s r)
    (hs : Interleave p d b s l t) :
    DMA.Isolated (base := platform p) (d := d) t r ∧ DMA.Avoids r l ∧
      ∀ pa, r pa = true → t.memory pa = s.memory pa := by
  cases hs with
  | hardware h => exact ⟨DMA.isolated_step safe h, DMA.isolated_access safe h⟩
  | cpu c _ h =>
    cases h with
    | tau | ret => exact ⟨control_preserves safe c _, trivial, fun _ _ => rfl⟩
    | vis u f req k res l pc h handled =>
      rcases handled.refines with hw | ⟨rfl, why, rfl⟩
      · have access := DMA.isolated_access safe hw
        exact ⟨control_preserves (DMA.isolated_step safe hw) c _, access⟩
      · exact ⟨control_preserves safe c _, trivial, fun _ _ => rfl⟩

/-- Trace safety includes physical bytes, since DMA completion labels
alone do not reveal the pinned destination. -/
theorem isolated_trace {b : Binding} {u : System p d} {r : Region}
    (safe : DMA.Isolated (base := platform p) (d := d) u r)
    {tr t} (run : Steps (machine p d b) u tr t) :
    DMA.Isolated (base := platform p) (d := d) t r ∧
    (∀ l ∈ tr, DMA.Avoids r l) ∧ ∀ pa, r pa = true → t.memory pa = u.memory pa := by
  induction run with
  | refl => exact ⟨safe, by simp, fun _ _ => rfl⟩
  | step h _ ih =>
    obtain ⟨nextSafe, avoid, mem⟩ := isolated_step safe h
    obtain ⟨final, tailSafe, same⟩ := ih nextSafe
    refine ⟨final, ?_, fun pa hp => (same pa hp).trans (mem pa hp)⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact avoid
    · exact tailSafe l hl

/-- The enclosing program proves the first-release protocol. Its other
steps may freely interleave LLVM execution and hardware activity. -/
theorem reclamation (b : Binding) (M : MachineSemantics (DMA.platform (platform p) d))
    (init : System p d) (r : Region)
    (allocated : ¬ DMA.Free (base := platform p) (d := d) init r)
    (refineStep : ∀ s l t, M.step s l t → Interleave p d b s l t)
    (order : ∀ s l t, M.step s l t → ¬ DMA.Free s r → DMA.Free t r →
      ∃ before : DMA.State (platform p) d,
        DMA.drained before r ∧ s = DMA.flushAll (DMA.revokeRegion before r)) :
    ∀ t, Reachable M init t → DMA.Free t r → DMA.Isolated t r := by
  exact DMA.reclamation_of_preservation M init r allocated
    (fun s l t safe h => (isolated_step safe (refineStep s l t h)).1) order

/-- After a drained teardown, no continuation of the combined machine can
issue a CPU or device RAM access to the region or change its contents. -/
theorem teardown_trace (b : Binding) (s : System p d) (r : Region)
    (drain : DMA.drained (base := platform p) (d := d) s r) :
    ∃ u, Steps (machine p d b) s [.tau, .tau, .tau] u ∧
      DMA.Free (base := platform p) (d := d) u r ∧
      ∀ tr t, Steps (machine p d b) u tr t →
        DMA.Isolated (base := platform p) (d := d) t r ∧
        (∀ l ∈ tr, DMA.Avoids r l) ∧ ∀ pa, r pa = true → t.memory pa = u.memory pa := by
  obtain ⟨u, steps, freed, safe⟩ := DMA.teardown_reaches_free (base := platform p) (d := d) s r drain
  refine ⟨u, ?_, freed, ?_⟩
  · have lift : ∀ {a tr z}, Steps (DMA.machine (platform p) d) a tr z →
          Steps (machine p d b) a tr z := by
      intro a tr z path
      induction path with
      | refl => exact .refl _
      | step h _ ih => exact .step (.hardware h) ih
    exact lift steps
  exact fun _ _ run => isolated_trace safe run

private theorem irq_balance {cfg : DeviceConfig} {b : Binding}
    (dev : DeviceId) (ordered : cfg.completionBeforeIrq = true)
    {a z : System p cfg.spec} {l} (step : Interleave p cfg.spec b a l z) :
    DMA.Balance (base := platform p) (cfg := cfg) dev a l z := by
  cases step with
  | hardware h => exact DMA.step_balance dev ordered h
  | cpu c _ h =>
    cases h with
    | tau | ret => exact ⟨rfl, Nat.le_refl _⟩
    | vis u f req k res l pc h handled =>
      rcases handled.refines with hw | ⟨rfl, why, rfl⟩
      · have balance := DMA.step_balance dev ordered hw
        exact balance
      · exact ⟨rfl, Nat.le_refl _⟩

/-- Each prefix of an LLVM execution interleaved with autonomous hardware
events accounts for IRQ raises using completions of the same device. An
instruction fault, a posted write or a frozen value cannot grant credit. -/
theorem irq_order {cfg : DeviceConfig} {b : Binding}
    (dev : DeviceId) (ordered : cfg.completionBeforeIrq = true)
    {s t tr} (run : Steps (machine p cfg.spec b) s tr t) :
    DMA.Ordered dev (s.iommu.outstanding.countP (fun x => x.dev == dev))
      (s.devices dev : Bank).completions tr := by
  exact DMA.ordered_of_balance (base := platform p) (cfg := cfg) dev
    (fun _ _ _ h => irq_balance (p := p) (b := b) dev ordered h) run

end Hardware
end Klean.Llvm.Effect
