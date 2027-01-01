import Solver.Certificate.Transaction
import Solver.Machine.Interrupt
import Solver.Machine.Memory

/-! Event-labelled execution of a projected coherent transaction. Addresses
are symbolic. The CPU, interrupt controller and device share a physical
allocation. Translation and the ABI remain external to this execution. -/
namespace Solver.Machine.Transaction
open Solver.Core

structure Register where
  offset : UInt64
  width : Nat
  value : UInt64

structure Registers where
  ring : Register
  mute : Register
  reset : Register

structure Binding where
  cpu : CpuId
  dev : DeviceId
  vector : Nat
  bar : PhysAddr
  pa : PhysAddr
  iova : Iova
  width : Nat
  positive : 0 < width
  descriptor : PhysAddr
  descriptorIova : Iova
  descriptorWidth : Nat
  nonempty : 0 < descriptorWidth
  lock : PhysAddr
  lockWidth : Nat

/-- One active CPU and device. Only the accessed footprint is represented. -/
def platform : Platform where
  archId := .custom "projected"
  memoryModel := .deviceOrdered
  ArchState := Nat
  ControlState := List Op × List Op × Nat × Bool × Bool × Bool
  TlbState := Unit
  PendingState := Unit
  MemoryState := Bool × Bool × Bool × Bool
  DeviceState := Bool × Bool
  IrqState := Bool
  IommuState := Bool
  BusState := Bus

abbrev Snapshot := MachineState platform

def encode (s : State) : Snapshot where
  cpus _ := ⟨s.masks, (s.code, s.irq, s.locks, s.stopping, s.cpuFault, s.served), (), ()⟩
  memory _ := 0
  memorySys := (s.written, s.visible, s.published, s.freed)
  devices _ := (s.resetting, s.dmaFault)
  irq := s.detached
  iommu := s.rights
  bus := s.bus

variable (b : Binding) (regs : Registers) (p : Program)

def decode (s : Snapshot) : State :=
  let c := s.cpus b.cpu
  let (code, irq, locks, stopping, cpuFault, served) := c.control
  let (written, visible, published, freed) := s.memorySys
  let (resetting, dmaFault) := s.devices b.dev
  { code, irq, masks := c.arch, locks, written, visible, published, bus := s.bus,
    stopping, detached := s.irq, resetting, rights := s.iommu, freed, cpuFault, dmaFault, served }

@[simp] theorem decode_encode (s : State) : decode b (encode s) = s := rfl

def region : Allocation platform where
  reclaimed s := (decode b s).freed = true
  overlaps addr n := addr.toNat < b.pa.toNat + b.width ∧ b.pa.toNat < addr.toNat + n

private def mmio (r : Register) : Label :=
  .vis (.mmioWrite b.cpu b.dev (b.bar + r.offset) r.width r.value)

/-- Representative word values. The property observes access footprints only. -/
def issue : Op → Label
  | .lock => .vis (.atomicRMW b.cpu b.lock b.lockWidth 0 1 .acquire)
  | .unlock => .vis (.memWrite b.cpu .atomic b.lock b.lockWidth 0 .release)
  | .write => .vis (.memWrite b.cpu .normal b.descriptor b.descriptorWidth 1 .none)
  | .release => .vis (.fence b.cpu .dmaWmb)
  | .publish | .consume => .vis (.memWrite b.cpu .normal b.pa b.width 1 .none)
  | .read => .vis (.memRead b.cpu .normal b.pa b.width 1 .none)
  | .ring | .notify => mmio b regs.ring
  | .mute => mmio b regs.mute
  | .reset => mmio b regs.reset
  | .mask | .restore | .stop | .drainIrq | .reclaim => .tau

def issued (s : State) : Label :=
  match (s.irq ++ s.code).head? with
  | some op => issue b regs op
  | none => .tau

def response (s t : State) : Label :=
  if s.resetting && !t.resetting then .vis (.dmaCompletion b.dev 0)
  else match s.bus with
  | .posted => .vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)
  | .outstanding => .vis (.dmaWrite b.dev b.iova b.pa b.width)
  | .completed => .vis (.irqRaise b.dev b.vector)
  | .pending => .vis (.irqDeliver b.cpu b.vector)
  | .idle => .tau

def execution : MachineSemantics platform where
  step s l t :=
    let x := decode b s
    (∃ y ∈ cpu p x, l = issued b regs x ∧ t = encode y) ∨
    (∃ y ∈ device p x, l = response b x y ∧ t = encode y)

/-- A schedule selects transitions of the existing execution. It distinguishes
the interrupted program from its handler even for identical memory labels. -/
inductive Action where
  | run (handler : Bool) (op : Op)
  | advance (fromBus : Bus)
  | ack
  deriving DecidableEq

def Action.label : Action → Label
  | .run _ op => issue b regs op
  | .ack => .vis (.dmaCompletion b.dev 0)
  | .advance .posted => .vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)
  | .advance .outstanding => .vis (.dmaWrite b.dev b.iova b.pa b.width)
  | .advance .completed => .vis (.irqRaise b.dev b.vector)
  | .advance .pending => .vis (.irqDeliver b.cpu b.vector)
  | .advance .idle => .tau

def choices (x : State) : List (Action × State) :=
  let front := (x.irq ++ x.code).head?
  let sw := match front with
    | none => []
    | some op => (cpu p x).map fun y => (Action.run (!x.irq.isEmpty) op, y)
  sw ++ (device p x).map fun y =>
    (if x.resetting && !y.resetting then Action.ack else .advance x.bus, y)

theorem choice_step {x y : State} {a : Action} (mem : (a, y) ∈ choices p x) :
    (execution b regs p).step (encode x) (a.label b regs) (encode y) := by
  rcases List.mem_append.mp mem with sw | hw
  · split at sw
    · contradiction
    · rename_i op h
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp sw
      cases eq
      exact Or.inl ⟨y, hz, by simp [issued, h, Action.label], rfl⟩
  · obtain ⟨z, hz, eq⟩ := List.mem_map.mp hw
    cases eq
    refine Or.inr ⟨y, hz, ?_, rfl⟩
    rw [decode_encode, response]
    split <;> cases x.bus <;> rfl

def follows (goal : State → Bool) : List Action → State → Bool
  | [], x => goal x
  | a :: rest, x => (choices p x).any fun (act, y) =>
      decide (act = a) && follows goal rest y

theorem follows_sound {goal : State → Bool} {actions : List Action} {x : State}
    (ok : follows p goal actions x = true) :
    ∃ y, Steps (execution b regs p) (encode x) (actions.map (Action.label b regs)) (encode y) ∧
      goal y = true := by
  induction actions generalizing x with
  | nil => exact ⟨x, .refl _, ok⟩
  | cons a rest ih =>
    obtain ⟨⟨act, y⟩, mem, pass⟩ := List.any_eq_true.mp ok
    obtain ⟨eq, more⟩ := Bool.and_eq_true_iff.mp pass
    obtain rfl := of_decide_eq_true eq
    obtain ⟨z, steps, done⟩ := ih more
    exact ⟨z, .step (choice_step b regs p mem) steps, done⟩

/-- Cut the extracted stream at submission and teardown. Device work and
raise happen while masked. Restore must precede interrupt acceptance. -/
def throughRaise : List Action :=
  let submit := p.foreground.takeWhile (· != .ring) ++ [.ring]
  submit.map (.run false) ++ [.advance .posted, .advance .outstanding, .advance .completed]

def afterRaise : List Action :=
  let rest := (p.foreground.dropWhile (· != .ring)).drop 1
  (rest.takeWhile (· != .stop)).map (.run false) ++ [.advance .pending] ++
    p.handler.map (.run true) ++ (rest.dropWhile (· != .stop)).flatMap fun op =>
      [Action.run false op] ++ if op == .reset then [.ack] else []

def completeCycle : Bool :=
  follows p (fun x => x.bus == .pending && x.masks != 0 &&
    follows p (fun y => y.served && y.freed) (afterRaise p) x) (throughRaise p) (initial p)

theorem completeCycle_sound (ok : completeCycle p = true) :
    ∃ x y, Steps (execution b regs p) (encode (initial p))
        ((throughRaise p).map (Action.label b regs)) (encode x) ∧
      x.bus = .pending ∧ x.masks ≠ 0 ∧
      Steps (execution b regs p) (encode x) ((afterRaise p).map (Action.label b regs)) (encode y) ∧
      y.served = true ∧ y.freed = true := by
  unfold completeCycle at ok
  obtain ⟨x, first, pass⟩ := follows_sound b regs p ok
  obtain ⟨pending, rest⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨y, last, done⟩ := follows_sound b regs p rest
  simp at pending done
  exact ⟨x, y, first, pending.1, pending.2, last, done⟩

private theorem issued_cpu (s : State) : autonomous (issued b regs s) = false := by
  unfold issued
  split
  · rename_i op _
    cases op <;> rfl
  · rfl

private def observation (s t : State) : Label → Prop
  | .vis (.irqDeliver ..) => s.masks = 0 ∧ s.detached = false ∧ s.irq = []
  | .vis (.dmaRead ..) => t.dmaFault = false → s.visible = true
  | _ => True

private theorem response_spec (overlap : PhysAddr → Nat → Prop) {x y : State} (mem : y ∈ device p x) :
    autonomous (response b x y) = true ∧ matchesDevice x y (response b x y) ∧
    (touches { region b with overlaps := overlap } (response b x y) → x.bus = .posted ∨ x.bus = .outstanding) ∧
    observation x y (response b x y) := by
  unfold device at mem
  rcases List.mem_append.mp mem with ack | advance
  · split at ack
    · rename_i h
      obtain rfl := List.mem_singleton.mp ack
      cases p.resetDrains <;> simp [response, h, autonomous, matchesDevice, touches, observation]
    · contradiction
  · cases he : x.bus <;> simp only [he] at advance
    all_goals try contradiction
    all_goals try split at advance
    all_goals try contradiction
    all_goals obtain rfl := List.mem_singleton.mp advance
    all_goals simp [response, he, autonomous, matchesDevice, touches, observation]
    all_goals grind

theorem implementationFor (overlap : PhysAddr → Nat → Prop) :
    ContractSatisfied (execution b regs p) (encode (initial p))
      (software (execution b regs p) (decode b) p { region b with overlaps := overlap }) where
  initPre := rfl
  reachPost _ _ := Iff.rfl
  traceOk _ _ _ := trivial
  stepGuar s _ t _ _ := by
    intro l step source
    rcases step with ⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩
    · refine ⟨Or.inr hy, fun _ => ?_⟩
      by_cases h : (decode b s).irq = []
      · right
        intro empty
        simp [cpu, h, empty] at hy
      · exact Or.inl h
    · exact absurd (response_spec b p overlap hy).1 (by simp [source])

theorem deviceSpecFor (overlap : PhysAddr → Nat → Prop) :
    (hardware (execution b regs p) (encode (initial p)) (decode b) p { region b with overlaps := overlap }).proposition := by
  intro s l t _ step source
  rcases step with ⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩
  · simp [issued_cpu] at source
  · obtain ⟨_, matched, live, _⟩ := response_spec b p overlap hy
    exact ⟨Or.inr ⟨hy, matched⟩, live⟩

theorem implementation :
    ContractSatisfied (execution b regs p) (encode (initial p))
      (software (execution b regs p) (decode b) p (region b)) :=
  implementationFor b regs p (region b).overlaps

theorem device_spec :
    (hardware (execution b regs p) (encode (initial p)) (decode b) p (region b)).proposition :=
  deviceSpecFor b regs p (region b).overlaps

theorem execution_safe {n : Nat} (ok : check p n = true) :
    noAccessAfterFree (execution b regs p) (encode (initial p)) (region b) :=
  verified_implementation _ _ _ _ _ ok (implementation b regs p) ⟨device_spec b regs p, trivial⟩

/-- Single routed vector. Detachment masks the route, while local CPU
masking is tracked separately from the controller. -/
def controller (s : State) : Interrupt.Controller where
  pending d v := d == b.dev && v == b.vector && s.bus == .pending
  inService c := if c == b.cpu && !s.irq.isEmpty then [b.vector] else []
  masks _ _ := s.detached
  routing d v c := d == b.dev && v == b.vector && c == b.cpu
  priority := id

theorem delivery_eligible {s t : Snapshot}
    (hs : (execution b regs p).step s (.vis (.irqDeliver b.cpu b.vector)) t) :
    (decode b s).masks = 0 ∧
    Interrupt.Eligible (controller b (decode b s)) b.cpu b.dev b.vector := by
  rcases hs with ⟨_, _, h, _⟩ | ⟨y, hy, h, _⟩
  · have impossible := issued_cpu b regs (decode b s)
    rw [← h] at impossible
    contradiction
  · obtain ⟨_, matched, _, observed⟩ := response_spec b p (region b).overlaps hy
    rw [← h] at matched observed
    have pending : (decode b s).bus = .pending := matched.1
    obtain ⟨enabled, attached, idle⟩ := observed
    simp [Interrupt.Eligible, controller, pending, enabled, attached, idle]

/-- At every reachable fetch the checked protocol has made the descriptor
visible. A dirty, unpublished fetch would set the sticky DMA fault bit. -/
theorem fetch_visible {n : Nat} (ok : check p n = true) {s t : Snapshot}
    (hr : Reachable (execution b regs p) (encode (initial p)) s)
    (hs : (execution b regs p).step s
      (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t) :
    (decode b s).visible = true := by
  have safe := (reachable_safe _ _ _ _ _ ok
    ⟨implementation b regs p, device_spec b regs p, trivial⟩ t (hr.step hs)).2
  rcases hs with ⟨_, _, h, _⟩ | ⟨y, hy, h, rfl⟩
  · have impossible := issued_cpu b regs (decode b s)
    rw [← h] at impossible
    contradiction
  · have observed := (response_spec b p (region b).overlaps hy).2.2.2
    rw [← h] at observed
    simp [dmaSafe] at safe
    exact observed safe.1

/-- Realize the visibility bit for one descriptor byte on the device memory
fragment. Without propagation the device still observes the previous byte.
This is an existence result, leaving wider stores and lowering external. -/
theorem descriptor_byte {P : Platform} (s : Memory.State P .device) (value : UInt8)
    (clean : s.memorySys.dirty b.cpu = []) (emptyFIFO : s.memorySys.stores b.cpu = [])
    (x : State) :
    ∃ t, Steps (Memory.semantics P .device) s
      (.vis (.memWrite b.cpu .normal b.descriptor 1 value.toUInt64 .none) ::
        if x.visible then [.tau, issue b regs .release] else []) t ∧
      Memory.dmaView t b.descriptor =
        (if x.visible then value else Memory.dmaView s b.descriptor) := by
  cases x.visible with
  | true =>
    obtain ⟨t, steps, visible, _⟩ := Memory.dma_publication s b.cpu b.descriptor value clean emptyFIFO
    exact ⟨t, steps, visible⟩
  | false =>
    refine ⟨Memory.issue s b.cpu b.descriptor value, Steps.single ?_,
      (Memory.dma_pending s b.cpu b.descriptor value).1⟩
    exact Memory.Step.store (dom := .normal) (o := .none) s trivial trivial _ value (by simp)

/-- Every successful existential search yields an actual Core trace. -/
theorem possible_reachable {goal : State → Bool} {n : Nat}
    (found : possible p goal n (initial p) = true) :
    ∃ x, Reachable (execution b regs p) (encode (initial p)) (encode x) ∧ goal x = true := by
  suffices go : ∀ k x, Reachable (execution b regs p) (encode (initial p)) (encode x) →
      possible p goal k x = true →
      ∃ y, Reachable (execution b regs p) (encode (initial p)) (encode y) ∧ goal y = true from
    go n _ (.refl _) found
  intro k
  induction k with
  | zero => exact fun x hr ok => ⟨x, hr, ok⟩
  | succ k ih =>
    intro x hr ok
    rcases Bool.or_eq_true_iff.mp ok with done | more
    · exact ⟨x, hr, done⟩
    obtain ⟨y, mem, rest⟩ := List.any_eq_true.mp more
    refine ih y ?_ rest
    rcases List.mem_append.mp mem with hc | hd
    · exact hr.step (l := issued b regs x) (.inl ⟨y, hc, rfl, rfl⟩)
    · exact hr.step (l := response b x y) (.inr ⟨y, hd, rfl, rfl⟩)

theorem stale_fetch {n : Nat}
    (found : possible p (fun s => s.published && !s.visible && s.bus == .posted)
      n (initial p) = true) :
    ∃ x t, Reachable (execution b regs p) (encode (initial p)) (encode x) ∧
      x.published = true ∧ x.visible = false ∧
      (execution b regs p).step (encode x)
        (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t := by
  obtain ⟨x, hr, bad⟩ := possible_reachable b regs p found
  simp at bad
  obtain ⟨⟨pub, hidden⟩, posted⟩ := bad
  let y := { x with bus := Bus.outstanding, dmaFault := x.dmaFault || x.freed || !x.visible }
  refine ⟨x, encode y, hr, pub, hidden, Or.inr ⟨y, ?_, ?_, rfl⟩⟩
  · simp [device, posted, y]
  · simp [response, posted, y]

theorem lateWriteFor (overlap : PhysAddr → Nat → Prop) (hit : overlap b.pa b.width)
    {n : Nat}
    (found : possible p (fun s => s.freed && s.bus == .outstanding)
      n (initial p) = true) :
    ¬ noAccessAfterFree (execution b regs p) (encode (initial p)) { region b with overlaps := overlap } := by
  obtain ⟨x, hr, bad⟩ := possible_reachable b regs p found
  simp at bad
  obtain ⟨freed, pending⟩ := bad
  let y := { x with bus := Bus.completed, dmaFault := x.dmaFault || x.freed }
  intro safe
  apply safe (encode x) hr freed (.vis (.dmaWrite b.dev b.iova b.pa b.width)) (encode y)
  · exact Or.inr ⟨y, by simp [device, pending, y], by simp [response, pending, y], rfl⟩
  · exact hit

theorem late_write {n : Nat}
    (found : possible p (fun s => s.freed && s.bus == .outstanding)
      n (initial p) = true) :
    ¬ noAccessAfterFree (execution b regs p) (encode (initial p)) (region b) :=
  lateWriteFor b regs p (region b).overlaps
    ⟨Nat.lt_add_of_pos_right b.positive, Nat.lt_add_of_pos_right b.positive⟩ found

end Solver.Machine.Transaction
