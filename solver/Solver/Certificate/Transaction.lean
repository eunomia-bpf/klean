import Solver.EndToEnd.Projection

/-! A single coherent allocation, one outstanding transaction, one foreground
continuation and a non-nesting completion handler. The device can advance
between instructions, including while the CPU masks interrupts. -/
namespace Solver.Machine.Transaction
open Solver.Core Solver.EndToEnd

inductive Op where
  | mask | lock | unlock | restore | write | release | publish | ring
  | read | consume | stop | mute | drainIrq | notify | reset | reclaim
  deriving DecidableEq, Repr

structure Program where
  foreground : List Op
  handler : List Op
  releaseOrders : Bool
  resetDrains : Bool
  deriving Repr

inductive Bus where
  | idle | posted | outstanding | completed | pending
  deriving DecidableEq, Repr

structure State where
  code : List Op
  irq : List Op := []
  masks : Nat := 0
  locks : Nat := 0
  written : Bool := false
  visible : Bool := false
  published : Bool := false
  bus : Bus := .idle
  stopping : Bool := false
  detached : Bool := false
  resetting : Bool := false
  rights : Bool := true
  freed : Bool := false
  cpuFault : Bool := false
  dmaFault : Bool := false
  served : Bool := false
  deriving Repr

def initial (p : Program) : State := { code := p.foreground }

def cpuSafe (s : State) : Bool :=
  !s.cpuFault && (!s.freed ||
    ((s.code.isEmpty && s.irq.isEmpty) && s.stopping && s.detached && s.locks == 0 && s.masks == 0))

def dmaSafe (s : State) : Bool :=
  !s.dmaFault && (!s.freed || (!s.rights && s.bus == .idle))

private def execute (p : Program) (inIrq : Bool) (s : State) : Op → State
  | .mask => { s with masks := s.masks + 1 }
  | .lock => { s with locks := s.locks + 1, cpuFault := s.cpuFault || s.masks == 0 }
  | .unlock => { s with locks := s.locks - 1, cpuFault := s.cpuFault || s.locks == 0 }
  | .restore => { s with masks := s.masks - 1, cpuFault := s.cpuFault || s.masks == 0 }
  | .write => { s with written := true, visible := false
                       cpuFault := s.cpuFault || s.freed || s.stopping || s.locks == 0 }
  | .release => { s with visible := s.written && p.releaseOrders }
  | .publish => { s with published := true, dmaFault := s.dmaFault || !s.visible
                         cpuFault := s.cpuFault || s.freed || s.locks == 0 }
  | .ring => { s with bus := .posted, dmaFault := s.dmaFault || !s.published || !s.rights }
  | .read => { s with cpuFault := s.cpuFault || s.freed || (inIrq && s.locks == 0) }
  | .consume => { s with served := s.served || inIrq
                         cpuFault := s.cpuFault || s.freed || (inIrq && s.locks == 0) }
  | .stop => { s with stopping := true }
  -- A mask write need not cancel an already raised interrupt. A second
  -- doorbell for the same producer index adds no new request.
  | .mute | .notify => s
  | .drainIrq => { s with detached := true }
  | .reset => { s with resetting := true }
  | .reclaim => { s with freed := true, cpuFault := s.cpuFault || s.freed }

def cpu (p : Program) (s : State) : List State :=
  if s.resetting then [] else
  match s.irq, s.code with
  | op :: tail, _ => [execute p true { s with irq := tail } op]
  | [], op :: tail => [execute p false { s with code := tail } op]
  | [], [] => []

/-- Reset acknowledgement is separate from the command write. An interrupt
can be raised while masked. Detachment prevents delivery, not DMA. -/
def device (p : Program) (s : State) : List State :=
  let ack := if s.resetting then
      [if p.resetDrains then { s with resetting := false, rights := false, bus := .idle }
       else { s with resetting := false }]
    else []
  ack ++ match s.bus with
  | .idle => []
  | .posted => [{ s with bus := .outstanding, dmaFault := s.dmaFault || s.freed || !s.visible }]
  | .outstanding => [{ s with bus := .completed, dmaFault := s.dmaFault || s.freed }]
  | .completed => [{ s with bus := .pending }]
  | .pending =>
    if s.masks == 0 && !s.detached && s.irq.isEmpty then
      [{ s with irq := p.handler, bus := .idle }]
    else []

def next (p : Program) (s : State) := cpu p s ++ device p s

def check (p : Program) (n : Nat) : Bool :=
  replay (next p) cpuSafe n (initial p) && replay (next p) dmaSafe n (initial p)

/-- Non-vacuity and mutation witnesses. Only a path reaching the requested
state can succeed, regardless of the search depth. -/
def possible (p : Program) (goal : State → Bool) : Nat → State → Bool
  | 0, s => goal s
  | n+1, s => goal s || (next p s).any (possible p goal n)

/-- Physical overlap is supplied for the tracked allocation. CPU and device
accesses use the same PA predicate, independently of VA and IOVA. -/
structure Allocation (P : Platform) where
  reclaimed : MachineState P → Prop
  overlaps : PhysAddr → Nat → Prop

def touches {P : Platform} (a : Allocation P) : Label → Prop
  | .vis (.memRead _ _ pa n ..) | .vis (.memWrite _ _ pa n ..)
  | .vis (.atomicRMW _ pa n ..) | .vis (.dmaRead _ _ pa n)
  | .vis (.dmaWrite _ _ pa n) => a.overlaps pa n
  | _ => False

variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)
  (read : MachineState P → State) (p : Program) (a : Allocation P)

def autonomous : Label → Bool
  | .vis (.dmaRead ..) | .vis (.dmaWrite ..) | .vis (.dmaCompletion ..)
  | .vis (.irqRaise ..) | .vis (.irqDeliver ..) | .vis (.iommuInvalidate ..) => true
  | _ => false

/-- Software refinement includes path selection, aliasing, interrupt save
and restore, publication order and the correspondence of projected effects.
Unobserved steps must preserve the entire projection. -/
def software : Contract P where
  pre s := read s = initial p
  post s := a.reclaimed s ↔ (read s).freed = true
  rely _ _ := True
  guarantee s t := ∀ l, M.step s l t → autonomous l = false →
    (read t = read s ∨ read t ∈ cpu p (read s)) ∧
    (touches a l → (read s).irq ≠ [] ∨ (read s).code ≠ [])
  traceSafe _ := True

/-- Only a completion can acknowledge reset. A raised interrupt remains
pending until a separate delivery step enters the handler. -/
def matchesDevice (s t : State) : Label → Prop
  | .vis (.dmaRead ..) => s.bus = .posted ∧ t.bus = .outstanding
  | .vis (.dmaWrite ..) => s.bus = .outstanding ∧ t.bus = .completed
  | .vis (.irqRaise ..) => s.bus = .completed ∧ t.bus = .pending
  | .vis (.irqDeliver ..) => s.bus = .pending ∧ t.bus = .idle
  | .vis (.dmaCompletion ..) => s.resetting = true ∧ t.resetting = false
  | _ => False

def hardware : Assumption :=
  ⟨"coherent allocation, posted writes, reset acknowledgement and interrupt routing",
   .deviceSpec, ∀ s l t, Reachable M init s → M.step s l t → autonomous l = true →
     (read t = read s ∨ (read t ∈ device p (read s) ∧ matchesDevice (read s) (read t) l)) ∧
     (touches a l → (read s).bus = .posted ∨ (read s).bus = .outstanding)⟩

def residual : List Assumption :=
  [requiresContract M init "projected software effects" (software M read p a),
   hardware M init read p a]

def projection : Projection M init State (residual M init read p a) where
  read := read
  start := initial p
  next := next p
  initial h := h.1.initPre
  frame h s l t hr hs := by
    cases he : autonomous l with
    | false =>
      exact (h.1.stepGuar s l t hr hs l hs he).1.imp_right
        (fun x => List.mem_append_left _ x)
    | true =>
      exact (h.2.1 s l t hr hs he).1.imp_right (fun x => List.mem_append_right _ x.1)

theorem reachable_safe {n : Nat} (ok : check p n = true)
    (h : AllAssumptionsHold (residual M init read p a)) :
    ∀ s, Reachable M init s → cpuSafe (read s) = true ∧ dmaSafe (read s) = true :=
  (projection M init read p a).compose cpuSafe dmaSafe n
    (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2 h

def noAccessAfterFree : Prop :=
  ∀ s, Reachable M init s → a.reclaimed s → ∀ l t, M.step s l t → ¬ touches a l

theorem driver_no_access_after_free {n : Nat} (ok : check p n = true)
    (h : AllAssumptionsHold (residual M init read p a)) :
    noAccessAfterFree M init a := by
  intro s hr freed l t hs access
  have hf := (h.1.reachPost s hr).mp freed
  obtain ⟨hc, hd⟩ := reachable_safe M init read p a ok h s hr
  cases he : autonomous l with
  | false =>
    have live := (h.1.stepGuar s l t hr hs l hs he).2 access
    simp [cpuSafe, hf] at hc
    obtain ⟨_, ⟨⟨⟨⟨⟨code, irq⟩, _⟩, _⟩, _⟩, _⟩⟩ := hc
    exact live.elim (fun ne => ne irq) (fun ne => ne code)
  | true =>
    have live := (h.2.1 s l t hr hs he).2 access
    simp [dmaSafe, hf] at hd
    simp [hd.2.2] at live

theorem verified_implementation {n : Nat} (ok : check p n = true)
    (sat : ContractSatisfied M init (software M read p a))
    (h : AllAssumptionsHold [hardware M init read p a]) :
    noAccessAfterFree M init a :=
  discharge (name := "projected software effects")
    (driver_no_access_after_free M init read p a ok) sat h

end Solver.Machine.Transaction
