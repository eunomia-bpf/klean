import Solver.Core

/-! Byte-access ordering fragment. Instruction issue order comes from the
frontend. Translation, wider accesses, cache attributes, device register
effects and the mapping of source barriers to instructions require separate
refinement. A compiler barrier alone imposes no hardware drain. -/
namespace Solver.Machine.Memory
open Solver.Core

inductive MemoryModel where
  | sequential (cpu : CpuId)
  | sc
  | x86Tso
  | device
  deriving DecidableEq

def MemoryModel.kind : MemoryModel → MemoryModelKind
  | .sequential _ => .sequential
  | .sc => .sc
  | .x86Tso => .x86Tso
  | .device => .deviceOrdered

def MemoryModel.online (m : MemoryModel) (c : CpuId) : Prop :=
  match m with
  | .sequential only => c = only
  | _ => True

abbrev Write := PhysAddr × UInt8

structure Queues where
  stores : CpuId → List Write
  dirty : CpuId → List PhysAddr
  visible : PhysicalMemory
  posted : DeviceId → List Write
  readback : DeviceId → PhysAddr → Bool

def empty (ram : PhysicalMemory) (readback : DeviceId → PhysAddr → Bool) : Queues :=
  ⟨fun _ => [], fun _ => [], ram, fun _ => [], readback⟩

def platform (P : Platform) (m : MemoryModel) : Platform :=
  { P with MemoryState := Queues, memoryModel := m.kind }

def put {α β : Type} [DecidableEq α] (f : α → β) (i : α) (x : β) : α → β :=
  fun j => if j = i then x else f j

variable {P : Platform} {m : MemoryModel}
abbrev State (P : Platform) (m : MemoryModel) := MachineState (platform P m)

/-- Oldest first, so the last matching store wins. -/
def read (s : State P m) (c : CpuId) (a : PhysAddr) : UInt8 :=
  if m = .x86Tso then
    (s.memorySys.stores c).foldl (fun b w => if w.1 = a then w.2 else b) (s.memory a)
  else s.memory a

def commit (s : State P m) (c : CpuId) (a : PhysAddr) (b : UInt8) : State P m :=
  let q : Queues := s.memorySys
  let q' := if m = .device then { q with dirty := put q.dirty c (a :: q.dirty c) } else q
  { s with memory := put s.memory a b, memorySys := q' }

def issue (s : State P m) (c : CpuId) (a : PhysAddr) (b : UInt8) : State P m :=
  let q : Queues := s.memorySys
  if m = .x86Tso then
    { s with memorySys := { q with stores := put q.stores c (q.stores c ++ [(a,b)]) } }
  else commit s c a b

def dmaView (s : State P m) : PhysicalMemory :=
  if m = .device then s.memorySys.visible else s.memory

def loadOrder : AccessDomain → MemOrder → Prop
  | .normal, .none | .atomic, .relaxed | .atomic, .acquire | .atomic, .seqCst => True
  | _, _ => False

def storeOrder : AccessDomain → MemOrder → Prop
  | .normal, .none | .atomic, .relaxed | .atomic, .release | .atomic, .seqCst => True
  | _, _ => False

/-- Full CPU fences wait for this CPU's FIFO. Outbound DMA publication
waits for dirty bytes. Readback is addressed and cannot be a bare fence. -/
def fenceReady (q : Queues) (c : CpuId) : MemOrder → Prop
  | .compilerBarrier | .acquire | .release | .acqRel => True
  | .seqCst | .smpMb | .hwFence | .mfence => q.stores c = []
  | .dmaWmb => q.stores c = [] ∧ q.dirty c = []
  | _ => False

/-- LOCK is an indivisible update. This fragment uses the same strong
implementation for LLVM RMWs, retaining their distinct source order tags. -/
def rmwOrder : MemOrder → Prop
  | .locked | .relaxed | .acquire | .release | .acqRel | .seqCst => True
  | _ => False

inductive Step (P : Platform) (m : MemoryModel) : State P m → Label → State P m → Prop where
  | load (s : State P m) (onCPU : m.online c) (ok : loadOrder dom o) (a : PhysAddr) :
      Step P m s (.vis (.memRead c dom a 1 (read s c a).toUInt64 o)) s
  | store (s : State P m) (onCPU : m.online c) (ok : storeOrder dom o)
      (a : PhysAddr) (b : UInt8) (drain : o = .seqCst → s.memorySys.stores c = []) :
      Step P m s (.vis (.memWrite c dom a 1 b.toUInt64 o))
        (if o = .seqCst then commit s c a b else issue s c a b)
  | propagate (s : State P m) (tso : m = .x86Tso)
      (fifo : s.memorySys.stores c = (a,b) :: tail) :
      Step P m s .tau { s with memory := put s.memory a b, memorySys :=
        { s.memorySys with stores := put s.memorySys.stores c tail } }
  | rmw (s : State P m) (onCPU : m.online c) (ok : rmwOrder o)
      (a : PhysAddr) (b : UInt8) (drain : s.memorySys.stores c = []) :
      Step P m s (.vis (.atomicRMW c a 1 (s.memory a).toUInt64 b.toUInt64 o)) (commit s c a b)
  | fence (s : State P m) (onCPU : m.online c) (ready : fenceReady s.memorySys c o) :
      Step P m s (.vis (.fence c o)) s
  | publish (s : State P m) (dev : m = .device)
      (dirty : s.memorySys.dirty c = pre ++ a :: post) :
      Step P m s .tau { s with memorySys := { s.memorySys with
        dirty := put s.memorySys.dirty c (pre ++ post)
        visible := put s.memorySys.visible a (s.memory a) } }
  | postWrite (s : State P m) (dev : m = .device) (onCPU : m.online c)
      (d : DeviceId) (a : PhysAddr) (b : UInt8) :
      Step P m s (.vis (.mmioWrite c d a 1 b.toUInt64)) { s with memorySys :=
        { s.memorySys with posted := put s.memorySys.posted d (s.memorySys.posted d ++ [(a,b)]) } }
  | complete (s : State P m) (dev : m = .device) (fifo : s.memorySys.posted d = w :: tail) :
      Step P m s .tau { s with memorySys :=
        { s.memorySys with posted := put s.memorySys.posted d tail } }
  | mmioRead (s : State P m) (dev : m = .device) (onCPU : m.online c)
      (d : DeviceId) (a : PhysAddr) (b : UInt8)
      (drain : s.memorySys.readback d a = true → s.memorySys.posted d = []) :
      Step P m s (.vis (.mmioRead c d a 1 b.toUInt64)) s

def semantics (P : Platform) (m : MemoryModel) : MachineSemantics (platform P m) :=
  ⟨Step P m⟩

theorem sc_visible (s : State P .sc) (c j : CpuId) (a : PhysAddr) (b : UInt8) :
    read (issue s c a b) j a = b := by
  simp [read, issue, commit, put]

theorem tso_forward (s : State P .x86Tso) (c : CpuId) (a : PhysAddr) (b : UInt8) :
    read (issue s c a b) c a = b ∧ (issue s c a b).memory = s.memory := by
  simp [read, issue, put, List.foldl_append]

theorem tso_other (s : State P .x86Tso) (c j : CpuId) (a : PhysAddr) (b : UInt8)
    (other : j ≠ c) : read (issue s c a b) j a = read s j a := by
  simp [read, issue, put, other]

theorem dma_pending (s : State P .device) (c : CpuId) (a : PhysAddr) (b : UInt8) :
    dmaView (issue s c a b) a = dmaView s a ∧
    ¬ fenceReady (issue s c a b).memorySys c .dmaWmb ∧
    fenceReady (issue s c a b).memorySys c .compilerBarrier := by
  simp [dmaView, issue, commit, put, fenceReady]

theorem readback_drained {s t : State P .device} {c d a w b}
    (h : (semantics P .device).step s (.vis (.mmioRead c d a w b)) t)
    (flush : s.memorySys.readback d a = true) :
    s.memorySys.posted d = [] := by
  cases h with
  | mmioRead _ _ _ _ _ _ drain => exact drain flush

/-- A compiler barrier leaves a store buffered. A second CPU may still
observe the initial byte, while an MFENCE or locked update must wait. -/
theorem tso_buffered_trace (s : State P .x86Tso) (c j : CpuId) (other : j ≠ c)
    (a : PhysAddr) (b : UInt8) (clean : s.memorySys.stores j = []) :
    ∃ t, Steps (semantics P .x86Tso) s
      [.vis (.memWrite c .normal a 1 b.toUInt64 .none), .vis (.fence c .compilerBarrier),
       .vis (.memRead j .normal a 1 (s.memory a).toUInt64 .none)] t ∧
      ¬ fenceReady t.memorySys c .mfence ∧ t.memorySys.stores c ≠ [] := by
  let t := issue s c a b
  have stale : read t j a = s.memory a := by
    rw [show t = issue s c a b from rfl, tso_other _ _ _ _ _ other]
    simp [read, clean]
  refine ⟨t, ?_, by simp [t, issue, put, fenceReady]⟩
  have load : (semantics P .x86Tso).step t
      (.vis (.memRead j .normal a 1 (s.memory a).toUInt64 .none)) t := by
    rw [← stale]
    exact Step.load (c := j) (dom := .normal) (o := .none) t trivial trivial a
  exact Steps.step (Step.store (c := c) (dom := .normal) (o := .none) s trivial trivial a b (by simp))
    (Steps.step (Step.fence (c := c) (o := .compilerBarrier) t trivial trivial) (Steps.single load))

/-- Descriptor publication and completion of posted register writes are
independent. A completed readback can leave the DMA view unchanged. -/
theorem readback_without_publication (s : State P .device) (c : CpuId) (d : DeviceId)
    (a reg : PhysAddr) (b result : UInt8) (drained : s.memorySys.posted d = []) :
    ∃ t, Steps (semantics P .device) s
      [.vis (.memWrite c .normal a 1 b.toUInt64 .none),
       .vis (.mmioRead c d reg 1 result.toUInt64)] t ∧
      dmaView t a = dmaView s a ∧ ¬ fenceReady t.memorySys c .dmaWmb := by
  let t := issue s c a b
  have pending := dma_pending s c a b
  refine ⟨t, ?_, pending.1, pending.2.1⟩
  exact Steps.step (Step.store (c := c) (dom := .normal) (o := .none) s trivial trivial a b (by simp))
    (Steps.single (Step.mmioRead (c := c) t rfl trivial d reg result (fun _ => drained)))

/-- Publishing the dirty byte enables the outbound barrier. The barrier
does not require unrelated posted register writes to complete. -/
theorem dma_publication (s : State P .device) (c : CpuId) (a : PhysAddr) (b : UInt8)
    (clean : s.memorySys.dirty c = []) (emptyFIFO : s.memorySys.stores c = []) :
    ∃ t, Steps (semantics P .device) s
      [.vis (.memWrite c .normal a 1 b.toUInt64 .none), .tau, .vis (.fence c .dmaWmb)] t ∧
      dmaView t a = b ∧ t.memorySys.posted = s.memorySys.posted := by
  let u := issue s c a b
  have hd : u.memorySys.dirty c = [] ++ a :: [] := by
    simp [u, issue, commit, put, clean]
  let t : State P .device := { u with memorySys := { u.memorySys with
    dirty := put u.memorySys.dirty c []
    visible := put u.memorySys.visible a (u.memory a) } }
  have ready : fenceReady t.memorySys c .dmaWmb := by
    simp [t, u, fenceReady, put, issue, commit, emptyFIFO]
  refine ⟨t, ?_, by simp [dmaView, t, u, put, issue, commit]⟩
  exact Steps.step (Step.store (c := c) (dom := .normal) (o := .none) s trivial trivial a b (by simp))
    (Steps.step (Step.publish u rfl hd) (Steps.single (Step.fence t trivial ready)))

end Solver.Machine.Memory
