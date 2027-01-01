import Solver.Core

/-! Routed, maskable interrupts. A vector has one pending bit per source.
Higher numeric priority wins, with nondeterministic ties. -/
namespace Solver.Machine.Interrupt
open Solver.Core

structure Controller where
  pending : DeviceId → Nat → Bool
  inService : CpuId → List Nat
  masks : CpuId → Nat → Bool
  routing : DeviceId → Nat → CpuId → Bool
  priority : Nat → Nat

def platform (P : Platform) : Platform := { P with IrqState := Controller }

variable {P : Platform}

/-- Entry saves the interrupted continuation, and return restores it, according
to the architecture. Enable and instruction shadow are independent inputs. -/
structure Ports (P : Platform) where
  cpuCount : Nat
  enabled : CpuState (platform P) → Bool
  shadow : CpuState (platform P) → Bool
  enter : Nat → CpuState (platform P) → CpuState (platform P)
  resume : Nat → CpuState (platform P) → CpuState (platform P)

def Controller.raise (q : Controller) (d : DeviceId) (v : Nat) : Controller :=
  { q with pending := fun x y => (x == d && y == v) || q.pending x y }

def Eligible (q : Controller) (c : CpuId) (d : DeviceId) (v : Nat) : Prop :=
  q.pending d v = true ∧ q.routing d v c = true ∧ q.masks c v = false ∧
  ∀ w ∈ q.inService c, q.priority w < q.priority v

def Deliverable (ports : Ports P) (s : MachineState (platform P))
    (c : CpuId) (d : DeviceId) (v : Nat) : Prop :=
  c < ports.cpuCount ∧ ports.enabled (s.cpus c) = true ∧ ports.shadow (s.cpus c) = false ∧
  Eligible s.irq c d v ∧ ∀ x w, Eligible s.irq c x w → s.irq.priority w ≤ s.irq.priority v

def switch (s : MachineState (platform P)) (c : CpuId)
    (cpu : CpuState (platform P)) (stack : List Nat) : MachineState (platform P) :=
  { s with cpus := fun i => if i = c then cpu else s.cpus i
           irq := { s.irq with inService := fun i => if i = c then stack else s.irq.inService i } }

def deliver (ports : Ports P) (s : MachineState (platform P))
    (c : CpuId) (d : DeviceId) (v : Nat) : MachineState (platform P) :=
  let t := switch s c (ports.enter v (s.cpus c)) (v :: s.irq.inService c)
  { t with irq := { t.irq with pending := fun x y =>
      if x = d ∧ y = v then false else s.irq.pending x y } }

inductive Step (ports : Ports P) :
    MachineState (platform P) → Label → MachineState (platform P) → Prop where
  | raise (s : MachineState (platform P)) (d v : Nat) :
      Step ports s (.vis (.irqRaise d v)) { s with irq := Controller.raise s.irq d v }
  | deliverIRQ (h : Deliverable ports s c d v) :
      Step ports s (.vis (.irqDeliver c v)) (deliver ports s c d v)
  | returnIRQ (s : MachineState (platform P)) (c v : Nat) (rest : List Nat)
      (online : c < ports.cpuCount) (top : s.irq.inService c = v :: rest) :
      Step ports s (.vis (.irqReturn c v)) (switch s c (ports.resume v (s.cpus c)) rest)

def semantics (ports : Ports P) : MachineSemantics (platform P) := ⟨Step ports⟩

variable {p : Ports P} {s t : MachineState (platform P)} {c d v : Nat}

theorem raise_pending (h : (semantics p).step s (.vis (.irqRaise d v)) t) :
    t.irq.pending d v = true ∧ t.cpus = s.cpus ∧ t.irq.inService = s.irq.inService := by
  cases h
  simp [Controller.raise]

theorem delivery_requires (h : (semantics p).step s (.vis (.irqDeliver c v)) t) :
    ∃ src, Deliverable p s c src v ∧ t.irq.pending src v = false ∧
      t.irq.inService c = v :: s.irq.inService c := by
  cases h with
  | deliverIRQ hd => exact ⟨_, hd, by simp [deliver, switch]⟩

/-- Masking, disabled acceptance and an instruction shadow prevent
delivery without preventing the source from setting its pending bit. -/
theorem blocked_raise (p : Ports P) (s : MachineState (platform P)) (c d v : Nat)
    (blocked : s.irq.masks c v = true ∨ p.enabled (s.cpus c) = false ∨
      p.shadow (s.cpus c) = true) :
    ∃ t, (semantics p).step s (.vis (.irqRaise d v)) t ∧ t.irq.pending d v = true ∧
      ∀ u, ¬ (semantics p).step t (.vis (.irqDeliver c v)) u := by
  refine ⟨_, Step.raise s d v, by simp [Controller.raise], ?_⟩
  intro u h
  obtain ⟨_, ⟨_, enabled, clear, ⟨_, _, unmasked, _⟩, _⟩, _⟩ := delivery_requires h
  simp only [Controller.raise] at enabled clear unmasked
  grind

/-- The same CPU can leave normal execution even on a uniprocessor. -/
theorem up_reentrant (one : p.cpuCount = 1) (normal : s.irq.inService c = [])
    (hd : Deliverable p s c d v) :
    c = 0 ∧ ∃ t, (semantics p).step s (.vis (.irqDeliver c v)) t ∧
      t.irq.inService c = [v] := by
  have hc := hd.1
  rw [one] at hc
  change c < 1 at hc
  exact ⟨by omega, _, Step.deliverIRQ hd, by simp [deliver, switch, normal]⟩

theorem delivery_frames_other (h : (semantics p).step s (.vis (.irqDeliver c v)) t)
    {other : CpuId} (hne : other ≠ c) :
    t.cpus other = s.cpus other ∧ t.irq.inService other = s.irq.inService other := by
  cases h
  simp [deliver, switch, hne]

theorem return_restores_stack (h : (semantics p).step s (.vis (.irqReturn c v)) t) :
    s.irq.inService c = v :: t.irq.inService c := by
  cases h with
  | returnIRQ _ _ _ _ top => simpa [switch] using top

/-- Intervening execution may run on other CPUs or nest on this one.
Once the delivered stack is restored, returning pops just this frame.
No restoration of shared memory or device state follows from this. -/
theorem resume_after {u : MachineState (platform P)}
    (entry : Step p s (.vis (.irqDeliver c v)) t)
    (balanced : u.irq.inService c = t.irq.inService c) :
    ∃ w, Step p u (.vis (.irqReturn c v)) w ∧
      w.irq.inService c = s.irq.inService c ∧
      (∀ j, j ≠ c → w.irq.inService j = u.irq.inService j ∧ w.cpus j = u.cpus j) ∧
      w.memorySys = u.memorySys ∧ w.bus = u.bus := by
  obtain ⟨_, ready, _, pushed⟩ := delivery_requires entry
  refine ⟨_, Step.returnIRQ u c v _ ready.1 (balanced.trans pushed), ?_, ?_, rfl, rfl⟩
  · simp [switch]
  · intro j other
    simp [switch, other]

/-- A second request can arrive during service, but cannot reenter
the same vector on this CPU. Another CPU has its own service stack. -/
theorem pending_during_service (p : Ports P) (s : MachineState (platform P))
    (c d v : Nat) (active : v ∈ s.irq.inService c) :
    ∃ t, (semantics p).step s (.vis (.irqRaise d v)) t ∧ t.irq.pending d v = true ∧
      ∀ u w, (semantics p).step t (.vis (.irqDeliver c w)) u →
        s.irq.priority v < s.irq.priority w := by
  refine ⟨_, Step.raise s d v, by simp [Controller.raise], ?_⟩
  intro u w hw
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, higher⟩, _⟩, _⟩ := delivery_requires hw
  exact higher v active

/-- Controller transitions cannot commit a suspended store or publish
a dirty byte. Both queues belong to the memory system across nesting. -/
theorem memory_frame {l : Label} (h : Step p s l t) :
    t.memory = s.memory ∧ t.memorySys = s.memorySys := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem non_memory {e : Event} (h : Step p s (.vis e) t) : e.category ≠ .cpuMem := by
  cases h <;> exact fun h => nomatch h

/-- Track just the frames pushed during a local execution interval.
Returning through the interrupted caller's own frame fails the check.
Remote deliveries and pending requests leave the local stack alone. -/
def track (cpu : CpuId) (stack : List Nat) : Label → Option (List Nat)
  | .vis (.irqDeliver j w) => some (if j = cpu then w :: stack else stack)
  | .vis (.irqReturn j w) =>
    if j ≠ cpu then some stack else
      match stack with
      | [] => none
      | v :: rest => if w = v then some rest else none
  | _ => some stack

theorem track_step {l : Label} (hs : Step p s l t) (cpu : CpuId)
    {stack base next : List Nat} (start : s.irq.inService cpu = stack ++ base)
    (ok : track cpu stack l = some next) :
    t.irq.inService cpu = next ++ base := by
  cases hs with
  | raise => simp [track] at ok; exact ok ▸ start
  | @deliverIRQ j _ _ _ =>
    by_cases eq : j = cpu
    · subst j
      simp [track] at ok
      simp [deliver, switch, start, ← ok]
    · simp [track, eq] at ok
      simp [deliver, switch, Ne.symm eq, start, ok]
  | returnIRQ j w rest _ top =>
    by_cases eq : j = cpu
    · subst j
      cases stack <;> simp [track] at ok
      simp [switch]
      simp [top] at start
      exact start.2.trans (by rw [ok.2])
    · simp [track, eq] at ok
      simp [switch, Ne.symm eq, start, ok]

private theorem balanced_projection {M : MachineSemantics (platform P)} (ports : Ports P)
    (frame : ∀ u l w, M.step u l w → (∃ z, Step ports u l z ∧ w.irq = z.irq) ∨
      (w.irq.inService = u.irq.inService ∧ ∀ cpu stack, track cpu stack l = some stack))
    {ending : List Nat}
    {tr : Trace} (run : Steps M s tr t) (cpu : CpuId)
    (ok : tr.foldlM (track cpu) [] = some ending) :
    t.irq.inService cpu = ending ++ s.irq.inService cpu := by
  suffices aux : ∀ stack base, s.irq.inService cpu = stack ++ base →
      tr.foldlM (track cpu) stack = some ending → t.irq.inService cpu = ending ++ base from
    aux [] _ rfl ok
  clear ok
  induction run with
  | refl => simp_all
  | @step u w _ l tr hs _ ih =>
    intro stack base start h
    cases he : track cpu stack l with
    | none => simp [List.foldlM_cons, he] at h
    | some next =>
      apply ih next base _ (by simpa [List.foldlM_cons, he] using h)
      rcases frame u l w hs with ⟨z, irq, eq⟩ | ⟨same, skip⟩
      · rw [eq]
        exact track_step irq cpu start he
      · rw [skip] at he
        rw [same, start, Option.some.inj he]

def StackFrame (ports : Ports P) (M : MachineSemantics (platform P)) : Prop :=
  ∀ u l w, M.step u l w → Step ports u l w ∨
    (w.irq.inService = u.irq.inService ∧ ∀ cpu stack, track cpu stack l = some stack)

theorem tracked_interval {M : MachineSemantics (platform P)} (ports : Ports P)
    (frame : StackFrame ports M) {ending : List Nat}
    {tr : Trace} (run : Steps M s tr t) (cpu : CpuId)
    (ok : tr.foldlM (track cpu) [] = some ending) :
    t.irq.inService cpu = ending ++ s.irq.inService cpu := by
  refine balanced_projection ports ?_ run cpu ok
  intro u l w h
  exact (frame u l w h).imp_left fun irq => ⟨w, irq, rfl⟩

theorem balanced_interval {M : MachineSemantics (platform P)} (ports : Ports P)
    (frame : StackFrame ports M) {tr : Trace} (run : Steps M s tr t) (cpu : CpuId)
    (ok : tr.foldlM (track cpu) [] = some []) :
    t.irq.inService cpu = s.irq.inService cpu :=
  tracked_interval ports frame run cpu ok

/-- During a balanced interval the entry stack is a suffix at every
suspension point. The trace determines the exact intervening handlers. -/
def Suspensions (M : MachineSemantics (platform P)) (s : MachineState (platform P))
    (cpu : CpuId) (tr : Trace) : Prop :=
  ∀ pre post mid, tr = pre ++ post → Steps M s pre mid →
    ∃ stack, pre.foldlM (track cpu) [] = some stack ∧
      mid.irq.inService cpu = stack ++ s.irq.inService cpu ∧
      post.foldlM (track cpu) stack = some []

private theorem suspensions_of_tracked {M : MachineSemantics (platform P)} {tr : Trace}
    (tracked : ∀ {pre mid stack}, Steps M s pre mid → pre.foldlM (track c) [] = some stack →
      mid.irq.inService c = stack ++ s.irq.inService c)
    (ok : tr.foldlM (track c) [] = some []) : Suspensions M s c tr := by
  rintro pre post mid rfl run
  rw [List.foldlM_append] at ok
  cases h : pre.foldlM (track c) [] with
  | none => simp [h] at ok
  | some stack => exact ⟨stack, rfl, tracked run h, by simpa [h] using ok⟩

theorem balanced_prefix {M : MachineSemantics (platform P)} (ports : Ports P)
    (frame : StackFrame ports M) {tr : Trace} {cpu : CpuId}
    (ok : tr.foldlM (track cpu) [] = some []) : Suspensions M s cpu tr :=
  suspensions_of_tracked (fun run h => tracked_interval ports frame run cpu h) ok

/-- Selected effects must run at the original interrupt depth. Nested
handlers may run between them. Task identity requires a scheduler binding. -/
def atBase (cpu : CpuId) (selected : Label → Bool) (stack : List Nat) (l : Label) :
    Option (List Nat) :=
  if selected l && !stack.isEmpty then none else track cpu stack l

theorem atBase_sound {cpu : CpuId} {selected : Label → Bool} {tr : Trace}
    {stack last : List Nat} (ok : tr.foldlM (atBase cpu selected) stack = some last) :
    tr.foldlM (track cpu) stack = some last ∧
    ∀ pre l post, tr = pre ++ l :: post → selected l = true →
      pre.foldlM (track cpu) stack = some [] := by
  induction tr generalizing stack with
  | nil => simp_all
  | cons e tr ih =>
    have allowed : selected e = true → stack = [] := by
      intro hit
      cases stack <;> simp_all [List.foldlM_cons, atBase]
    have same : atBase cpu selected stack e = track cpu stack e := by
      cases h : selected e <;> simp [atBase, *]
    rw [List.foldlM_cons, same] at ok
    cases h : track cpu stack e with
    | none => simp [h] at ok
    | some next =>
      obtain ⟨done, localEffect⟩ := ih (stack := next) (by simpa [h] using ok)
      refine ⟨by simp [List.foldlM_cons, h, done], ?_⟩
      intro pre l post splitAt hit
      cases pre with
      | nil =>
        cases splitAt
        simp [allowed hit]
      | cons x xs =>
        obtain ⟨rfl, rest⟩ := List.cons.inj splitAt
        simpa [List.foldlM_cons, h] using localEffect xs l post rest hit

/-- Each CPU's active handlers are strictly ordered, innermost first.
A pending bit is not a frame, including when a vector is raised again. -/
def Nested (q : Controller) : Prop :=
  ∀ c, (q.inService c).Pairwise (fun v w => q.priority w < q.priority v)

theorem nested_step {l : Label} (h : Step p s l t) (ordered : Nested s.irq) :
    Nested t.irq := by
  intro j
  cases h with
  | raise => exact ordered j
  | @deliverIRQ i _ _ hd =>
    by_cases eq : j = i
    · subst j
      simp only [deliver, switch, ↓reduceIte, List.pairwise_cons]
      obtain ⟨_, _, _, ⟨_, _, _, higher⟩, _⟩ := hd
      exact ⟨higher, ordered i⟩
    · simpa [deliver, switch, eq] using ordered j
  | returnIRQ i _ _ _ top =>
    by_cases eq : j = i
    · subst j
      have prev := ordered i
      rw [top] at prev
      simpa [switch] using (List.pairwise_cons.mp prev).2
    · simpa [switch, eq] using ordered j

/-- A shared machine may interleave unrelated execution on any CPU.
Such steps must preserve the service stacks and priority mapping. -/
theorem nested_reachable {M : MachineSemantics (platform P)} (p : Ports P)
    (frame : ∀ s l t, M.step s l t → Step p s l t ∨
      (t.irq.inService = s.irq.inService ∧ t.irq.priority = s.irq.priority))
    (initial : Nested s.irq) (hr : Reachable M s t) : Nested t.irq := by
  refine Reachable.invariant_induction (Inv := fun u => Nested u.irq) initial ?_ t hr
  intro u l w hu hs
  rcases frame u l w hs with irq | ⟨stacks, priority⟩
  · exact nested_step irq hu
  · unfold Nested
    rw [stacks, priority]
    exact hu


/-- A request remains outstanding through delivery, including across a
change of CPU. Repeated raises can coalesce, so this is an upper bound. -/
def debt (v : Nat) (n : Nat) : Label → Nat
  | .vis (.irqRaise _ w) => if w = v then n + 1 else n
  | .vis (.irqReturn _ w) => if w = v then n - 1 else n
  | _ => n

def Quiescent (q : Controller) (v : Nat) : Prop :=
  (∀ d, q.pending d v = false) ∧ ∀ c, v ∉ q.inService c

/-- Projection for one vector. Delivery identifies a CPU but hides which
device's pending bit was consumed. -/
inductive Signal where
  | raise (source : DeviceId)
  | deliver (cpu : CpuId)
  | resume (cpu : CpuId)

def signal (v : Nat) : Label → Option Signal
  | .vis (.irqRaise d w) => if w = v then some (.raise d) else none
  | .vis (.irqDeliver c w) => if w = v then some (.deliver c) else none
  | .vis (.irqReturn c w) => if w = v then some (.resume c) else none
  | _ => none

structure Census where
  pending : Nat
  known : List DeviceId
  active : List CpuId

/-- Repeated raises from a known pending source coalesce. Forget source
identity on delivery, retaining an upper bound on the remaining bits.
A raise during service can create another request, even on a UP machine. -/
def advance (q : Census) : Signal → Option Census
  | .raise d => some (if d ∈ q.known then q else
      { q with pending := q.pending + 1, known := d :: q.known })
  | .deliver c => if q.pending = 0 ∨ c ∈ q.active then none else
      some ⟨q.pending - 1, [], c :: q.active⟩
  | .resume c => if c ∈ q.active then some { q with active := q.active.erase c } else none

def checkSignals (xs : List Signal) : Bool :=
  match xs.foldlM advance ⟨0, [], []⟩ with
  | some ⟨0, _, []⟩ => true
  | _ => false

def checkQuiet (v : Nat) (tr : Trace) : Bool :=
  checkSignals (tr.filterMap (signal v))

private def Bound (q : Controller) (v : Nat) (b : Census) : Prop :=
  (∃ src : List DeviceId, src.length ≤ b.pending ∧
    ∀ d, q.pending d v = true → d ∈ src) ∧
  (∀ d ∈ b.known, q.pending d v = true) ∧
  ∀ c, v ∈ q.inService c → c ∈ b.active

private theorem bound_step {l : Label} {b next : Census} (h : Step p s l t)
    (nested : Nested s.irq) (bound : Bound s.irq v b)
    (ok : ((signal v l).map (advance b)).getD (some b) = some next) :
    Bound t.irq v next := by
  obtain ⟨⟨src, size, pending⟩, known, active⟩ := bound
  cases h with
  | raise d w =>
    by_cases eq : w = v
    · subst w
      simp [signal, advance] at ok
      subst next
      split
      · rename_i mem
        refine ⟨⟨src, size, ?_⟩, ?_, active⟩
        · intro j hj
          simp [Controller.raise] at hj
          rcases hj with rfl | h
          · exact pending _ (known _ mem)
          · exact pending _ h
        · intro j hj
          simp [Controller.raise, known j hj]
      · refine ⟨⟨d :: src, by simpa using size, ?_⟩, ?_, active⟩
        · intro j hj
          simp [Controller.raise] at hj
          exact List.mem_cons.mpr (hj.imp_right (pending j))
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | h
          · simp [Controller.raise]
          · simp [Controller.raise, known j h]
    · simp [signal, eq] at ok
      subst next
      simpa [Bound, Controller.raise, Ne.symm eq] using
        (show Bound s.irq v b from ⟨⟨src, size, pending⟩, known, active⟩)
  | @deliverIRQ c d w hd =>
    by_cases eq : w = v
    · subst w
      simp [signal, advance] at ok
      obtain ⟨_, rfl⟩ := ok
      have mem := pending d hd.2.2.2.1.1
      refine ⟨⟨src.erase d, ?_, ?_⟩, by simp, ?_⟩
      · simpa [List.length_erase_of_mem mem] using Nat.sub_le_sub_right size 1
      · intro j hj
        by_cases e : j = d
        · simp [deliver, e] at hj
        · exact (List.mem_erase_of_ne e).mpr (pending j (by simpa [deliver, e] using hj))
      · intro j hj
        by_cases e : j = c
        · simp [e]
        · exact List.mem_cons_of_mem _ (active j (by simpa [deliver, switch, e] using hj))
    · simp [signal, eq] at ok
      subst next
      refine ⟨⟨src, size, ?_⟩, ?_, ?_⟩
      · simpa [deliver, Ne.symm eq] using pending
      · simpa [deliver, Ne.symm eq] using known
      · intro j hj
        apply active
        by_cases e : j = c <;> simpa [deliver, switch, e, Ne.symm eq] using hj
  | returnIRQ c w rest _ top =>
    by_cases eq : w = v
    · subst w
      simp [signal, advance] at ok
      obtain ⟨_, rfl⟩ := ok
      refine ⟨⟨src, size, pending⟩, known, ?_⟩
      intro j hj
      by_cases e : j = c
      · subst j
        have ord := nested c
        rw [top] at ord
        exact (Nat.lt_irrefl _ ((List.pairwise_cons.mp ord).1 v (by simpa [switch] using hj))).elim
      · exact (List.mem_erase_of_ne e).mpr (active j (by simpa [switch, e] using hj))
    · simp [signal, eq] at ok
      subst next
      refine ⟨⟨src, size, pending⟩, known, ?_⟩
      intro j hj
      apply active
      by_cases e : j = c
      · simp [e, top, Ne.symm eq]
        simpa [switch, e] using hj
      · simpa [switch, e] using hj

/-- The controller effect must match, even when the raising device
also updates its own registers in the same machine step. -/
def Frame (ports : Ports P) (M : MachineSemantics (platform P)) : Prop :=
  ∀ s l t, M.step s l t → (∃ u, Step ports s l u ∧ t.irq = u.irq) ∨
    (t.irq.pending = s.irq.pending ∧ t.irq.inService = s.irq.inService ∧
      t.irq.priority = s.irq.priority ∧ ∀ e, l = .vis e → e.category ≠ .interrupt)

theorem Frame.tracked {M : MachineSemantics (platform P)} (frame : Frame p M)
    {tr : Trace} {stack : List Nat} (run : Steps M s tr t)
    (tracked : tr.foldlM (track c) [] = some stack) :
    t.irq.inService c = stack ++ s.irq.inService c := by
  refine balanced_projection p ?_ run c tracked
  intro x l y step
  rcases frame x l y step with irq | ⟨_, same, _, skip⟩
  · exact .inl irq
  refine .inr ⟨same, ?_⟩
  intro cpu stack
  cases l with
  | tau => rfl
  | vis e =>
    have ne := skip e rfl
    cases e <;> first | rfl | exact (ne rfl).elim

theorem Frame.balanced {M : MachineSemantics (platform P)} (frame : Frame p M)
    {tr : Trace} (run : Steps M s tr t) (balanced : tr.foldlM (track c) [] = some []) :
    t.irq.inService c = s.irq.inService c :=
  frame.tracked run balanced

/-- Even when a raising device changes state in the same step, no prefix
of a balanced handler can unwind through the interrupted continuation. -/
theorem Frame.suspensions {M : MachineSemantics (platform P)} (frame : Frame p M)
    {tr : Trace} (ok : tr.foldlM (track c) [] = some []) : Suspensions M s c tr :=
  suspensions_of_tracked (fun run h => frame.tracked run h) ok

def Restored (before last after : Controller) (c : CpuId) (v : Nat) : Prop :=
  after.inService c = before.inService c ∧
  (∀ w ∈ after.inService c, before.priority w < before.priority v) ∧
  after.pending = last.pending ∧
  ∀ j, j ≠ c → after.inService j = last.inService j

/-- Match delivery and return on the same CPU across nested service and
remote execution. The local trace may never pop the original frame.
A newly pending request survives return, including a repeated vector. -/
theorem matched_return {M : MachineSemantics (platform P)} (frame : Frame p M)
    {before after tr} (enter : M.step before (.vis (.irqDeliver c v)) s)
    (run : Steps M s tr t) (balanced : tr.foldlM (track c) [] = some [])
    (leave : M.step t (.vis (.irqReturn c v)) after) :
    Restored before.irq t.irq after.irq c v := by
  rcases frame _ _ _ enter with ⟨u, entry, first⟩ | other
  · obtain ⟨_, ⟨_, _, _, ⟨_, _, _, higher⟩, _⟩, _, push⟩ := delivery_requires entry
    have stack := frame.balanced run balanced
    rcases frame _ _ _ leave with ⟨z, exit, last⟩ | other
    · have pop := return_restores_stack exit
      rw [stack, first, push] at pop
      rw [last]
      refine ⟨(List.cons.inj pop).2.symm, ?_, ?_⟩
      · rw [← (List.cons.inj pop).2]
        exact higher
      · cases exit
        exact ⟨rfl, fun j ne => by simp [switch, ne]⟩
    · exact (other.2.2.2 _ rfl rfl).elim
  · exact (other.2.2.2 _ rfl rfl).elim

theorem checkQuiet_sound {M : MachineSemantics (platform P)} (frame : Frame p M)
    {tr : Trace} (run : Steps M s tr t) (ordered : Nested s.irq)
    (initial : Quiescent s.irq v) (ok : checkQuiet v tr = true) : Quiescent t.irq v := by
  have aux (b last : Census) (h : Bound s.irq v b)
      (replay : (tr.filterMap (signal v)).foldlM advance b = some last) :
      Bound t.irq v last := by
    clear initial ok
    induction run generalizing b with
    | refl => simp at replay; exact replay ▸ h
    | @step a u _ l _ first _ ih =>
      rcases frame a l u first with ⟨w, irq, same⟩ | ⟨hp, hs, ho, other⟩
      · have order : Nested u.irq := same.symm ▸ nested_step irq ordered
        cases he : signal v l with
        | none =>
          apply ih order b _ (by simpa [he] using replay)
          rw [same]
          exact bound_step irq ordered h (by rw [he]; rfl)
        | some e =>
          cases ha : advance b e with
          | none => simp [he, List.foldlM_cons, ha] at replay
          | some next =>
            apply ih order next _ (by simpa [he, List.foldlM_cons, ha] using replay)
            rw [same]
            exact bound_step irq ordered h (by rw [he]; exact ha)
      · have eq : signal v l = none := by
          cases l with
          | tau => rfl
          | vis e =>
            have := other e rfl
            cases e <;> first | rfl | exact (this rfl).elim
        apply ih _ b _ (by simpa [eq] using replay)
        · unfold Nested
          rw [hs, ho]
          exact ordered
        · unfold Bound
          rw [hp, hs]
          exact h
  unfold checkQuiet checkSignals at ok
  split at ok
  · rename_i known replay
    obtain ⟨⟨src, size, hp⟩, _, ha⟩ := aux _ _
      ⟨⟨[], by simp [initial.1]⟩, by simp, by simp [initial.2]⟩ replay
    simp at size
    simp [Quiescent, size] at hp ha ⊢
    exact ⟨hp, ha⟩
  · contradiction

end Solver.Machine.Interrupt
