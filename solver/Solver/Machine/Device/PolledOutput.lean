import Solver.Machine.DMA

/-! Polling on a port or memory-mapped register pair.
The observable is a sequence of accepted bus requests. -/
namespace Solver.Machine.PolledOutput
open Solver.Core

/-- A port number is exactly 16 bits. MMIO addresses retain all 64 bits. -/
inductive Registers where
  | pio (data status : UInt16)
  | mmio (data status : UInt64)

structure Config where
  registers : Registers
  mask : UInt8

def Config.space (c : Config) : Space :=
  match c.registers with
  | .pio .. => .pio
  | .mmio .. => .mmio

def Config.data (c : Config) : UInt64 :=
  match c.registers with
  | .pio addr _ => addr.toUInt64
  | .mmio addr _ => addr

def Config.status (c : Config) : UInt64 :=
  match c.registers with
  | .pio _ addr => addr.toUInt64
  | .mmio _ addr => addr

def Config.valid (c : Config) : Bool := c.data != c.status && c.mask != 0

def Config.dataRegister (c : Config) (posted : Bool) : Register :=
  ⟨c.space, c.data, 1, 0, false, false, posted, false⟩

/-- Status reads remain synchronous in both modes. -/
def Config.registerBank (c : Config) (posted : Bool) : DeviceConfig where
  name := "polled byte stream"
  registers := [⟨c.space, c.status, 1, 0, false, false, false, true⟩,
                c.dataRegister posted]
  dmaFirst := 0
  dmaLast := 0
  dmaRead := false
  dmaWrite := false
  vector := 0
  completionBeforeIrq := false
  resettable := false
  cancellable := false

def Config.bank (c : Config) : DeviceConfig := c.registerBank false

def Config.ready (c : Config) (v : UInt8) : Bool := v &&& c.mask != 0

def poll (c : Config) (v : UInt8) : Bus.Access := ⟨c.space, c.status, 1, v.toUInt64, false⟩
def send (c : Config) (b : UInt8) : Bus.Access := ⟨c.space, c.data, 1, b.toUInt64, true⟩

/-- A busy sample consumes no payload. Stop when either input runs out. -/
def trace (c : Config) (i : CpuId) (d : DeviceId) : List UInt8 → List UInt8 → Trace
  | v :: vs, b :: bs => .vis ((poll c v).event i d) ::
      (if c.ready v then .vis ((send c b).event i d) :: trace c i d vs bs
       else trace c i d vs (b :: bs))
  | _, _ => []

/-- Port events identify the destination by port alone. MMIO events
additionally carry a device id. Both must come from the selected CPU. -/
def output (c : Config) (i : CpuId) (d : DeviceId) (l : Label) : Option UInt8 :=
  match c.registers, l with
  | .pio addr _, .vis (.portOut j a 1 v) =>
      if j == i && a == addr then some v.toUInt8 else none
  | .mmio addr _, .vis (.mmioWrite j k a 1 v) =>
      if j == i && k == d && a == addr then some v.toUInt8 else none
  | _, _ => none

def observe (c : Config) (i : CpuId) (d : DeviceId) (tr : Trace) : List UInt8 :=
  tr.filterMap (output c i d)

variable (c : Config) (i : CpuId) (d : DeviceId)

theorem output_poll (v : UInt8) :
    output c i d (.vis ((poll c v).event i d)) = none := by
  rcases c with ⟨_ | _, _⟩ <;> rfl

theorem output_send (b : UInt8) :
    output c i d (.vis ((send c b).event i d)) = some b := by
  rcases c with ⟨_ | _, _⟩ <;> simp [output, send, Config.space, Config.data, Bus.Access.event]

theorem observed (vs bs : List UInt8) :
    observe c i d (trace c i d vs bs) = bs.take (vs.countP c.ready) := by
  unfold observe
  induction vs generalizing bs with
  | nil => simp [trace]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace]
    | cons b bs => cases h : c.ready v <;> simp [trace, h, output_poll, output_send, ih]

theorem complete (vs bs : List UInt8) (enough : bs.length ≤ vs.countP c.ready) :
    observe c i d (trace c i d vs bs) = bs := by
  rw [observed, List.take_of_length_le enough]

/-- A status schedule splits its trace without dropping the payload that
the busy prefix left behind. -/
theorem trace_split (xs ys bs : List UInt8) :
    trace c i d (xs ++ ys) bs =
      trace c i d xs bs ++ trace c i d ys (bs.drop (xs.countP c.ready)) := by
  induction xs generalizing bs with
  | nil => simp [trace]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace]
    | cons b bs =>
      rw [List.cons_append]
      simp only [trace, List.countP_cons]
      cases c.ready v <;> simp [ih]

theorem observe_split (xs ys bs : List UInt8) :
    observe c i d (trace c i d (xs ++ ys) bs) =
      observe c i d (trace c i d xs bs) ++
        observe c i d (trace c i d ys (bs.drop (xs.countP c.ready))) := by
  rw [trace_split, observe, List.filterMap_append]
  rfl

/-- An all-busy prefix leaves every payload byte for the rest of the schedule. -/
theorem trace_all_busy (xs ys bs : List UInt8) (busy : xs.countP c.ready = 0) :
    trace c i d (xs ++ ys) bs = trace c i d xs bs ++ trace c i d ys bs := by
  rw [trace_split, busy]; simp

/-- A prefix that already exhausted the payload leaves no suffix output. -/
theorem trace_drained (xs ys bs : List UInt8) (short : bs.length ≤ xs.countP c.ready) :
    trace c i d (xs ++ ys) bs = trace c i d xs bs := by
  rw [trace_split, List.drop_eq_nil_of_le short]; simp [trace]

private theorem same : (c.space == c.space) = true := by cases c.space <;> rfl

theorem valid_registerBank (posted : Bool) (ok : c.valid = true) :
    (c.registerBank posted).validBank = true := by
  have ne : c.status ≠ c.data := by simp [Config.valid] at ok; exact Ne.symm ok.1
  simp [Config.registerBank, Config.dataRegister, DeviceConfig.validBank, Register.fits,
    List.find?, same, beq_eq_false_iff_ne.mpr ne]

theorem valid_bank (ok : c.valid = true) : c.bank.validBank = true :=
  valid_registerBank c false ok

theorem issue_poll (posted : Bool) (s : Bank) (v : UInt8) :
    Bus.issue (c.registerBank posted).spec s [] (poll c v) = some (s, []) := by
  have fit : v.toNat < 256 := v.toBitVec.isLt
  simp [Bus.issue, Config.registerBank, DeviceConfig.spec, Register.fits, DeviceConfig.read,
    poll, same, guard, fit]

theorem read (s : Bank) (v : UInt8) :
    Bus.issue c.bank.spec s [] (poll c v) = some (s, []) :=
  issue_poll c false s v

/-- A posted request leaves the bank untouched until the queued write completes. -/
theorem issue_data (posted : Bool) (ok : c.valid = true) (s : Bank) (b : UInt8) :
    Bus.issue (c.registerBank posted).spec s [] (send c b) =
      some (if posted then (s, [(c.dataRegister true, b.toUInt64)])
            else (DeviceConfig.write s (c.dataRegister false) b.toUInt64, [])) := by
  have fit : b.toNat < 256 := b.toBitVec.isLt
  have ne : c.status ≠ c.data := by simp [Config.valid] at ok; exact Ne.symm ok.1
  cases posted <;> simp [Bus.issue, Config.registerBank, Config.dataRegister, DeviceConfig.spec,
    Register.fits, List.find?, send, same, guard, fit, ne]

theorem write (ok : c.valid = true) (s : Bank) (b : UInt8) :
    ∃ t, Bus.issue c.bank.spec s [] (send c b) = some (t, []) :=
  ⟨_, issue_data c false ok s b⟩

/-- Insert a silent completion after each posted output, including the last. -/
def schedule (posted : Bool) (tr : Trace) : Trace :=
  if posted then tr.flatMap fun l => if (output c i d l).isSome then [l, .tau] else [l]
  else tr

/-- The register value update is independent of whether a write was posted. -/
def applyByte (s : Bank) (b : UInt8) : Bank :=
  DeviceConfig.put s (c.dataRegister false) b.toUInt64

variable {p : Platform}

private theorem overwrite {α : Type} (f : Nat → α) (x y : α) :
    DMA.update (DMA.update f d x) d y = DMA.update f d y := by
  funext k
  by_cases h : k = d <;> simp [DMA.update, h]

private theorem unchanged {α : Type} (f : Nat → α) :
    DMA.update f d (f d) = f := by
  funext k
  by_cases h : k = d <;> simp [DMA.update, h]

/-- An accepted request followed by a complete drain on the selected device. -/
private theorem issue {spec : DeviceSpec} (s : DMA.State p spec) (empty : s.bus d = [])
    (a : Bus.Access) (bank : spec.State) (q : Bus.Queue)
    (accepted : Bus.issue spec (s.devices d) [] a = some (bank, q)) :
    Steps (DMA.machine p spec) s (.vis (a.event i d) :: List.replicate q.length .tau)
      { s with devices := DMA.update s.devices d (Bus.drain spec bank q) } := by
  let u : DMA.State p spec :=
    { s with devices := DMA.update s.devices d bank, bus := DMA.update s.bus d q }
  have io : (DMA.machine p spec).step s (.vis (a.event i d)) u :=
    DMA.Step.io s i d a bank q (by rw [empty]; exact accepted)
  have flush := DMA.flush_queue u d
  rw [show u.bus d = q by simp [u, DMA.update],
      show u.devices d = bank by simp [u, DMA.update]] at flush
  have restore : DMA.update s.bus d [] = s.bus := by rw [← empty, unchanged]
  simp only [u, overwrite, restore] at flush
  exact .step io flush

private theorem send_steps (posted : Bool) (ok : c.valid = true) (b : UInt8)
    (s : DMA.State p (c.registerBank posted).spec) (empty : s.bus d = []) :
    Steps (DMA.machine p (c.registerBank posted).spec) s
      (.vis ((send c b).event i d) :: (if posted then [.tau] else []))
      { s with devices := DMA.update s.devices d (applyByte c (s.devices d) b) } := by
  cases posted
  · exact issue i d s empty (send c b) _ [] (issue_data c false ok _ b)
  · exact issue i d s empty (send c b) _ [(c.dataRegister true, b.toUInt64)]
      (issue_data c true ok _ b)

/-- Choose a schedule that drains only this device. Even nonempty queues on
other devices are left intact, as are all fields outside the selected bank. -/
theorem execute_schedule_exact (posted : Bool) (ok : c.valid = true) (vs bs : List UInt8)
    (s : DMA.State p (c.registerBank posted).spec) (empty : s.bus d = []) :
    Steps (DMA.machine p (c.registerBank posted).spec) s
      (schedule c i d posted (trace c i d vs bs))
      { s with devices :=
          DMA.update s.devices d ((bs.take (vs.countP c.ready)).foldl (applyByte c) (s.devices d)) } := by
  have nil : schedule c i d posted [] = [] := by simp [schedule]
  induction vs generalizing bs s with
  | nil =>
    simp only [trace, nil, List.countP_nil, List.take_zero]
    erw [List.foldl_nil, unchanged]
    exact .refl _
  | cons v vs ih =>
    cases bs with
    | nil =>
      simp only [trace, nil, List.take_nil]
      erw [List.foldl_nil, unchanged]
      exact .refl _
    | cons b bs =>
      have rd := issue i d s empty (poll c v) (s.devices d) [] (issue_poll c posted _ v)
      simp only [Bus.drain, List.foldl_nil, unchanged] at rd
      rw [trace]
      cases h : c.ready v with
      | false =>
        cases posted <;> simpa [schedule, output_poll, h] using rd.trans (ih (b :: bs) s empty)
      | true =>
        let bank := applyByte c (s.devices d) b
        let u : DMA.State p (c.registerBank posted).spec :=
          { s with devices := DMA.update s.devices d bank }
        have rest := ih bs u empty
        rw [show u.devices d = bank by simp [u, DMA.update]; rfl] at rest
        have run := rd.trans ((send_steps c i d posted ok b s empty).trans rest)
        dsimp only [u] at run
        erw [overwrite] at run
        cases posted <;>
          simpa [schedule, output_poll, output_send, h] using! run

/-- Both modes execute the same polls and commit exactly the ready prefix.
This selects a finite schedule and assumes no device progress. -/
theorem execute_schedule (posted : Bool) (ok : c.valid = true) (vs bs : List UInt8)
    (s : DMA.State p (c.registerBank posted).spec) (empty : s.bus d = []) :
    ∃ t, Steps (DMA.machine p (c.registerBank posted).spec) s
        (schedule c i d posted (trace c i d vs bs)) t ∧
      t.bus d = [] ∧ t.memory = s.memory ∧
      t.devices d = (bs.take (vs.countP c.ready)).foldl (applyByte c) (s.devices d) := by
  exact ⟨_, execute_schedule_exact c i d posted ok vs bs s empty, empty, rfl,
    by simp [DMA.update]; rfl⟩

/-- Synchronous specialization with no silent steps. -/
theorem execute (ok : c.valid = true) (vs bs : List UInt8)
    (s : DMA.State p c.bank.spec) (empty : s.bus d = []) :
    ∃ t, Steps (DMA.machine p c.bank.spec) s (trace c i d vs bs) t ∧
      t.bus d = [] ∧ t.memory = s.memory := by
  obtain ⟨t, run, done, mem, _⟩ := execute_schedule c i d false ok vs bs s empty
  exact ⟨t, run, done, mem⟩

/-- Realize a split status schedule on the same device. The suffix starts
where the prefix left its queue and memory. -/
theorem execute_split (ok : c.valid = true) (xs ys bs : List UInt8)
    (s : DMA.State p c.bank.spec) (empty : s.bus d = []) :
    ∃ t, Steps (DMA.machine p c.bank.spec) s (trace c i d (xs ++ ys) bs) t ∧
      t.bus d = [] ∧ t.memory = s.memory := by
  obtain ⟨u, first, clear, mem⟩ := execute c i d ok xs bs s empty
  obtain ⟨t, second, done, keep⟩ :=
    execute c i d ok ys (bs.drop (xs.countP c.ready)) u clear
  refine ⟨t, ?_, done, keep.trans mem⟩
  rw [trace_split]
  exact Steps.trans first second

end Solver.Machine.PolledOutput
