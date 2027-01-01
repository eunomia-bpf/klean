import Solver.Core.Contract
import Solver.Llvm.Effect

/-! Check whether all reads precede all writes by one invocation.
The certificate marks block entries that can follow a store. It covers
joins and cycles without unrolling, even when the store is private. -/
namespace Solver.EndToEnd.AccessOrder
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

def targets : Term → List String
  | .br t => [t]
  | .cbr _ t e | .callbr _ t e => [t, e]
  | .switch _ d cs => d :: cs.map Case.target
  | _ => []

def scan (marked : List String) (term : Term) : Bool → List Stmt → Bool
  | late, [] => !late || (targets term).all marked.contains
  | late, st :: rest =>
    match st.body with
    | .load .. => !late && scan marked term late rest
    | .store .. => scan marked term true rest
    | .call .. | .extram .. => false
    | _ => scan marked term late rest

def check (fn : Fn) (marked : List String) : Bool :=
  fn.blocks.any (fun a => a.label == "entry") &&
  fn.blocks.all fun a => localTerm a.term &&
    (targets a.term).all (fun n => fn.blocks.any fun b => b.label == n) &&
    scan marked a.term (marked.contains a.label) a.body

private theorem jump {rt : Rt} {ty : Ty} {term : Term} {dest : String}
    (h : finish rt ty term = some (.jump dest)) : dest ∈ targets term := by
  cases term with
  | ret v =>
    cases v with
    | none => simp [finish] at h
    | some v => cases value : evalScalar rt ty.bits v <;> simp [finish, value] at h
  | cbr cond t e =>
    cases value : evalVal rt 1 cond <;> simp [finish, value] at h
    split at h <;> simp [targets, ← h]
  | switch v d cs =>
    cases value : evalVal rt 64 v with
    | none => simp [finish, value] at h
    | some w =>
      cases found : cs.find? (fun c => mask 64 c.value == w) with
      | none => simp [finish, value, found] at h; simp [targets, h]
      | some c =>
        simp [finish, value, found] at h
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨c, List.mem_of_find?_eq_some found, h⟩)
  | _ => simp [finish, failure] at h <;> simp [targets, h]

variable {m : List String} {late : Bool} {fn : Fn}

private def Inv (m : List String) (late : Bool) : Control → Prop
  | .running f => check f.fn m = true ∧ ∃ phase : Bool,
      (late = true → phase = true) ∧ scan m f.block.term phase f.block.body = true
  | _ => True

private theorem block {a : Block} (ok : check fn m = true) (mem : a ∈ fn.blocks)
    (after : late = true → m.contains a.label = true) (rt : Rt) :
    Inv m late (.running ⟨fn, a, rt⟩) :=
  ⟨ok, _, after, (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a mem)).2⟩

private def Safe (m : List String) (late : Bool) : Outcome → Prop
  | .ret _ => True
  | .tau x => Inv m late x
  | .vis req k =>
    match req with
    | .load .. => late = false ∧ ∀ res, Inv m late (k res)
    | .store .. | .storePoison .. => ∀ res, Inv m true (k res)
    | .fault .. => ∀ res, Inv m late (k res)
    | _ => False

private theorem faultSafe (why : String) : Safe m late (fault why) := by
  simp [Safe, fault, Inv]

private theorem progress {f : Frame} (addr : Resolve) (ok : Inv m late (.running f)) :
    Safe m late (next addr f) := by
  obtain ⟨all, phase, after, suffix⟩ := ok
  unfold next
  cases body : f.block.body with
  | nil =>
    simp only
    split
    · exact faultSafe _
    split
    · exact faultSafe _
    · trivial
    rename_i dest dispatch
    split
    · exact faultSafe _
    rename_i a found
    apply block all (List.mem_of_find?_eq_some found)
    intro h
    rw [body, after h] at suffix
    have label := List.find?_some found
    simp only [beq_iff_eq] at label
    rw [label]
    exact List.all_eq_true.mp (by simpa [scan] using suffix :
      (targets f.block.term).all m.contains = true) dest (jump dispatch)
  | cons st rest =>
    rw [body] at suffix
    have cont {ph : Bool} (scanTail : scan m f.block.term ph rest = true)
        {mode : Bool} (order : mode = true → ph = true) (t : Rt) :
        Inv m mode (resume f rest t) := ⟨all, ph, order, scanTail⟩
    obtain ⟨name, i⟩ := st
    simp only
    split
    · split
      · cases i <;> simp only [scan, Bool.and_eq_true] at suffix
        all_goals first
          | contradiction
          | exact cont suffix after _
          | exact cont suffix.2 after _
          | exact cont suffix (fun _ => rfl) _
      · exact faultSafe _
    cases i <;> try exact faultSafe _
    case call => simp [scan] at suffix
    case load =>
      simp only [scan, Bool.and_eq_true, Bool.not_eq_true'] at suffix
      simp only
      split
      · refine ⟨by cases late <;> simp_all, ?_⟩
        intro res
        cases res <;> first | trivial | exact cont suffix.2 after _
      · exact faultSafe _
    case store =>
      simp only [scan] at suffix
      simp only
      split
      · intro res; cases res <;> first | trivial | exact cont suffix id _
      · intro res; cases res <;> first | trivial | exact cont suffix id _
      · exact faultSafe _

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t : System p d} {l : Label}

def reads : Label → Bool
  | .vis (.memRead ..) | .vis (.mmioRead ..) => true
  | _ => false

def writes : Label → Bool
  | .vis (.memWrite ..) | .vis (.mmioWrite ..) => true
  | _ => false

def selected (b : Binding) (c : CpuId) (s : System p d) (l : Label) (t : System p d) :=
  Effect.Step (DMA.platform p d) (Hardware.resolve b s c) (Handle p d b) c s l t

private theorem weaken {x : Control} (ok : Inv m true x) : Inv m late x := by
  cases x <;> try trivial
  obtain ⟨all, phase, order, tail⟩ := ok
  exact ⟨all, phase, fun _ => order rfl, tail⟩

private def Transition (m : List String) (late : Bool) (l : Label) (x : Control) : Prop :=
  Inv m late x ∧ (writes l = true → Inv m true x) ∧ (late = true → reads l = false)

private theorem handled {req : EffectRequest} {res : EffectResponse}
    {k : EffectResponse → Control}
    (ok : Safe m late (.vis req k)) (h : Handle p d b s c req res l t) :
    Transition m late l (k res) := by
  cases h with
  | read => exact ⟨ok.2 _, by simp [writes], by simp [ok.1]⟩
  | write | writePoison | ioPoison => exact ⟨weaken (ok _), fun _ => ok _, fun _ => rfl⟩
  | fault => exact ⟨ok _, by simp [writes], fun _ => rfl⟩
  | io =>
    rename_i dev a bank q space issue route
    simp only [Bus.Access.event, space]
    cases w : a.write <;> simp only [request, w, Bool.false_eq_true, ↓reduceIte] at ok
    · exact ⟨ok.2 _, by simp [writes], by simp [ok.1]⟩
    · exact ⟨weaken (ok _), fun _ => ok _, fun _ => rfl⟩

private theorem cpu (h : selected b c s l t) (ok : Inv m late (s.cpus c).control) :
    Transition m late l (t.cpus c).control := by
  cases h with
  | tau f x pc edge =>
    rw [pc] at ok
    have good := progress (Hardware.resolve b s c) ok
    rw [edge] at good
    simp only [setControl, ↓reduceIte]
    exact ⟨good, by simp [writes], fun _ => rfl⟩
  | ret =>
    simp [Transition, Inv, setControl, reads, writes]
  | vis u f req k res label pc edge run =>
    rw [pc] at ok
    have good := progress (Hardware.resolve b s c) ok
    rw [edge] at good
    simp only [setControl, ↓reduceIte]
    exact handled good run

private theorem frame (step : Interleave p d b s l t) (i : CpuId) :
    (t.cpus i).control = (s.cpus i).control ∨ selected b i s l t := by
  cases step with
  | hardware h => exact .inl (DMA.control_frame h i (s.cpus i).control).1
  | cpu j _ h =>
    by_cases eq : i = j
    · subst j
      exact .inr h
    left
    cases h with
    | tau | ret => simp [setControl, eq]
    | vis u _ _ _ _ _ _ _ run =>
      simp only [setControl, ite_eq_right eq]
      rcases run.refines with hw | ⟨rfl, _⟩
      · exact (DMA.control_frame hw i (s.cpus i).control).1
      · rfl

private theorem lift (ok : Inv m late (s.cpus c).control)
    (reach : Reachable (Hardware.machine p d b) s t) : Inv m late (t.cpus c).control := by
  let advance := fun (x : Control) (label : Label) (y : Control) =>
    ∃ u v : System p d, x = (u.cpus c).control ∧ y = (v.cpus c).control ∧ selected b c u label v
  refine View.frameLift_sound (M := Hardware.machine p d b) (fun u => (u.cpus c).control)
    advance ?_ ok ?_ t reach
  · intro u label v step
    exact (frame step c).imp_right fun h => ⟨u, v, rfl, rfl, h⟩
  · rintro x label y inv ⟨u, v, rfl, rfl, h⟩
    exact (cpu h inv).1

def Entry (fn : Fn) (x : Control) : Prop :=
  ∃ args r, enter fn args r = some x

/-- The two endpoint events must be LLVM steps of the selected CPU.
The intervening execution may include arbitrary raw hardware activity. -/
def contract (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (fn : Fn) : Contract (DMA.platform (platform p) d) where
  pre s := Entry fn (s.cpus c).control
  post s := ∀ l t, selected b c s l t → writes l = true →
    ∀ u, Reachable (Hardware.machine p d b) t u →
      ∀ label v, selected b c u label v → reads label = false
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def Verified (fn : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d), Entry fn (s.cpus c).control →
      ContractSatisfied (Hardware.machine p d b) s (contract p d b c fn)

theorem verified (ok : check fn m = true) : Verified fn := by
  intro p d b c s start
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  have init : Inv m false (s.cpus c).control := by
    obtain ⟨args, rt, enterEq⟩ := start
    simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at enterEq
    obtain ⟨a, found, pc⟩ := enterEq
    rw [← pc]
    exact block ok (List.mem_of_find?_eq_some found) (by simp) _
  intro u reach l t issue write v path label z nextStep
  have after := (cpu issue (lift init reach)).2.1 write
  exact (cpu nextStep (lift after path)).2.2 rfl

theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : Verified fn) (start : Entry fn (s.cpus c).control)
    (caller : AllAssumptionsHold
      (⟨name, .softwareContract, ContractSatisfied (Hardware.machine p d b) s
        (contract p d b c fn)⟩ :: rest) → goal) :
    AllAssumptionsHold rest → goal :=
  contract_discharge_sound caller (proof p d b c s start)

end Solver.EndToEnd.AccessOrder
