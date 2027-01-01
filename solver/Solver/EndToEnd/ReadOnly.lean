import Solver.EndToEnd.Projection
import Solver.Llvm.Effect

/-! A per-CPU write exclusion contract on the interleaved LLVM hardware
machine. Other CPUs, the bus and autonomous devices may still write. -/
namespace Solver.EndToEnd.ReadOnly
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

def accepts (st : Stmt) : Bool :=
  match st.body with
  | .store .. | .call .. | .extram .. => false
  | _ => true

def blockOK (b : Block) : Bool := localTerm b.term && b.body.all accepts

def check (f : Fn) : Bool :=
  (f.blocks.find? (fun b => b.label == "entry")).isSome && f.blocks.all blockOK

private def valid : Control → Prop
  | .running f => f.fn.blocks.all blockOK = true ∧ blockOK f.block = true
  | _ => True

private def allowed : EffectRequest → Prop
  | .load .. | .fault .. => True
  | _ => False

private def safe : Outcome → Prop
  | .tau x => valid x
  | .ret _ => True
  | .vis req k => allowed req ∧ ∀ res, valid (k res)

private theorem safe_next {f : Frame} (r : Resolve) (ok : valid (.running f)) :
    safe (next r f) := by
  obtain ⟨all, here⟩ := ok
  obtain ⟨term, body⟩ := Bool.and_eq_true_iff.mp here
  unfold next
  split
  · simp only [term, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
    · split
      · exact ⟨trivial, fun _ => trivial⟩
      · rename_i b found
        exact ⟨all, List.all_eq_true.mp all b (List.mem_of_find?_eq_some found)⟩
  · rename_i st rest eq
    rw [eq, List.all_cons, Bool.and_eq_true] at body
    have tail (t : Rt) : valid (resume f rest t) :=
      ⟨all, Bool.and_eq_true_iff.mpr ⟨term, body.2⟩⟩
    dsimp only
    split
    · split
      · exact tail _
      · exact ⟨trivial, fun _ => trivial⟩
    · rename_i ext
      cases ins : st.body <;> simp [accepts, internal, ins] at body ext
      dsimp only
      split
      · refine ⟨trivial, ?_⟩
        intro res
        cases res <;> first | exact tail _ | trivial
      · exact ⟨trivial, fun _ => trivial⟩

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t : System p d} {l : Label}

def readLabel : Label → Prop
  | .tau | .vis (.fault ..) | .vis (.memRead ..) | .vis (.mmioRead ..) => True
  | _ => False

private theorem handler {req res} (h : Handle p d b s c req res l t) (ok : allowed req) :
    t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l := by
  cases h with
  | read | fault => exact ⟨rfl, rfl, trivial⟩
  | io =>
    rename_i dev a bank queue space route issue
    cases w : a.write <;> simp [request, w, allowed] at ok
    exact ⟨rfl, rfl, by simp [Bus.Access.event, space, w, readLabel]⟩
  | _ => exact False.elim ok

private theorem cpu {r : Resolve}
    (step : Step (DMA.platform p d) r (Handle p d b) c s l t)
    (inv : valid (s.cpus c).control) :
    valid (t.cpus c).control ∧ t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l := by
  cases step with
  | tau f x pc h =>
    rw [pc] at inv
    have ok := safe_next r inv
    rw [h] at ok
    exact ⟨by simpa [setControl] using (show valid x from ok), rfl, rfl, trivial⟩
  | ret => exact ⟨by simp [setControl, valid], rfl, rfl, trivial⟩
  | vis u f req k res l pc h handled =>
    rw [pc] at inv
    have ok := safe_next r inv
    rw [h] at ok
    exact ⟨by simpa [setControl] using ok.2 res, handler (t := u) handled ok.1⟩

private theorem frame (step : Interleave p d b s l t) (i : CpuId) :
    (t.cpus i).control = (s.cpus i).control ∨
    (valid (s.cpus i).control → valid (t.cpus i).control) := by
  cases step with
  | hardware h => exact .inl (DMA.control_frame (base := platform p) (d := d) h i (s.cpus i).control).1
  | cpu j _ h =>
    by_cases eq : i = j
    · subst j
      exact .inr fun inv => (cpu h inv).1
    left
    cases h with
    | tau | ret => simp [setControl, eq]
    | vis u _ _ _ _ _ _ _ handled =>
      simp only [setControl, ite_eq_right eq]
      rcases Handle.refines handled with hw | ⟨same, _⟩
      · exact (DMA.control_frame (base := platform p) (d := d) hw i (s.cpus i).control).1
      · rw [same]

/-- Quantify over LLVM steps of the selected CPU, even when an unrelated
hardware transition could emit an identical label. Reads may change devices. -/
def contract (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    Contract (DMA.platform (platform p) d) where
  pre s := valid (s.cpus c).control
  post s := ∀ l t, Step (DMA.platform p d) (Hardware.resolve b s c) (Handle p d b) c s l t →
    t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l
  rely _ _ := True
  guarantee s t := valid (s.cpus c).control → valid (t.cpus c).control
  traceSafe _ := True

def Verified (f : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (r : Rt),
    ∃ x, enter f args r = some x ∧ ContractSatisfied (Hardware.machine p d b)
      (setControl (p := DMA.platform p d) s c x) (contract p d b c)

theorem verified {f : Fn} (ok : check f = true) : Verified f := by
  intro p d b c s args r
  obtain ⟨existsEntry, blocks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨blk, found⟩ := Option.isSome_iff_exists.mp existsEntry
  let x := Control.running ⟨f, blk, entryState f args r⟩
  have start : valid x :=
    ⟨blocks, List.all_eq_true.mp blocks blk (List.mem_of_find?_eq_some found)⟩
  let init := setControl (p := DMA.platform p d) s c x
  have initial : valid (init.cpus c).control := by simpa [init, setControl] using start
  refine ⟨x, by simp [enter, found, x], initial, ?_, ?_, fun _ _ _ => trivial⟩
  · intro a l t _ step inv
    rcases frame step c with same | next
    · rwa [same]
    exact next inv
  · intro a hr l t step
    have inv := View.frameLift_sound (M := Hardware.machine p d b) (Inv := valid)
      (fun u => (u.cpus c).control) (fun u _ v => valid u → valid v)
      (fun _ _ _ h => frame h c) initial (fun _ _ _ hu h => h hu) a hr
    exact (cpu step inv).2

/-- Consume only the contract of this entry on this hardware instance. -/
theorem Verified.discharge {f : Fn} {args : List Word} {r : Rt} {name : String}
    {rest : List Assumption} {goal : Prop} (proof : Verified f)
    (entry : enter f args r = some (s.cpus c).control)
    (caller : AllAssumptionsHold (requiresContract (Hardware.machine p d b) s name
      (contract p d b c) :: rest) → goal) :
    AllAssumptionsHold rest → goal := by
  obtain ⟨x, start, sat⟩ := proof p d b c s args r
  have same : setControl (p := DMA.platform p d) s c x = s := by
    have eq := Option.some.inj (start.symm.trans entry)
    unfold setControl
    congr 1
    funext i
    by_cases h : i = c <;> simp [h, eq]
  rw [same] at sat
  exact Solver.EndToEnd.discharge caller sat

end Solver.EndToEnd.ReadOnly
