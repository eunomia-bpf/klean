import Solver.EndToEnd.ReadOnly
import Solver.Isa.ReadTemplate

/-! Write exclusion across inline assembly that only reads.

`ReadOnly.VerifiedReturning` rejects inline assembly, whose effects belong to the
calling function. Here a recognized read template may occur. An implementation
must bind each such return to one of the instructions the template encodes;
`Isa.ReadTemplate.frame` then shows that the return preserves memory. -/
namespace Solver.EndToEnd.ReadOnly
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}


open Solver.Isa

def readTemplate (a : Call) : Option ReadTemplate.Kind :=
  match a.callee with
  | .asm text _ => ReadTemplate.kind text
  | _ => none

def acceptsTemplates (st : Stmt) : Bool :=
  acceptsReturning st ||
    match st.body with
    | .call c => (readTemplate c).isSome
    | _ => false

def templateBlockOK (b : Block) : Bool := localTerm b.term && b.body.all acceptsTemplates

def checkTemplates (f : Fn) : Bool :=
  (f.blocks.find? (fun b => b.label == "entry")).isSome && f.blocks.all templateBlockOK

private theorem acceptedTemplates {st : Stmt} (h : acceptsTemplates st = true) :
    writesNothing st = true := by
  cases eq : st.body <;> simp_all [acceptsTemplates, acceptsReturning, accepts, writesNothing]

/-- The selected CPU is about to execute a recognized template. -/
def Pending (c : CpuId) (s : System p d) (k : ReadTemplate.Kind) : Prop :=
  ∃ f name a rest, (s.cpus c).control = .running f ∧ f.block.body = ⟨name, .call a⟩ :: rest ∧
    readTemplate a = some k

def Preserves (s t : System p d) : Prop := t.memory = s.memory ∧ t.memorySys = s.memorySys

/-- The returning machine with memory-preserving template returns. -/
def templated (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    MachineSemantics (Dispatch.Target p d) :=
  ⟨fun s l t => (Dispatch.returning p d b c).step s l t ∧
    ∀ k, Pending c s k → Dispatch.CallReturn c s l t → Preserves s t⟩

/-- Assembly and decoding correspondence. It names no property of the
instruction: the memory frame is proved for every encoding. -/
def templateBinding (M : MachineSemantics (Dispatch.Target p d)) (b : Binding) (c : CpuId) :
    Assumption :=
  ⟨"read template binding", .binaryBinding,
    ∀ s l t, M.step s l t → (Dispatch.returning p d b c).step s l t ∧
      ∀ k, Pending c s k → Dispatch.CallReturn c s l t →
        ∃ i, ReadTemplate.Encodes k i ∧
          ((∀ x, (X86.step i x).mem = x.mem) → Preserves s t)⟩

theorem binding_refines {M : MachineSemantics (Dispatch.Target p d)}
    (bound : (templateBinding M b c).proposition) {s t : System p d} {l : Label}
    (step : M.step s l t) : (templated p d b c).step s l t := by
  obtain ⟨run, reads⟩ := bound s l t step
  refine ⟨run, fun k pending returned => ?_⟩
  obtain ⟨i, encoded, transfer⟩ := reads k pending returned
  exact transfer (ReadTemplate.frame encoded)

/-- The binding premise is satisfiable on every platform. -/
theorem templated_binds : (templateBinding (templated p d b c) b c).proposition := by
  intro s l t step
  refine ⟨step.1, fun k pending returned => ?_⟩
  have kept := step.2 k pending returned
  cases k with
  | load =>
    exact ⟨⟨.mov .q (.reg .rax) (.reg .rax), 0⟩, ⟨_, _, _, _, rfl⟩, fun _ => kept⟩
  | scan =>
    exact ⟨⟨.bitcnt .bsf .q .rax (.reg .rax), 0⟩, ⟨_, _, _, _, _, rfl⟩, fun _ => kept⟩
  | relax => exact ⟨⟨.hintop .pause, 0⟩, ⟨_, rfl⟩, fun _ => kept⟩
  | test => exact ⟨⟨.bit .bt .q (.reg .rax) (.reg .rax), 0⟩, ⟨_, _, _, _, rfl⟩, fun _ => kept⟩
  | trap => exact ⟨⟨.ud2, 0⟩, ⟨_, rfl⟩, fun _ => kept⟩

def templateContract (M : MachineSemantics (Dispatch.Target p d)) (b : Binding) (c : CpuId) :
    Contract (Dispatch.Target p d) where
  pre s := valid acceptsTemplates (s.cpus c).control
  post s :=
    (∀ l t, Step (DMA.platform p d) (Hardware.resolve b s c) (Handle p d b) c s l t →
      t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l) ∧
    ∀ k l t, Pending c s k → M.step s l t → Dispatch.CallReturn c s l t → Preserves s t
  rely _ _ := True
  guarantee s t := valid acceptsTemplates (s.cpus c).control →
    valid acceptsTemplates (t.cpus c).control
  traceSafe _ := True

/-- Own hardware steps and own template returns preserve memory on every
bound implementation. Callee writes remain excluded from the claim. -/
def VerifiedTemplates (f : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (r : Rt),
    ∃ x, enter f args r = some x ∧
      ∀ M : MachineSemantics (Dispatch.Target p d),
        AllAssumptionsHold [templateBinding M b c] →
          ContractSatisfied M (setControl (p := DMA.platform p d) s c x) (templateContract M b c)

private theorem templateKeeps {u v : System p d} {label : Label}
    (step : (Dispatch.returning p d b c).step u label v)
    (inv : valid acceptsTemplates (u.cpus c).control) :
    valid acceptsTemplates (v.cpus c).control := by
  rcases step with hw | ret
  · rcases frame hw c with same | run
    · rwa [same]
    · exact (cpu run (fun _ => acceptedTemplates) inv).1
  · cases ret with
    | resume w f name a rest t pc body external keeps =>
      rw [pc] at inv
      obtain ⟨all, here⟩ := inv
      rw [body, List.all_cons] at here
      simp only [setControl, ↓reduceIte]
      refine ⟨all, ?_⟩
      simp_all

theorem verifiedTemplates {f : Fn} (ok : checkTemplates f = true) : VerifiedTemplates f := by
  intro p d b c s args r
  obtain ⟨existsEntry, blocks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨blk, found⟩ := Option.isSome_iff_exists.mp existsEntry
  let x := Control.running ⟨f, blk, entryState f args r⟩
  have start : valid acceptsTemplates x :=
    ⟨blocks, List.all_eq_true.mp blocks blk (List.mem_of_find?_eq_some found)⟩
  refine ⟨x, by simp [enter, found, x], fun M ledger => ?_⟩
  let init := setControl (p := DMA.platform p d) s c x
  have initial : valid acceptsTemplates (init.cpus c).control := by
    simpa [init, setControl] using start
  refine ⟨initial, ?_, ?_, fun _ _ _ => trivial⟩
  · intro a l t _ step inv
    exact templateKeeps (binding_refines ledger.1 step).1 inv
  · intro a hr
    have inv := Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun u => valid acceptsTemplates (u.cpus c).control) initial
      (fun _ _ _ h edge => templateKeeps (binding_refines ledger.1 edge).1 h) a hr
    exact ⟨fun l t step => (cpu step (fun _ => acceptedTemplates) inv).2,
      fun k l t pending step returned => (binding_refines ledger.1 step).2 k pending returned⟩

end Solver.EndToEnd.ReadOnly
