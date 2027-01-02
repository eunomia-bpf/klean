import Solver.EndToEnd.ReadOnly
import Solver.Isa.ReadTemplate

/-! Write exclusion across inline assembly that only reads.

`ReadOnly.VerifiedReturning` rejects inline assembly, whose effects belong to the
calling function. Here a recognized read template may occur. An implementation
must bind each such return to the execution of one of the instructions the
template encodes; `Isa.ReadTemplate.frame` then shows that the return preserves
memory. -/
namespace Solver.EndToEnd.ReadOnly
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}


open Solver.Isa

def readTemplate (a : Call) : Option (List ReadTemplate.Kind) :=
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
def Pending (c : CpuId) (s : System p d) (ks : List ReadTemplate.Kind) : Prop :=
  ∃ f name a rest, (s.cpus c).control = .running f ∧ f.block.body = ⟨name, .call a⟩ :: rest ∧
    readTemplate a = some ks

def Preserves (s t : System p d) : Prop := t.memory = s.memory ∧ t.memorySys = s.memorySys

/-- The returning machine with memory-preserving template returns. -/
def templated (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    MachineSemantics (Dispatch.Target p d) :=
  ⟨fun s l t => (Dispatch.returning p d b c).step s l t ∧
    ∀ ks, Pending c s ks → Dispatch.CallReturn c s l t → Preserves s t⟩

/-- How one implementation turns the x86 memory before and after an
instruction into a change of system memory: equal x86 memories change nothing. -/
structure Commit (p : Platform) (d : DeviceSpec) where
  apply : X86.Mem → X86.Mem → System p d → System p d
  unchanged : ∀ m s, Preserves s (apply m m s)

def Commit.none : Commit p d := ⟨fun _ _ s => s, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The system memory after `t` is what committing the step of `i` from some x86
state gives on `s`. -/
def Executes (commit : Commit p d) (i : X86.Instr) (s t : System p d) : Prop :=
  ∃ x : X86.Cpu, Preserves (commit.apply x.mem (X86.step i x).mem s) t

/-- Every encoding of a recognized template preserves system memory. -/
theorem Executes.preserves {commit : Commit p d} {k : ReadTemplate.Kind} {i : X86.Instr}
    (encoded : ReadTemplate.Encodes k i) {s t : System p d} (run : Executes commit i s t) :
    Preserves s t := by
  obtain ⟨x, memory, sys⟩ := run
  rw [ReadTemplate.frame encoded] at memory sys
  exact ⟨memory.trans (commit.unchanged x.mem s).1, sys.trans (commit.unchanged x.mem s).2⟩

/-- A sequence of instructions executed in order from `s` to `t`: each step
commits the step of one instruction from the system the previous step
produced. -/
def ExecutesList (commit : Commit p d) : List X86.Instr → System p d → System p d → Prop
  | [], s, t => Preserves s t
  | i :: is, s, t => ∃ u, Executes commit i s u ∧ ExecutesList commit is u t

theorem ExecutesList.preserves {commit : Commit p d}
    {ks : List ReadTemplate.Kind} {is : List X86.Instr}
    (encoded : ReadTemplate.EncodesList ks is) {s t : System p d}
    (run : ExecutesList commit is s t) : Preserves s t := by
  cases ks with
  | nil =>
      cases is with
      | nil => exact run
      | cons _ _ => cases encoded
  | cons k ks =>
      cases is with
      | nil => cases encoded
      | cons i is =>
          obtain ⟨head, tail⟩ := encoded
          obtain ⟨u, step, rest⟩ := run
          have h1 : Preserves s u := step.preserves head
          have h2 : Preserves u t := ExecutesList.preserves tail rest
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Assembly and decoding correspondence: each template return executes one of
the template's encodings. It states no property of that instruction. -/
def templateBinding (commit : Commit p d) (M : MachineSemantics (Dispatch.Target p d))
    (b : Binding) (c : CpuId) : Assumption :=
  ⟨"read template binding", .binaryBinding,
    ∀ s l t, M.step s l t → (Dispatch.returning p d b c).step s l t ∧
      ∀ ks, Pending c s ks → Dispatch.CallReturn c s l t →
        ∃ is, ReadTemplate.EncodesList ks is ∧ ExecutesList commit is s t⟩

theorem binding_refines {commit : Commit p d} {M : MachineSemantics (Dispatch.Target p d)}
    (bound : (templateBinding commit M b c).proposition) {s t : System p d} {l : Label}
    (step : M.step s l t) : (templated p d b c).step s l t := by
  obtain ⟨run, reads⟩ := bound s l t step
  refine ⟨run, fun ks pending returned => ?_⟩
  obtain ⟨_, encoded, executed⟩ := reads ks pending returned
  exact executed.preserves encoded

/-- Witness executions for `Commit.none` from any memory-preserving pair. -/
theorem executesList_witness {ks : List ReadTemplate.Kind} {s t : System p d}
    (h : Preserves s t) :
    ExecutesList Commit.none (ks.map ReadTemplate.witness) s t := by
  induction ks generalizing s t with
  | nil => exact h
  | cons k ks ih => exact ⟨s, ⟨{}, ⟨rfl, rfl⟩⟩, ih h⟩

/-- The binding premise is satisfiable on every platform. -/
theorem templated_binds :
    (templateBinding Commit.none (templated p d b c) b c).proposition := by
  intro s l t step
  refine ⟨step.1, fun ks pending returned => ?_⟩
  refine ⟨ks.map ReadTemplate.witness, ReadTemplate.EncodesList_witness ks, ?_⟩
  exact executesList_witness (step.2 ks pending returned)

def templateContract (M : MachineSemantics (Dispatch.Target p d)) (b : Binding) (c : CpuId) :
    Contract (Dispatch.Target p d) where
  pre s := valid acceptsTemplates (s.cpus c).control
  post s :=
    (∀ l t, Step (DMA.platform p d) (Hardware.resolve b s c) (Handle p d b) c s l t →
      t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l) ∧
    ∀ ks l t, Pending c s ks → M.step s l t → Dispatch.CallReturn c s l t → Preserves s t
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
      ∀ (commit : Commit p d) (M : MachineSemantics (Dispatch.Target p d)),
        AllAssumptionsHold [templateBinding commit M b c] →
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
  refine ⟨x, by simp [enter, found, x], fun commit M ledger => ?_⟩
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
      fun ks l t pending step returned => (binding_refines ledger.1 step).2 ks pending returned⟩

end Solver.EndToEnd.ReadOnly
