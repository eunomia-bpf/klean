import Solver.CallGraph.ReadOnly
import Solver.Flow.AsmReadOnly

/-! Write exclusion across call trees that contain quiet inline assembly.

`CallGraph.ReadOnly` executes callee bodies and rejects all inline assembly.
Here a body may also contain a blank template or a recognized read template of
`Isa.ReadTemplate`. While such a statement is pending, an implementation must
be bound to it: its step is hardware interleaving or the return of the template.
A blank template executes no instruction; a read template executes one of its
encodings, which `ReadTemplate.frame` shows preserves memory. -/
namespace Solver.CallGraph.ReadOnly
open Solver.Core Solver.Machine Solver.Isa Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware
open Solver.EndToEnd.SSA

/-- `some none` is a blank template, `some (some ks)` a read template. -/
def quietAsm (a : Call) : Option (Option (List ReadTemplate.Kind)) :=
  match a.callee with
  | .asm text _ =>
    if text.toList.all Char.isWhitespace then some none else (ReadTemplate.kind text).map some
  | _ => none

def acceptsAsm (img : Image) (i : Nat) (r : Row) (st : Stmt) : Bool :=
  accepts img i r st ||
    match st.body with
    | .call a => (quietAsm a).isSome
    | _ => false

def blockAsmOK (img : Image) (i : Nat) (r : Row) (b : Block) : Bool :=
  localTerm b.term && b.body.all (acceptsAsm img i r)

def checkAsmPart (g : Graph) (img : Image) : Image → Bool
  | .fork _ a b => checkAsmPart g img a && checkAsmPart g img b
  | .leaf i b => (g.lookup i).any fun r =>
    r.implementation == b.implementation &&
    (b.fn.blocks.find? (fun blk => blk.label == "entry")).isSome &&
    b.fn.blocks.all (blockAsmOK img i r)

variable {g : Graph} {img part : Image} {i : Nat} {r : Row} {body : Body}
  {p : Platform} {d : DeviceSpec} {bind : Hardware.Binding} {c : CpuId}
  {s t : State p d} {l : Label}

theorem combineAsm {a b : Image} (k : Nat) (left : checkAsmPart g img a = true)
    (right : checkAsmPart g img b = true) : checkAsmPart g img (.fork k a b) = true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

private theorem checkedAsm (ok : checkAsmPart g img part = true) (found : part.lookup i = some body)
    (row : g.lookup i = some r) :
    (body.fn.blocks.find? (fun b => b.label == "entry")).isSome = true ∧
    body.fn.blocks.all (blockAsmOK img i r) = true := by
  induction part with
  | leaf k b =>
    simp [Image.lookup] at found
    obtain ⟨rfl, rfl⟩ := found
    simp only [checkAsmPart, row, Option.any_some, Bool.and_eq_true] at ok
    exact ⟨ok.1.2, ok.2⟩
  | fork k a b left right =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Image.lookup] at found
    split at found
    · exact left ha found
    exact right hb found

private theorem startAsm (ok : checkAsmPart g img img = true) (found : img.lookup i = some body)
    (row : g.lookup i = some r) (quiet : .write ∉ r.effects) (args : List Word) (rt : Rt) :
    ∃ x, enter body.fn args rt = some x ∧ valid g (acceptsAsm img) i x := by
  obtain ⟨entry, all⟩ := checkedAsm ok found row
  obtain ⟨blk, h⟩ := Option.isSome_iff_exists.mp entry
  exact ⟨.running ⟨body.fn, blk, entryState body.fn args rt⟩, by simp [enter, h],
    r, row, quiet, all, List.all_eq_true.mp all _ (List.mem_of_find?_eq_some h)⟩

theorem acceptsAsm_quiet (img : Image) : Quiet (acceptsAsm img) := by
  intro i r st h
  cases body : st.body <;> simp_all [acceptsAsm, accepts]

/-- The selected CPU is about to execute a quiet template. -/
def Pending (c : CpuId) (s : State p d) (k : Option (List ReadTemplate.Kind)) : Prop :=
  ∃ f name a rest, (s.cpus c).control = .running f ∧ f.block.body = ⟨name, .call a⟩ :: rest ∧
    quietAsm a = some k

/-- The pending template returns. Only its own result register may change;
the call stack stays. Other state comes from `u`. -/
inductive TemplateReturn (c : CpuId) : State p d → Label → State p d → Prop where
  | resume (s u : State p d) (f : Frame) (name : Option String) (a : Call)
      (k : Option (List ReadTemplate.Kind)) (rest : List Stmt) (rt : Rt)
      (pc : (s.cpus c).control = .running f)
      (body : f.block.body = ⟨name, .call a⟩ :: rest)
      (quiet : quietAsm a = some k)
      (arch : (u.cpus c).arch = (s.cpus c).arch)
      (keeps : ∀ m, name ≠ some m → rt.get m = f.rt.get m) :
      TemplateReturn c s .tau (setControl u c (Effect.resume f rest rt))

/-- The steps a bound implementation may take. -/
def templated (img : Image) (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId) :
    MachineSemantics (DMA.platform (platform (stacked p)) d) where
  step s l t :=
    Interleave (stacked p) d bind s l t ∨
    (Transfer img c s l t ∧ ∀ k, ¬Pending c s k) ∨
    (TemplateReturn c s l t ∧ Solver.EndToEnd.ReadOnly.Preserves s t)

/-- What a template of kinds `ks` does to system memory: nothing for a blank
template, and the steps of encodings for a read template. -/
def Runs (commit : Solver.EndToEnd.ReadOnly.Commit (stacked p) d)
    (s t : State p d) : Option (List ReadTemplate.Kind) → Prop
  | none => Solver.EndToEnd.ReadOnly.Preserves s t
  | some ks => ∃ is, ReadTemplate.EncodesList ks is ∧
      Solver.EndToEnd.ReadOnly.ExecutesList commit is s t

theorem Runs.preserves {commit : Solver.EndToEnd.ReadOnly.Commit (stacked p) d}
    {k : Option (List ReadTemplate.Kind)} (run : Runs commit s t k) :
    Solver.EndToEnd.ReadOnly.Preserves s t := by
  cases k with
  | none => exact run
  | some ks =>
    obtain ⟨_, encoded, executed⟩ := run
    exact executed.preserves encoded

/-- Assembly and decoding correspondence. It asserts no memory property of a
read template's instruction. -/
def templateBinding (commit : Solver.EndToEnd.ReadOnly.Commit (stacked p) d)
    (M : MachineSemantics (DMA.platform (platform (stacked p)) d))
    (img : Image) (bind : Hardware.Binding) (c : CpuId) : Assumption :=
  ⟨"quiet template binding", .binaryBinding,
    ∀ s l t, M.step s l t →
      Interleave (stacked p) d bind s l t ∨
      (Transfer img c s l t ∧ ∀ k, ¬Pending c s k) ∨
      (TemplateReturn c s l t ∧ ∃ k, Pending c s k ∧ Runs commit s t k)⟩

theorem binding_steps {commit : Solver.EndToEnd.ReadOnly.Commit (stacked p) d}
    {M : MachineSemantics (DMA.platform (platform (stacked p)) d)}
    (bound : (templateBinding commit M img bind c).proposition) (step : M.step s l t) :
    (templated img p d bind c).step s l t := by
  rcases bound s l t step with hw | call | ⟨returned, _, _, run⟩
  · exact .inl hw
  · exact .inr (.inl call)
  · exact .inr (.inr ⟨returned, run.preserves⟩)

/-- Witness executions for `Commit.none` from any memory-preserving pair. -/
private theorem executesList_witness {ks : List ReadTemplate.Kind} {s t : State p d}
    (h : Solver.EndToEnd.ReadOnly.Preserves s t) :
    Solver.EndToEnd.ReadOnly.ExecutesList Solver.EndToEnd.ReadOnly.Commit.none
      (ks.map ReadTemplate.witness) s t := by
  induction ks generalizing s with
  | nil => exact h
  | cons k ks ih => exact ⟨s, ⟨{}, ⟨rfl, rfl⟩⟩, ih h⟩

/-- The binding premise is satisfiable on every platform. -/
theorem templated_binds :
    (templateBinding Solver.EndToEnd.ReadOnly.Commit.none (templated img p d bind c)
      img bind c).proposition := by
  intro s l t step
  rcases step with hw | call | ⟨returned, same⟩
  · exact .inl hw
  · exact .inr (.inl call)
  refine .inr (.inr ⟨returned, ?_⟩)
  cases returned with
  | resume u f name a k rest rt pc body quiet =>
    refine ⟨k, ⟨f, name, a, rest, pc, body, quiet⟩, ?_⟩
    cases k with
    | none => exact same
    | some ks => exact ⟨ks.map ReadTemplate.witness, ReadTemplate.EncodesList_witness ks,
        executesList_witness same⟩

private theorem keeps (graph : check g = true) (ok : checkAsmPart g img img = true)
    (h : inv g (acceptsAsm img) c s) (step : (templated img p d bind c).step s l t) :
    inv g (acceptsAsm img) c t := by
  rcases step with hw | ⟨call, idle⟩ | ⟨returned, _⟩
  · unfold inv
    rw [arch hw c]
    rcases Solver.EndToEnd.SSA.frame hw c with same | exec
    · rwa [same]
    exact ⟨(cpu exec (acceptsAsm_quiet img) h.1).1, h.2⟩
  · obtain ⟨cur, stack⟩ := h
    cases call with
    | pop pc saved =>
      rw [saved] at stack
      simp only [inv, switch, DMA.update, ↓reduceIte]
      exact ⟨stack _ _ List.mem_cons_self, fun k x mem => stack k x (List.mem_cons_of_mem _ mem)⟩
    | @invoke f name a rest j b args rt x after pc call ext target found entry =>
      rw [pc] at cur
      obtain ⟨r, row, quiet, all, here⟩ := cur
      simp only [call, List.all_cons, Bool.and_eq_true] at here
      have plain : accepts img (s.cpus c).arch.2.current r ⟨name, .call a⟩ = true := by
        cases asm : quietAsm a with
        | none => simpa [acceptsAsm, asm] using here.2.1
        | some k => exact absurd ⟨f, name, a, rest, pc, call, asm⟩ (idle k)
      obtain ⟨b', dest, eq, lookup, absent⟩ := (resolveCall graph row quiet ext plain).2 _ target
      cases Option.some.inj (found.symm.trans eq)
      obtain ⟨y, entered, initial⟩ := startAsm ok found lookup absent args rt
      cases Option.some.inj (entry.symm.trans entered)
      simp only [inv, switch, DMA.update, ↓reduceIte]
      refine ⟨initial, fun k u mem => ?_⟩
      rcases List.mem_cons.mp mem with eq | older
      · cases eq
        exact ⟨r, row, quiet, all, Bool.and_eq_true_iff.mpr ⟨here.1, here.2.2⟩⟩
      exact stack k u older
    | @external _ _ f name a rest pc call ext missing =>
      rw [pc] at cur
      obtain ⟨r, row, quiet, _, here⟩ := cur
      simp only [call, List.all_cons, Bool.and_eq_true] at here
      have plain : accepts img (s.cpus c).arch.2.current r ⟨name, .call a⟩ = true := by
        cases asm : quietAsm a with
        | none => simpa [acceptsAsm, asm] using here.2.1
        | some k => exact absurd ⟨f, name, a, rest, pc, call, asm⟩ (idle k)
      exact absurd missing (resolveCall graph row quiet ext plain).1
  · obtain ⟨cur, stack⟩ := h
    cases returned with
    | resume u f name a k rest rt pc body quietA same =>
      rw [pc] at cur
      obtain ⟨r, row, quiet, all, here⟩ := cur
      simp only [body, List.all_cons, Bool.and_eq_true] at here
      simp only [inv, setControl, ↓reduceIte, same]
      exact ⟨⟨r, row, quiet, all, Bool.and_eq_true_iff.mpr ⟨here.1, here.2.2⟩⟩, stack⟩

/-- Own hardware steps, transfers and template returns preserve memory. -/
def templateContract (img : Image) (M : MachineSemantics (DMA.platform (platform (stacked p)) d))
    (bind : Hardware.Binding) (c : CpuId) : Contract (DMA.platform (platform (stacked p)) d) where
  pre _ := True
  post s := ∀ l t,
    selected (p := stacked p) (d := d) bind c s l t ∨ (Transfer img c s l t ∧ ∀ k, ¬Pending c s k) ∨
      (TemplateReturn c s l t ∧ M.step s l t ∧ ∃ k, Pending c s k) → preserved s l t
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def VerifiedTemplates (img : Image) : Prop :=
  ∀ i body, img.lookup i = some body →
    ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId)
      (s : State p d) (args : List Word) (rt : Rt),
      ∃ x, enter body.fn args rt = some x ∧
        ∀ (commit : Solver.EndToEnd.ReadOnly.Commit (stacked p) d)
          (M : MachineSemantics (DMA.platform (platform (stacked p)) d)),
          AllAssumptionsHold [templateBinding commit M img bind c] →
            ContractSatisfied M (switch s c ⟨i, []⟩ x) (templateContract img M bind c)

theorem verifiedTemplates (graph : check g = true) (ok : checkAsmPart g img img = true)
    (quiet : roots g img = true) : VerifiedTemplates img := by
  intro i b found p d bind c s args rt
  obtain ⟨r, row, absent⟩ := root quiet found
  obtain ⟨x, entry, init⟩ := startAsm ok found row absent args rt
  have initial : inv g (acceptsAsm img) c (switch s c ⟨i, []⟩ x) := by
    simpa [inv, switch, DMA.update] using init
  refine ⟨x, entry, fun commit M ledger => ?_⟩
  refine ⟨trivial, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro u hr l v run
  have hu := Reachable.invariant_induction (M := M) (Inv := inv g (acceptsAsm img) c) initial
    (fun _ _ _ h edge => keeps graph ok h (binding_steps ledger.1 edge)) u hr
  rcases run with exec | ⟨call, idle⟩ | ⟨returned, taken, _⟩
  · exact (cpu exec (acceptsAsm_quiet img) hu.1).2
  · obtain ⟨cur, _⟩ := hu
    cases call with
    | pop => exact ⟨rfl, rfl, trivial⟩
    | invoke => exact ⟨rfl, rfl, trivial⟩
    | @external _ _ f name a rest pc call ext missing =>
      rw [pc] at cur
      obtain ⟨r, row, quiet, _, here⟩ := cur
      simp only [call, List.all_cons, Bool.and_eq_true] at here
      have plain : accepts img (u.cpus c).arch.2.current r ⟨name, .call a⟩ = true := by
        cases asm : quietAsm a with
        | none => simpa [acceptsAsm, asm] using here.2.1
        | some k => exact absurd ⟨f, name, a, rest, pc, call, asm⟩ (idle k)
      exact absurd missing (resolveCall graph row quiet ext plain).1
  · rcases ledger.1 u l v taken with hw | ⟨_, idle⟩ | ⟨_, k, _, ran⟩
    · cases returned with
      | resume w f name a k rest rt pc body quietA =>
        rcases Solver.EndToEnd.SSA.frame hw c with same | exec
        · simp only [setControl, ↓reduceIte, pc, Effect.resume, Control.running.injEq] at same
          have len := congrArg (fun f => f.block.body.length) same
          simp [body] at len
        exact (cpu exec (acceptsAsm_quiet img) hu.1).2
    · cases returned with
      | resume w f name a k rest rt pc body quietA =>
        exact absurd ⟨f, name, a, rest, pc, body, quietA⟩ (idle k)
    · exact ⟨ran.preserves.1, ran.preserves.2, by cases returned; trivial⟩

end Solver.CallGraph.ReadOnly
