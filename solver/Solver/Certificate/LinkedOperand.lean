import Solver.Certificate.LinkedValue
import Solver.Llvm.Effect
import EnvSpec.Asm

/-! Compare the selected accumulator observation with the emitted SSA.
For a system entry the observation is a fixed accumulator input of the
specified inline statement, independent of every other SSA register.
The handler, the other arguments and the continuation are outside it. -/
namespace Solver.Certificate.LinkedValue
open Klean.Llvm

private def statement (f : Fn) (site : EnvSpec.Asm.Site) : Option (Stmt × Call) := do
  let block ← f.blocks.find? (fun b => b.label == "entry")
  guard (block.label == site.block && !site.callbr && site.text == "syscall" &&
    site.signature == "i64" && site.flags.contains "sideeffect" &&
    "x86_64-".toList.isPrefixOf site.triple.toList)
  let st ← block.body[site.index]?
  let .call c := st.body | none
  let .asm "syscall" true := c.callee | none
  return (st, c)

/-- The original first-operand observation does not check the remaining constraints. -/
def input (f : Fn) (site : EnvSpec.Asm.Site) : Option Val := do
  let (_, c) ← statement f site
  guard ("={ax},{ax},".toList.isPrefixOf site.constraints.toList ||
    "={ax},0,".toList.isPrefixOf site.constraints.toList)
  c.args.head?

def agrees (f : Fn) (site : EnvSpec.Asm.Site) (n : Nat) : Bool :=
  match input f site with
  | some (.int 64 v) => mask 64 v == n
  | _ => false

def PairedEntry (f : Fn) (symbol : String) (site : EnvSpec.Asm.Site)
    (addr bias : Nat) (xs : Chunks) (n resume : Nat) : Prop :=
  f.name = symbol ∧ ∃ operand, input f site = some operand ∧
    ∀ rt, ∃ number, evalVal rt 64 operand = some number ∧ number = n ∧
      Verified addr bias xs (.enter number resume)

theorem pairedEntry {f : Fn} {symbol : String} {site : EnvSpec.Asm.Site}
    {addr bias n resume : Nat} {xs : Chunks}
    (ok : f.name = symbol ∧ agrees f site n = true ∧
      check (addr + bias) none xs = some (.enter n resume)) :
    PairedEntry f symbol site addr bias xs n resume := by
  obtain ⟨name, arg, code⟩ := ok
  unfold agrees at arg
  split at arg <;> try contradiction
  next v eq =>
    rw [← eq_of_beq arg] at code
    exact ⟨name, _, eq, fun _ => ⟨_, rfl, eq_of_beq arg, verified code⟩⟩

/-- Match the ordered constraints and type spellings to the site, and
the selected literal to the call. Other register values are not checked. -/
def numberInput (f : Fn) (site : EnvSpec.Asm.Site) (l : Solver.Isa.Syscall.Layout)
    (slot : Nat) : Option Int := do
  let (st, c) ← statement f site
  let some (.i 64) := c.ret | none
  let clobbers := site.clobbers.map fun r => "~{" ++ r ++ "}"
  let types := site.operands.map fun v => String.ofList (v.toList.takeWhile (!·.isWhitespace))
  guard (site.successors.isEmpty && site.result.isSome && site.result == st.result.map ("%" ++ ·) &&
    c.args.length == site.operands.length &&
    site.clobbers.contains "rcx" && site.clobbers.contains "r11" &&
    site.clobbers.all (fun r => site.clobbers.count r == 1 &&
      ["rcx", "r11", "memory", "cc", "dirflag", "fpsr", "flags"].contains r) &&
    site.constraints == String.intercalate "," (l.output :: l.inputs.map Prod.fst ++ clobbers) &&
    l.inputs.map Prod.snd == types)
  let .int 64 v ← c.args[slot]? | none
  guard (site.operands[slot]? == some ("i64 " ++ toString v))
  return v

def PairedNumber (f : Fn) (symbol : String) (site : EnvSpec.Asm.Site)
    (l : Solver.Isa.Syscall.Layout) (slot addr bias : Nat) (xs : Chunks) (n resume : Nat) : Prop :=
  f.name = symbol ∧ l.check slot = true ∧ ∃ v, numberInput f site l slot = some v ∧
    (∀ rt, evalVal rt 64 (.int 64 v) = some n) ∧
    VerifiedBy addr bias xs (.enter n resume) (Entry (List.replicate (xs.length - 1) .tau) n)

theorem pairedNumber {f : Fn} {symbol : String} {site : EnvSpec.Asm.Site}
    {l : Solver.Isa.Syscall.Layout} {slot addr bias n resume : Nat} {xs : Chunks}
    (ok : f.name = symbol ∧ l.check slot = true ∧
      (numberInput f site l slot).map (mask 64) = some n ∧
      check (addr + bias) none xs = some (.enter n resume)) :
    PairedNumber f symbol site l slot addr bias xs n resume := by
  obtain ⟨name, layout, arg, code⟩ := ok
  obtain ⟨v, value, rfl⟩ := Option.map_eq_some_iff.mp arg
  exact ⟨name, layout, v, value, fun _ => rfl, (verified code).entry⟩

def returns (f : Fn) (value : Nat) : Bool :=
  match f.blocks, f.ret with
  | [⟨"entry", [], .ret (some (.int _ v))⟩], .i w =>
    0 < w && w ≤ 64 && mask w v == maskU w value
  | _, _ => false

def PairedReturn (f : Fn) (symbol : String) (addr bias : Nat) (xs : Chunks) (v : Nat) : Prop :=
  f.name = symbol ∧ Verified addr bias xs (.ret v) ∧
    ∀ rt, runFn f 1 rt = some (.word (maskU f.ret.bits v))

theorem pairedReturn {f : Fn} {symbol : String} {addr bias v : Nat} {xs : Chunks}
    (ok : f.name = symbol ∧ returns f v = true ∧ check (addr + bias) none xs = some (.ret v)) :
    PairedReturn f symbol addr bias xs v := by
  obtain ⟨name, ret, code⟩ := ok
  refine ⟨name, verified code, fun rt => ?_⟩
  unfold returns at ret
  split at ret <;> try contradiction
  next _ val w blocks ty =>
    have eq := eq_of_beq (Bool.and_eq_true_iff.mp ret).2
    simp [runFn, blocks, ty, Ty.bits, runBlock, finish, evalScalar, eq]

/-- Select the first call in the entry block. No assumption about a
callee result, or about the execution after the jump, is required. -/
def callSite (f : Fn) (index : Nat) : Option Block := do
  let b ← f.blocks.find? (fun b => b.label == "entry")
  guard ((b.body.take index).all fun st => match st.body with
    | .call .. | .extram .. => false
    | _ => true)
  return { b with body := b.body.drop index }

def calls (f : Fn) (index : Nat) (name : String) : Bool :=
  match callSite f index with
  | some ⟨_, ⟨_, .call c⟩ :: _, _⟩ =>
    match c.callee with
    | .fn n => n == name && !Effect.localCall c && (memCall c).isNone
    | _ => false
  | _ => false

/-- The symbol-to-address association is part of the input inventory.
The target PC is recomputed from the signed displacement at the loaded PC. -/
def PairedTail (f : Fn) (symbol callee : String) (index addr bias : Nat)
    (xs : Chunks) (destination : Nat) : Prop :=
  f.name = symbol ∧ Verified addr bias xs (.tail (destination + bias)) ∧
  ∃ b, callSite f index = some b ∧ ∀ rt resolve, ∃ reply,
    Effect.next resolve ⟨f, b, rt⟩ = .vis (.call callee) reply

theorem pairedTail {f : Fn} {symbol callee : String} {index addr bias destination : Nat}
    {xs : Chunks}
    (ok : f.name = symbol ∧ calls f index callee = true ∧
      check (addr + bias) none xs = some (.tail (destination + bias))) :
    PairedTail f symbol callee index addr bias xs destination := by
  obtain ⟨name, call, code⟩ := ok
  refine ⟨name, verified code, ?_⟩
  unfold calls at call
  split at call <;> try contradiction
  next label st c rest term eq =>
    split at call <;> try contradiction
    next n target =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at call
      obtain ⟨⟨rfl, ext⟩, bytes⟩ := call
      refine ⟨_, eq, fun rt resolve => ?_⟩
      simp [Effect.next, Effect.internal, Effect.privateMem, ext, bytes, target]

end Solver.Certificate.LinkedValue
