import Solver.Binary.Artifact
import Solver.Binary.LinkedJumpTable
import Solver.Binary.MemLoop
import Solver.Binary.SyscallStub

/-! Recognition proposes a parametric summary. Replay compares the entire
instantiated instruction chain (including PC, displacement and length) with
a fresh lift. Path.steps then supplies the concrete byte-machine trace. -/
namespace Solver.Binary
open Solver.Core Solver.Machine.Arch.X86 _root_.X86 Transfer

inductive Family where
  | repeated (kind : Kind) (size : Size) (len : Nat)
  | counted (loop : Loop)
  | entry (moves : List Stub.Move)
  | branch (test : Stub.Branch)
  | ret
  deriving Repr

def Family.ops : Family → List Insn
  | .repeated k sz len => [repOp k sz len]
  | .counted l => l.ops
  | .entry ms => Stub.entry ms
  | .branch br => br.ops
  | .ret => [.user ⟨.ret, 1⟩]

def Family.Valid : Family → Prop
  | .counted l => l.valid
  | _ => True

instance (f : Family) : Decidable f.Valid := by
  cases f <;> unfold Family.Valid <;> simp only [Loop.valid] <;> infer_instance

private def transferKind : StringOp → Option Kind
  | .movs => some .copy
  | .stos => some .fill
  | _ => none

def move? : Insn → Option Stub.Move
  | .user ⟨.mov sz (.reg r false) (.reg s false), n⟩ => some ⟨sz, r, .reg s, n⟩
  | .user ⟨.mov sz (.reg r false) (.imm v), n⟩ => some ⟨sz, r, .imm v, n⟩
  | .user ⟨.mov sz (.reg r false) (.mem ea), n⟩ => some ⟨sz, r, .load ea, n⟩
  | .user ⟨.mov sz (.mem ea) (.reg r false), n⟩ => some ⟨sz, r, .store ea, n⟩
  | _ => none

def propose (ops : List Insn) : Option Family := do
  match ops with
  | [.user ⟨.repstrop .rep k sz, len⟩] => return .repeated (← transferKind k) sz len
  | [.user ⟨.strop k sz, n⟩, .user ⟨.un .dec width (.reg r false), d⟩,
      .user ⟨.jcc .ne _, j⟩] => return .counted ⟨← transferKind k, sz, r, width, n, d, j⟩
  | [.user ⟨.bin .cmp sz (.reg .rax false) (.imm v), n⟩, .user ⟨.jcc cc d, j⟩] =>
    return .branch ⟨sz, v, cc, d, n, j⟩
  | [.user ⟨.ret, 1⟩] => return .ret
  | _ =>
    let .trap :: rest := ops.reverse | none
    return .entry (← rest.reverse.mapM move?)

abbrev Chunks := List (List UInt8)

def summarize (pc : Nat) (chunks : Chunks) : Option Family := do
  let g ← lift (layout pc chunks)
  let f ← propose (g.map Prod.snd)
  guard (decide f.Valid && decide (g = chain (BitVec.ofNat 64 pc) f.ops))
  return f

theorem summarize_sound {pc : Nat} {chunks : Chunks} {f : Family}
    (ok : summarize pc chunks = some f) :
    f.Valid ∧ lift (layout pc chunks) = some (chain (BitVec.ofNat 64 pc) f.ops) := by
  simp only [summarize, Option.bind_eq_bind, Option.bind_eq_some_iff, guard,
    pure, Option.some.injEq] at ok
  obtain ⟨g, hg, _, _, _, h, rfl⟩ := ok
  split at h
  · next check =>
    obtain ⟨valid, eq⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨of_decide_eq_true valid, (of_decide_eq_true eq) ▸ hg⟩
  · contradiction

/-- An execution summary instantiated for the exact chain. The trap and
return fragments are independent so the handler must supply its own path. -/
def Summary (f : Family) (g : Graph) (pc : Val) : Prop :=
  ∀ (i : CpuId) (a : State), a.isa.rip = pc → a.isa.stopped = false →
  match f with
  | .entry ms => (a.read .efer)[0] = true →
      Path g i a (Stub.trace ms i a) (syscall (Stub.shuffle ms a))
  | .branch br => Path g i a [.tau, .tau] (br.resume a)
  | .ret => canonical (a.isa.readMem .q (a.isa.regs.get .rsp)) = true →
      Path g i a [.tau] (Stub.popReturn a)
  | .repeated k sz len =>
    let n := (a.isa.regs.get .rcx).toNat
    ∃ z, Path g i a (List.replicate (n+1) .tau) z ∧
      z.isa.mem = run n (plan k sz a.isa) a.isa.mem ∧ z.isa.regs.get .rcx = 0 ∧
      z.isa.rip = a.isa.rip + BitVec.ofNat 64 len
  | .counted l => canonical a.isa.rip = true → ∀ n, (l.count a).toNat = n+1 →
    ∃ z, Path g i a (List.replicate ((n+1)*3) .tau) z ∧
      z.isa.mem = run (n+1) (plan l.kind l.size a.isa) a.isa.mem ∧
      l.count z = 0 ∧ z.isa.rip = l.exitPC a.isa.rip

theorem Family.sound {f : Family} (valid : f.Valid) (pc : Val) :
    Summary f (chain pc f.ops) pc := by
  rintro i a rfl live
  cases f with
  | entry ms => exact Stub.enters ms i a (List.Subset.refl _) live
  | branch br => exact Stub.returns br i a (List.Subset.refl _) live
  | ret => exact Stub.leafReturn i a (.head _) live
  | repeated k sz len => exact Transfer.repeated k sz len i a (.head _) live _ rfl
  | counted l => exact fun hc => l.counted i a valid (List.Subset.refl _) hc live

open Solver.Machine.Image in
def Realized (code : List Slice) (g : Graph) : Prop :=
  ∀ {file : ByteArray} {img : Image} {before : PhysicalMemory},
    parse file false = some img →
    (∀ s ∈ code, window img (fun addr => (find img addr).any (·.exec))
      s.pc s.bytes.length = some s.bytes) →
    ∀ {p : Platform} (s : MachineState (platform p)), s.memory = load img before →
    ∀ {i a tr z}, (s.cpus i).arch = a → Path g i a tr z →
      ∃ t, Steps (machine p (fromBytes code)) s tr t ∧ (t.cpus i).arch = z

theorem realized {code : List Slice} {g : Graph} (ok : lift code = some g) : Realized code g := by
  intro file img before parsed agree p s mem i a tr z start path
  exact path.steps ok s (mem.symm ▸ bound_elf parsed before agree) start

def Certified (pc : Nat) (chunks : Chunks) : Prop :=
  ∃ f g, summarize pc chunks = some f ∧ lift (layout pc chunks) = some g ∧
    Summary f g (BitVec.ofNat 64 pc) ∧ Realized (layout pc chunks) g

theorem certify {pc : Nat} {chunks : Chunks} (ok : (summarize pc chunks).isSome = true) :
    Certified pc chunks := by
  obtain ⟨f, h⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨valid, lifted⟩ := summarize_sound h
  exact ⟨f, _, h, lifted, Family.sound valid _, realized lifted⟩

def Lifted (code : List Slice) : Prop :=
  ∃ g, lift code = some g ∧ Realized code g ∧ ∀ p, Nonempty
      (ForwardSim (machine p (fromBytes code)) (machine p (fromGraph g)) some)

theorem lifted {code : List Slice} (ok : (lift code).isSome = true) : Lifted code := by
  obtain ⟨g, h⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨g, h, realized h, fun p => ⟨simulation p h⟩⟩

end Solver.Binary
