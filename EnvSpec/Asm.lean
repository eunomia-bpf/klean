import CompCert.Cfrontend.Csyntax

namespace EnvSpec
/-- Open obligations, never evidence of an instruction effect. -/
inductive PrivAsm where
  | cli | sti | mfence | rdmsr | wrmsr | x86TSO
  | dmb | dsb | isb | irqMask | irqUnmask | armLse
  | controlTransfer | unsupportedTarget | unresolved
  deriving Repr, BEq, DecidableEq

namespace Asm
inductive Kind where
  | unknown | emptyMemoryClobber | x86LockXadd | x86LockCmpxchg | x86LockRmw
  | x86Cli | x86Sti | x86Mfence
  | preemptInc | preemptDec | preemptAdd | preemptSub | preemptRead
  | preemptXadd | preemptCmpxchg | preemptAnd | preemptOr
  | armLse | armDmb | armDsb | armIsb | armIrqMask | armIrqUnmask
  deriving Repr, BEq, DecidableEq

/-- Zero-based instruction position and exact LLVM spellings, including escapes. -/
structure Site where
  block : String
  index : Nat
  result : Option String
  callbr : Bool
  successors : List String -- fallthrough first
  triple : String
  kind : Kind
  text : String
  flags : List String
  constraints : String
  clobbers : List String
  signature : String
  operands : List String
  deriving Repr, BEq, DecidableEq

structure Key where
  source : String
  function : String
  site : Site
  deriving Repr, BEq, DecidableEq

/-- Clobbers only. This asserts no hardware fence. -/
def Site.isBarrier (s : Site) : Bool :=
  s.kind == .emptyMemoryClobber && s.text.toList.all Char.isWhitespace &&
  !s.callbr && s.successors.isEmpty && s.operands.isEmpty &&
  s.result.isNone && s.signature == "void" && s.flags.contains "sideeffect" &&
  s.clobbers.contains "memory" &&
  s.constraints == String.intercalate "," (s.clobbers.map fun c => "~{" ++ c ++ "}")

inductive Boundary where | barrier | x86 | arm64 | trusted (reason : PrivAsm)
  deriving Repr, BEq, DecidableEq

/-- Explicit extraction tags take precedence over the target's mnemonic fallback. -/
def Site.boundary (s : Site) : Boundary :=
  if s.callbr || !s.successors.isEmpty then .trusted .controlTransfer
  else if s.isBarrier then .barrier
  else if s.text.toList.all Char.isWhitespace || s.kind == .emptyMemoryClobber then .trusted .unresolved
  else
    let arch := String.ofList (s.triple.toList.takeWhile (· != '-'))
    let cs := s.text.toList.dropWhile Char.isWhitespace
    let op := String.ofList ((cs.takeWhile fun c => !c.isWhitespace && c != ';').map Char.toLower)
    match s.kind with
    | .x86Cli => .trusted .cli
    | .x86Sti => .trusted .sti
    | .x86Mfence => .trusted .mfence
    | .armDmb => .trusted .dmb
    | .armDsb => .trusted .dsb
    | .armIsb => .trusted .isb
    | .armIrqMask => .trusted .irqMask
    | .armIrqUnmask => .trusted .irqUnmask
    | .armLse => .trusted .armLse
    | _ => match arch, op with
      | "x86_64", "rdmsr" => .trusted .rdmsr
      | "x86_64", "wrmsr" => .trusted .wrmsr
      | "x86_64", "cli" => .trusted .cli
      | "x86_64", "sti" => .trusted .sti
      | "x86_64", "mfence" => .trusted .mfence
      | "x86_64", _ => .x86
      | "aarch64", "dmb" => .trusted .dmb
      | "aarch64", "dsb" => .trusted .dsb
      | "aarch64", "isb" => .trusted .isb
      | "aarch64", _ => if s.kind == .unknown then .arm64 else .trusted .unresolved
      | _, _ => .trusted .unsupportedTarget
end Asm

def wordBytes (w : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map (fun i => BitVec.ofNat 8 ((w >>> (8 * i)).toNat % 256))

theorem wordBytes_length (w : BitVec 64) : (wordBytes w).length = 8 := by simp [wordBytes]
end EnvSpec
