import CompCert.Cfrontend.Csyntax

/-! Inline assembly obligations and trust boundaries. Import Klean.Isa for
proof-bearing contracts. Extraction needs only the site representation. -/
namespace EnvSpec

/-- Assumptions that require a separate audit. An unresolved entry is an
open obligation, never evidence of an instruction effect. -/
inductive PrivAsm where
  | cli | sti | mfence | rdmsr | wrmsr | x86TSO
  | dmb | dsb | isb | irqMask | irqUnmask | armLse
  | controlTransfer | unsupportedTarget | unresolved
  deriving Repr, BEq, DecidableEq

namespace Asm

/-- Syntactic classes of LLVM inline assembly. Classification alone does
not discharge an ISA contract. -/
inductive Kind where
  | unknown | emptyMemoryClobber
  | x86LockXadd | x86LockCmpxchg | x86LockRmw
  | x86Cli | x86Sti | x86Mfence
  | preemptInc | preemptDec | preemptAdd | preemptSub | preemptRead
  | preemptXadd | preemptCmpxchg | preemptAnd | preemptOr
  | armLse | armDmb | armDsb | armIsb | armIrqMask | armIrqUnmask
  deriving Repr, BEq, DecidableEq

/-- An extracted contract obligation, located by block and zero-based instruction
index within a function. Keep LLVM spellings, including escapes in the text key,
the full constraint string and typed operands even for unrecognized templates. -/
structure Site where
  block : String
  index : Nat
  result : Option String
  callbr : Bool
  /-- Fallthrough followed by every indirect destination of a callbr. -/
  successors : List String
  triple : String
  kind : Kind
  text : String
  flags : List String
  constraints : String
  clobbers : List String
  signature : String
  operands : List String
  deriving Repr, BEq, DecidableEq

/-- Two translation units can contain identical block labels and templates. -/
structure Key where
  source : String
  function : String
  site : Site
  deriving Repr, BEq, DecidableEq

/-- An empty side-effecting LLVM statement without any input or result.
Only clobber constraints are permitted. This asserts no hardware fence. -/
def Site.isBarrier (s : Site) : Bool :=
  s.kind == .emptyMemoryClobber && s.text.toList.all Char.isWhitespace &&
  !s.callbr && s.successors.isEmpty && s.operands.isEmpty &&
  s.result.isNone && s.signature == "void" && s.flags.contains "sideeffect" &&
  s.clobbers.contains "memory" &&
  s.constraints == String.intercalate "," (s.clobbers.map fun c => "~{" ++ c ++ "}")

inductive Boundary where
  | barrier | x86 | arm64 | trusted (reason : PrivAsm)
  deriving Repr, BEq, DecidableEq

-- Character-list operations also reduce when proving a concrete lookup in Lean.
private def mnemonic (text : String) : String :=
  let cs := text.toList.dropWhile Char.isWhitespace
  String.ofList ((cs.takeWhile fun c => !c.isWhitespace && c != ';').map Char.toLower)

/-- Route an extracted site before consulting the reviewed instruction
bindings. A recognized template by itself never provides an ISA proof. -/
def Site.boundary (s : Site) : Boundary :=
  if s.callbr || !s.successors.isEmpty then .trusted .controlTransfer
  else if s.isBarrier then .barrier
  else if s.text.toList.all Char.isWhitespace then .trusted .unresolved
  else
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
    | .emptyMemoryClobber => .trusted .unresolved
    | _ =>
      match String.ofList (s.triple.toList.takeWhile (· != '-')) with
      | "x86_64" =>
        match mnemonic s.text with
        | "rdmsr" => .trusted .rdmsr
        | "wrmsr" => .trusted .wrmsr
        | "cli" => .trusted .cli
        | "sti" => .trusted .sti
        | "mfence" => .trusted .mfence
        | _ => .x86
      | "aarch64" =>
        match mnemonic s.text with
        | "dmb" => .trusted .dmb
        | "dsb" => .trusted .dsb
        | "isb" => .trusted .isb
        | _ => if s.kind == .unknown then .arm64 else .trusted .unresolved
      | _ => .trusted .unsupportedTarget

end Asm

/-- Byte view of a CompCert machine word: 64-bit word to 8 little-endian bytes. -/
def wordBytes (w : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map (fun i => BitVec.ofNat 8 ((w >>> (8 * i)).toNat % 256))

/-- `wordBytes` has exactly 8 bytes. -/
theorem wordBytes_length (w : BitVec 64) : (wordBytes w).length = 8 := by
  simp [wordBytes]

end EnvSpec
