import Solver.Certificate.FrameContract
import Solver.CallGraph.ABIProjection
import Solver.Core.CallerContracts
import Solver.Binary.NativeCells
import Solver.Binary.Forward

/-! Parametric write contracts at linked cutpoints. The stream is unbounded.
A resident buffer and an ISA execution additionally require non-wrapping
addresses. File extraction, installation, dispatch and the code between
the certified fragments are separate obligations. -/
namespace Solver.Certificate.CrossLayerUnbounded
open Solver.Core Solver.Core.ByteEffects Solver.Core.Separation Solver.CallGraph
open Solver.Binary

/-- An exact instruction window within a symbol. All PCs are link-time PCs. -/
structure Site where
  name : String
  entry : Nat
  size : Nat
  offset : Nat
  code : Chunks
  deriving DecidableEq

def Site.pc (s : Site) := s.entry + s.offset
def Site.endPC (s : Site) := s.pc + s.code.flatten.length

def Site.valid (s : Site) : Bool :=
  !s.name.isEmpty && !s.code.isEmpty && s.code.all (fun b => 0 < b.length && b.length ≤ 15) &&
  s.endPC ≤ s.entry + s.size && s.entry + s.size ≤ 2^64

structure UserProgram where
  prepare : Site
  retry : Site
  repeatBlock : Site
  test : Site
  epilogue : Site
  invoke : Site
  plt : Site
  stop : Site
  stopPLT : Site
  deriving DecidableEq

structure LibcWrapper where
  marshal : Site
  bridge : Site
  enter : Site
  result : Site
  tls : Site
  quit : Site
  terminate : Site
  deriving DecidableEq

structure KernelHandler where
  dispatch : Site
  forward : Site
  limit : Site
  count : Site
  reject : Site
  buffer : Site
  copy : Site
  leave : Site
  finish : Site
  target : Site
  deriving DecidableEq

structure LinkedBindingCert where
  user : UserProgram
  lib : LibcWrapper
  os : KernelHandler
  slot : Nat
  stopSlot : Nat
  cap : Nat
  maxError : Nat
  number : Nat
  stopNumber : Nat
  deriving DecidableEq

private def relative (pc : Nat) (disp : X86.Val) :=
  (BitVec.ofNat 64 pc + disp).toNat

private def direct (s : Site) (i : Nat) (dest : Site) (jump := false) : Bool := Id.run do
  let some bs := s.code[i]? | return false
  let pc := s.pc + (s.code.take (i+1)).flatten.length
  match decode bs with
  | some (.user ⟨.call (.rel d), _⟩) => return !jump && relative pc d == dest.entry
  | some (.user ⟨.jmp (.rel d), _⟩) => return jump && relative pc d == dest.entry
  | _ => return false

private def indirect (s : Site) (slot : Nat) : Bool :=
  match s.code.map decode with
  | [some (.user ⟨.jmp (.indirect (.mem ea)), _⟩)] =>
    ea.ripRel && ea.index.isNone && ea.base.isNone && ea.seg.isNone &&
      relative s.endPC ea.disp == slot
  | _ => false

private def ops (s : Site) : Option (List X86.Op) :=
  s.code.mapM fun b => do
    let .user u ← decode b | none
    return u.op

private def limitOK (s : Site) (cap : Nat) : Bool :=
  match ops s with
  | some [.mov .d (.reg r false) (.imm v), .bin .cmp .q (.reg a false) (.reg b false),
      .cmov .b .q d (.reg c false)] =>
    r == b && r == d && a == c && a != b && v.toNat == cap
  | _ => false

private def resultOK (s tls : Site) (bound : Nat) : Bool :=
  match ops s with
  | some [.mov .q (.reg .rax false) (.reg .rdi false),
      .bin .cmp .q (.reg .rdi false) (.imm v), .jcc .b d,
      .push .q (.reg r false), .un .neg .d (.reg .rax false),
      .mov .q (.reg a false) (.reg .rax false), .call _,
      .mov .d (.mem ea) (.reg b false), .mov .q (.reg .rax false) (.imm neg),
      .pop .q (.reg c false), .ret] =>
    (-v).toNat == bound && neg == -1 && r == a && a == b && b == c &&
      ea == {base := some .rax} && direct s 6 tls &&
      relative (s.pc + (s.code.take 3).flatten.length) d == s.endPC - 1
  | _ => false

private def routeOK (b : LinkedBindingCert) : Bool :=
  let u := b.user
  let l := b.lib
  let k := b.os
  [u.prepare,u.retry,u.repeatBlock,u.test,u.epilogue,u.invoke,u.plt,u.stop,u.stopPLT,l.marshal,l.bridge,l.enter,
    l.result,l.tls,l.quit,l.terminate,k.dispatch,k.forward,k.limit,k.count,k.reject,
    k.buffer,k.copy,k.leave,k.finish,k.target].all Site.valid &&
  direct u.prepare 0 u.retry && direct u.retry 0 u.invoke &&
  direct u.invoke 3 u.plt && indirect u.plt b.slot && u.plt.name == l.marshal.name &&
  direct u.stop 0 u.stopPLT && indirect u.stopPLT b.stopSlot &&
  u.stopPLT.name == l.quit.name && b.slot != b.stopSlot &&
  direct l.marshal 8 l.bridge && direct l.marshal 11 l.result true &&
  direct l.bridge 0 l.enter true && resultOK l.result l.tls b.maxError &&
  direct l.quit 0 l.terminate && direct k.dispatch 0 k.forward true &&
  direct k.forward 0 k.limit && limitOK k.limit b.cap && direct k.buffer 0 k.copy &&
  direct k.finish 0 k.target && k.target.offset == 0

/-- The projected register shuffle just before the architectural trap. -/
def trapMoves : List Stub.Move :=
  [⟨.q,.rax,.reg .rbx,3⟩, ⟨.q,.rdi,.reg .rdx,3⟩, ⟨.q,.rsi,.reg .rcx,3⟩,
   ⟨.q,.rdx,.reg .r8,3⟩, ⟨.q,.r10,.reg .r9,3⟩, ⟨.q,.r8,.reg .r11,3⟩,
   ⟨.q,.r9,.reg .r14,3⟩]

def countMove : Stub.Move := ⟨.q,.rax,.reg .rdx,3⟩

def exitMoves (number : Nat) : List Stub.Move :=
  [⟨.d,.rax,.imm (BitVec.ofNat 64 number),5⟩]

def Functional (g : Graph) : Prop :=
  ∀ a ∈ g, ∀ b ∈ g, a.1 = b.1 → a.2 = b.2

instance (g : Graph) : Decidable (Functional g) := by
  unfold Functional
  infer_instance

def Decodes (s : Site) (instructions : List Insn) :=
  lift (layout s.pc s.code) = some (chain (BitVec.ofNat 64 s.pc) instructions) ∧
    Functional (chain (BitVec.ofNat 64 s.pc) instructions)

instance (s : Site) (ops : List Insn) : Decidable (Decodes s ops) := by
  unfold Decodes
  infer_instance

def copyFamily := Family.repeated .copy .b 2

private def copyOK (s : Site) : Bool :=
  match summarize s.pc s.code with
  | some (.repeated .copy .b 2) => true
  | _ => false

private def marshalOK (b : LinkedBindingCert) : Bool :=
  match ops b.lib.marshal with
  | some [.push .q _, .mov .q (.reg .rcx false) (.reg .rdx false),
      .mov .q (.reg .rdx false) (.reg .rsi false), .movx .sign .q .d .rsi (.reg .rdi false),
      .mov .q (.mem _) (.imm _), .mov .d (.reg .rdi false) (.imm num),
      .bin .xor .d _ _, .bin .xor .d _ _, .call _,
      .mov .q (.reg .rdi false) (.reg .rax false), .pop .q _, .jmp _] =>
    num.toNat == b.number
  | _ => false

def arg1 : Stub.Move := ⟨.d,.rdi,.reg .rbp,2⟩
def arg2 : Stub.Move := ⟨.q,.rsi,.reg .r14,3⟩
def arg3 : Stub.Move := ⟨.q,.rdx,.reg .rbx,3⟩

def callerOps (b : LinkedBindingCert) : List Insn :=
  let d := BitVec.ofNat 64 b.user.plt.pc - (BitVec.ofNat 64 b.user.invoke.pc + 13)
  [arg1.insn, arg2.insn, arg3.insn, .user ⟨.call (.rel d), 5⟩]

def denied (b : LinkedBindingCert) := match decode (b.os.reject.code.headD []) with
  | some (.user ⟨.mov .q (.reg .rax false) (.imm x), _⟩) => (-x).toNat
  | _ => 0

def rejectMove (b : LinkedBindingCert) : Stub.Move :=
  ⟨.q,.rax,.imm (-(BitVec.ofNat 64 (denied b))),7⟩

def leafOps (m : Stub.Move) : List Insn := [m.insn, .user ⟨.ret,1⟩]

def Site.headWindow (s : Site) (n : Nat) : Site := { s with code := s.code.take n }

def threshold (b : LinkedBindingCert) := -(BitVec.ofNat 64 b.maxError)
def passPC (b : LinkedBindingCert) := BitVec.ofNat 64 (b.lib.result.endPC - 1)
def failPC (b : LinkedBindingCert) := BitVec.ofNat 64 b.lib.result.pc + 12
def guardMove : Stub.Move := ⟨.q,.rax,.reg .rdi,3⟩

def guardOps (b : LinkedBindingCert) : List Insn :=
  [guardMove.insn, .user ⟨.bin .cmp .q (.reg .rdi) (.imm (threshold b)), 7⟩,
    .user ⟨.jcc .b (passPC b - failPC b), 2⟩]

def exitCall (b : LinkedBindingCert) : Insn :=
  let next := BitVec.ofNat 64 b.os.finish.pc + 5
  .user ⟨.call (.rel (BitVec.ofNat 64 b.os.target.entry - next)), 5⟩

def returnSite (s : Site) (skip : Nat) : Site :=
  { s with offset := s.offset + (s.code.take skip).flatten.length, code := s.code.drop skip }

def errnoStore : Stub.Move := ⟨.d, .rbx, .store {base := some .rax}, 2⟩
def minusOne : Stub.Move := ⟨.q, .rax, .imm (-1), 7⟩

def errorOps : List Insn :=
  [errnoStore.insn, minusOne.insn, .user ⟨.pop .q (.reg .rbx),1⟩, .user ⟨.ret,1⟩]

def updateSite (b : LinkedBindingCert) := returnSite b.user.retry 3

def loopDisplacement (b : LinkedBindingCert) : X86.Val :=
  match decode ((updateSite b).code.getLast?.getD []) with
  | some (.user ⟨.jmp (.rel d), _⟩) => d
  | _ => 0

def header (b : LinkedBindingCert) :=
  BitVec.ofNat 64 (updateSite b).pc + 11 + loopDisplacement b

def updateOps (b : LinkedBindingCert) : List Insn :=
  [.user ⟨.bin .add .q (.reg .rbx) (.reg .rax), 3⟩,
   .user ⟨.bin .add .q (.reg .r15) (.reg .rax), 3⟩,
   .user ⟨.bin .sub .q (.reg .r14) (.reg .rax), 3⟩,
   .user ⟨.jmp (.rel (loopDisplacement b)), 2⟩]

def bodyPC (b : LinkedBindingCert) := header b + 5
def donePC (b : LinkedBindingCert) := BitVec.ofNat 64 b.user.epilogue.pc
def testOps (b : LinkedBindingCert) : List Insn :=
  [.user ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩,
   .user ⟨.jcc .e (donePC b - bodyPC b), 2⟩]

def resultMove : Stub.Move := ⟨.q, .rax, .reg .rbx, 3⟩
def epilogueOps : List Insn :=
  [resultMove.insn, .user ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩,
   .user ⟨.pop .q (.reg .rbx),1⟩, .user ⟨.pop .q (.reg .r14),2⟩,
   .user ⟨.pop .q (.reg .r15),2⟩, .user ⟨.pop .q (.reg .rbp),1⟩, .user ⟨.ret,1⟩]

def nextRead (b : LinkedBindingCert) :=
  let site := b.user.repeatBlock
  match decode (site.code.getLast?.getD []) with
  | some (.user ⟨.jcc .e d, _⟩) => BitVec.ofNat 64 site.pc + 8 + d
  | _ => 0

def repeatOps (b : LinkedBindingCert) : List Insn :=
  let pc := BitVec.ofNat 64 b.user.repeatBlock.pc
  [.user ⟨.bin .add .q (.reg .r15) (.reg .r13), 3⟩,
   .user ⟨.bin .test .q (.reg .rbx) (.reg .rbx), 3⟩,
   .user ⟨.jcc .e (nextRead b - (pc + 8)), 2⟩]

def preparedCall (b : LinkedBindingCert) : Insn :=
  let pc := BitVec.ofNat 64 b.user.prepare.pc + 5
  .user ⟨.call (.rel (BitVec.ofNat 64 b.user.retry.entry - pc)), 5⟩

def LoopOK (b : LinkedBindingCert) :=
  b.user.test.entry = b.user.retry.entry ∧ b.user.epilogue.entry = b.user.retry.entry ∧
  header b = BitVec.ofNat 64 b.user.test.pc ∧
  Decodes b.user.test (testOps b) ∧ Decodes b.user.epilogue epilogueOps ∧
  b.user.repeatBlock.entry = b.user.prepare.entry ∧
  b.user.prepare.entry ≤ (nextRead b).toNat ∧ (nextRead b).toNat < b.user.prepare.pc ∧
  Decodes b.user.repeatBlock (repeatOps b) ∧ Decodes b.user.prepare [preparedCall b]

instance (b : LinkedBindingCert) : Decidable (LoopOK b) := by
  unfold LoopOK
  infer_instance

def Endpoints (b : LinkedBindingCert) : Prop :=
  Decodes b.user.invoke (callerOps b) ∧
  Decodes b.os.reject (leafOps (rejectMove b)) ∧
  0 < denied b ∧ denied b ≤ b.maxError ∧
  b.user.invoke.endPC = b.user.invoke.pc + 13 ∧
  Decodes (b.lib.result.headWindow 3) (guardOps b) ∧ Decodes b.os.finish [exitCall b] ∧
  Decodes (updateSite b) (updateOps b) ∧ b.user.retry.entry ≤ (header b).toNat ∧
  (header b).toNat < b.user.retry.pc ∧
  Decodes (returnSite b.lib.result 7) errorOps ∧
  Decodes (returnSite b.lib.result 10) [.user ⟨.ret,1⟩] ∧
  passPC b = BitVec.ofNat 64 (returnSite b.lib.result 10).pc

instance (b : LinkedBindingCert) : Decidable (Endpoints b) := by
  unfold Endpoints
  infer_instance

def wellLinked (proposed : LinkedBindingCert) : Bool :=
  (routeOK proposed && marshalOK proposed && decide (LoopOK proposed) && decide (Endpoints proposed)) &&
  decide (0 < proposed.cap ∧ proposed.cap < 2^63 ∧ 0 < proposed.maxError ∧
          proposed.maxError < 2^31 ∧ proposed.stopNumber < 2^32) &&
  decide (Decodes proposed.lib.enter (Stub.entry trapMoves)) &&
  decide (Decodes proposed.lib.terminate (Stub.entry (exitMoves proposed.stopNumber))) &&
  decide (Decodes proposed.os.count [countMove.insn, .user ⟨.ret,1⟩]) &&
  decide (proposed.os.leave.code.flatten.map UInt8.toBitVec = Solver.Isa.Syscall.Direction.leave.bytes) &&
  copyOK proposed.os.copy

/-- The reference is supplied independently of the proposed witness.
Both byte-for-byte identity and a semantic check of the route are required. -/
def checkBinding (reference proposed : LinkedBindingCert) : Bool :=
  decide (proposed = reference) && wellLinked proposed

structure LinkedTriple where
  image : LinkedBindingCert
  checked : wellLinked image = true

theorem checkBinding_sound {r b : LinkedBindingCert} (h : checkBinding r b = true) :
    b = r ∧ wellLinked b = true := by
  simpa only [checkBinding, Bool.and_eq_true_iff, decide_eq_true_eq] using h

theorem linked_fragments (t : LinkedTriple) :
    let b := t.image
    (0 < b.cap ∧ b.cap < 2^63 ∧ 0 < b.maxError ∧ b.maxError < 2^31 ∧ b.stopNumber < 2^32) ∧
    Decodes b.lib.enter (Stub.entry trapMoves) ∧
    Decodes b.lib.terminate (Stub.entry (exitMoves b.stopNumber)) ∧
    Decodes b.os.count [countMove.insn, .user ⟨.ret,1⟩] ∧
    Solver.Isa.Syscall.Effect .leave (b.os.leave.code.flatten.map UInt8.toBitVec) ∧
    Transfer.Forward.Verified (layout b.os.copy.pc b.os.copy.code)
      (BitVec.ofNat 64 b.os.copy.pc) copyFamily := by
  have h := t.checked
  simp only [wellLinked, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, bounds⟩, enter⟩, stop⟩, count⟩, leave⟩, copy⟩ := h
  refine ⟨bounds, enter, stop, count, Solver.Isa.Syscall.effect .leave leave.symm,
    Transfer.Forward.verified ?_ rfl⟩
  unfold copyOK at copy
  split at copy
  · assumption
  · contradiction

abbrev Payload := Array UInt8

inductive ObservedSink where
  | copy
  | discard
  deriving DecidableEq

def ObservedSink.output (sink : ObservedSink) (bytes : Payload) : Payload :=
  match sink with
  | .copy => bytes
  | .discard => #[]

inductive ErrorOutcome where
  | negative (errno : Nat)
  | short (count : Nat)
  deriving DecidableEq

def ErrorOutcome.Valid (maxError cap n : Nat) : ErrorOutcome → Prop
  | .negative e => 0 < e ∧ e ≤ maxError
  | .short k => k < n ∧ k ≤ cap

def ErrorOutcome.count : ErrorOutcome → Nat
  | .negative _ => 0
  | .short k => k

def ErrorOutcome.raw : ErrorOutcome → Int
  | .negative e => -(e : Int)
  | .short k => k

def ErrorOutcome.result : ErrorOutcome → Int
  | .negative _ => -1
  | .short k => k

def ErrorOutcome.error : ErrorOutcome → Option Nat
  | .negative e => some e
  | .short _ => none

/-- Only the low word of the TLS slot is written. The optional resident
window may be smaller than the stream. The observation itself never wraps. -/
structure Frame where
  input : PhysAddr
  inputSize : Nat
  buffer : PhysAddr
  capacity : Nat
  tls : PhysAddr
  visible : Region
  caller : ABIState AMD64 Nat
  memory : PhysicalMemory

def Frame.writable (F : Frame) := union (span F.buffer F.capacity) (span F.tls 4)
def Frame.protectedBytes (F : Frame) := union (span F.input F.inputSize) F.visible

structure Frame.Valid (F : Frame) : Prop where
  aligned : F.caller.sp % 16 = 0
  source : F.input.toNat + F.inputSize ≤ 2^64
  destination : F.buffer.toNat + F.capacity ≤ 2^64
  errnoSlot : NativeCells.check F.tls.toNat 4 F.tls 4 = true
  privateSlot : Disjoint (span F.buffer F.capacity) (span F.tls 4)
  separate : Disjoint F.writable F.protectedBytes
  callerSeparate : Disjoint (span F.input F.inputSize) F.visible

def Resident (F : Frame) (payload : Payload) (n : Nat) : Prop :=
  n ≤ F.inputSize ∧ Array.ofFn (NativeCells.cell F.memory F.input n) = payload.extract 0 n

/-- Complete requests retry positive transfers. A supplied external outcome
ends at the first wrapper return, before any application retry policy. -/
structure Request where
  link : LinkedTriple
  payload : Payload
  n : Nat
  frame : Frame
  sink : ObservedSink
  failure : Option ErrorOutcome

structure Cursor where
  bytes : Payload
  offset : Nat
  observed : Payload

def Request.amount (q : Request) (c : Cursor) :=
  match q.failure with
  | none => min q.link.image.cap (c.bytes.size - c.offset)
  | some err => err.count

def Request.raw (q : Request) (c : Cursor) : Int :=
  match q.failure with
  | none => q.amount c
  | some err => err.raw

def translate (limit : Nat) (raw : Int) : Int × Option Nat :=
  if -(limit : Int) ≤ raw ∧ raw < 0 then (-1, some raw.natAbs) else (raw, none)

def returned (a : ABIState AMD64 Nat) (pc : Nat) (value : Int) : ABIState AMD64 Nat :=
  { a with pc, regs := fun r => if r = .rax then (BitVec.ofInt 64 value).toNat else a.regs r }

structure Receipt where
  total : Int
  raw : Int
  result : Int
  errno : Option Nat
  observed : Payload
  abi : ABIState AMD64 Nat

def Request.receipt (q : Request) (c : Cursor) (out : Payload) (raw : Int) : Receipt :=
  let answer := translate q.link.image.maxError raw
  ⟨(c.offset : Int) + answer.1, raw, answer.1, answer.2, out,
    returned q.frame.caller q.link.image.user.invoke.endPC answer.1⟩

inductive Destination where
  | prepared
  | copied (c : Cursor) (raw : Int)

inductive Phase where
  | walk (source : Payload) (stop : Nat) (acc : Payload) (dest : Destination)
  | start (c : Cursor)
  | wrapper (c : Cursor)
  | trap (c : Cursor)
  | kernel (c : Cursor)
  | sysret (c : Cursor) (out : Payload) (raw : Int)
  | resume (c : Cursor) (out : Payload) (raw : Int)
  | back (c : Cursor) (r : Receipt)
  | quit (r : Receipt)
  | exitTrap (r : Receipt)
  | group (r : Receipt)
  | halt (pc : Nat) (r : Receipt)

def Destination.land (acc : Payload) : Destination → Phase
  | .prepared => .start ⟨acc, 0, #[]⟩
  | .copied c raw => .sysret c acc raw

def initialPhase (q : Request) : Phase := .walk q.payload q.n #[] .prepared

def Request.service (q : Request) (c : Cursor) : Phase :=
  match q.sink with
  | .discard => .sysret c #[] (q.raw c)
  | .copy => .walk c.bytes (c.offset + q.amount c) c.observed (.copied c (q.raw c))

def Request.continueAt (q : Request) (c : Cursor) (r : Receipt) : Phase :=
  if q.failure = none ∧ r.total.toNat < c.bytes.size then
    .start ⟨c.bytes, r.total.toNat, r.observed⟩
  else .quit r

/-- An out-of-bounds load is stuck, never padded. Termination therefore
requires the range proof for every read of both loops. -/
def advance (q : Request) : Phase → Option Phase
  | .walk src stop acc dest =>
    if acc.size < stop then
      src[acc.size]?.map fun byte => .walk src stop (acc.push byte) dest
    else some (dest.land acc)
  | .start c => some (.wrapper c)
  | .wrapper c => some (.trap c)
  | .trap c => some (.kernel c)
  | .kernel c => some (q.service c)
  | .sysret c out raw => some (.resume c out raw)
  | .resume c out raw => some (.back c (q.receipt c out raw))
  | .back c r => some (q.continueAt c r)
  | .quit r => some (.exitTrap r)
  | .exitTrap r => some (.group r)
  | .group r => some (.halt q.link.image.os.target.entry r)
  | .halt .. => none

def label (q : Request) : Phase → Label
  | .trap _ => .vis (.syscallEnter 0 q.link.image.number)
  | .sysret .. => .vis (.syscallReturn 0)
  | .exitTrap _ => .vis (.syscallEnter 0 q.link.image.stopNumber)
  | _ => .tau

def store (q : Request) (m : PhysicalMemory) : Phase → PhysicalMemory
  | .sysret _ out _ =>
    write m q.frame.buffer (min q.frame.capacity out.size) (fun i => out[i]?.getD 0)
  | .resume _ _ raw =>
    match (translate q.link.image.maxError raw).2 with
    | some e => write m q.frame.tls 4 (fun i => UInt8.ofNat (e >>> (8*i)))
    | none => m
  | _ => m

def cutpoints : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Phase, Unit, Unit, Unit, Unit⟩

abbrev State := MachineState cutpoints

def initial (q : Request) : State :=
  ⟨fun _ => ⟨(),(),(),()⟩, q.frame.memory, initialPhase q, fun _ => (), (), (), ()⟩

def execution (q : Request) : MachineSemantics cutpoints where
  step s l t := ∃ p, advance q s.memorySys = some p ∧ l = label q s.memorySys ∧
    t = { s with memorySys := p, memory := store q s.memory s.memorySys }

def At (p : Phase) (s : State) : Prop := s.memorySys = p
abbrev Block (q : Request) (p r : Phase) := BlockSpec (execution q).edge (At p) (At r)

variable {q : Request} {p r z : Phase}

private theorem tick (h : advance q p = some r) : Block q p r := by
  constructor
  intro s start
  have eq : advance q s.memorySys = some r := by rw [show s.memorySys = p from start, h]
  refine ⟨⟨_, _, r, eq, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, t, next, _, rfl⟩
  exact .done (show t = r from Option.some.inj (next.symm.trans eq))

private theorem thenReach {Q : State → Prop} (b : Block q p r)
    (next : ∀ s, At r s → MustReach (execution q).edge Q s) :
    BlockSpec (execution q).edge (At p) Q := by
  constructor
  intro s h
  obtain ⟨progress, all⟩ := b.run s h
  exact ⟨progress, fun u step => (all u step).bind next⟩

private theorem seq (first : Block q p r) (second : Block q r z) : Block q p z :=
  thenReach first fun s h => .of_step (second.run s h)

def remaining (stop i : Nat) := stop - i

theorem rank_decreases {i stop : Nat} (more : i < stop) :
    remaining stop (i+1) < remaining stop i := by unfold remaining; omega

/-- The accumulator is exactly the consumed prefix, including when a new
system call continues a previous short transfer. -/
theorem walk_total (q : Request) (src : Payload) (stop : Nat) (dest : Destination)
    (bound : stop ≤ src.size) {i : Nat} (lo : i ≤ stop) :
    Block q (.walk src stop (src.extract 0 i) dest) (dest.land (src.extract 0 stop)) := by
  let inv := fun j (s : State) => j ≤ stop ∧ At (.walk src stop (src.extract 0 j) dest) s
  let goal := At (dest.land (src.extract 0 stop))
  have sim : CutpointSim (execution q).edge inv goal (remaining stop) (· < ·) := by
    refine ⟨Nat.lt_wfRel.wf, fun j => ⟨?_⟩⟩
    rintro s ⟨hj, pos⟩
    have size : (src.extract 0 j).size = j := by simp [Nat.min_eq_left (Nat.le_trans hj bound)]
    by_cases more : j < stop
    · have read := Nat.lt_of_lt_of_le more bound
      have step : Block q (.walk src stop (src.extract 0 j) dest)
          (.walk src stop (src.extract 0 (j+1)) dest) := by
        apply tick
        rw [advance, size, ite_eq_left more, Array.getElem?_eq_getElem read,
          Array.extract_succ_right (Nat.zero_lt_succ j) read]
        rfl
      obtain ⟨progress, all⟩ := step.run s pos
      exact ⟨progress, fun u e => (all u e).mono fun _ h =>
        .inr ⟨j+1, ⟨more, h⟩, rank_decreases more⟩⟩
    · have eq : j = stop := by omega
      subst j
      have step : Block q (.walk src stop (src.extract 0 stop) dest)
          (dest.land (src.extract 0 stop)) := tick (by simp [advance, size])
      obtain ⟨progress, all⟩ := step.run s pos
      exact ⟨progress, fun u e => (all u e).mono fun _ h => .inl h⟩
  constructor
  intro s pos
  obtain ⟨progress, all⟩ := (sim.block i).run s ⟨lo, pos⟩
  refine ⟨progress, fun u e => (all u e).bind ?_⟩
  rintro t (ok | ⟨j, h, _⟩)
  · exact .done ok
  · exact sim.total h

private theorem effect_bound (q : Request) (m : PhysicalMemory) (p : Phase) :
    WritesWithin q.frame.writable m (store q m p) := by
  cases p <;> try exact fun _ _ => rfl
  · rw [store]
    apply write_visible_frame
    exact fun _ h => .inl (Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))
  · rw [store]
    split
    · exact write_visible_frame (fun _ h => .inr h)
    · exact fun _ _ => rfl

def footprintSpec (q : Request) : CallerContracts.Spec cutpoints Unit Label where
  pre _ _ := True
  post _ s l t := (execution q).step s l t
  frame s t := t.cpus = s.cpus
  writes := q.frame.writable

theorem call_effect (q : Request) {s t : State} {l : Label}
    (e : (execution q).step s l t) :
    CallerContracts.Ensures (footprintSpec q) () s l t q.frame.writable := by
  refine ⟨e, ?_, fun _ h => h, ?_⟩ <;> obtain ⟨_, _, _, rfl⟩ := e
  · rfl
  · exact effect_bound q s.memory s.memorySys

def intact (F : Frame) (m : PhysicalMemory) := Agree F.protectedBytes m F.memory

/-- In particular this covers internal transitions, even if a later
transition would restore a corrupted byte. -/
def protection (q : Request) (valid : q.frame.Valid) :
    FrameContract (execution q) MachineState.memory (intact q.frame) where
  localStep m _ n := Agree q.frame.protectedBytes n m
  frame := fun _ _ _ step => .inr ((call_effect q step).preserve valid.separate)
  stable := by
    intro m _ n before effect
    intro a hit
    exact (effect a hit).trans (before a hit)

theorem every_step_safe (q : Request) (valid : q.frame.Valid) (s : State)
    (reach : Reachable (execution q) (initial q) s) : intact q.frame s.memory := by
  let c := protection q valid
  apply View.frameLift_sound (M := execution q) MachineState.memory c.localStep c.frame
    (show intact q.frame (initial q).memory from fun _ _ => rfl) c.stable s reach

private theorem abi_return (q : Request) (valid : q.frame.Valid) (c : Cursor)
    (out : Payload) (raw : Int) :
    let r := q.receipt c out raw
    CallFrame (sysVAMD64 Nat) ABIState.frame q.frame.caller r.abi q.link.image.user.invoke.endPC ∧
    r.abi.regs .rax = (BitVec.ofInt 64 r.result).toNat := by
  refine ⟨⟨valid.aligned, valid.aligned, rfl, ?_, rfl, rfl⟩, rfl⟩
  intro reg h
  cases reg <;> first | rfl | simp [sysVAMD64] at h

def prefixAt (q : Request) (bytes : Payload) (i : Nat) :=
  q.sink.output (bytes.extract 0 i)

def cursorAt (q : Request) (bytes : Payload) (i : Nat) : Cursor :=
  ⟨bytes, i, prefixAt q bytes i⟩

def answerAt (q : Request) (bytes : Payload) (i : Nat) : Receipt :=
  let c := cursorAt q bytes i
  q.receipt c (prefixAt q bytes (i + q.amount c)) (q.raw c)

/-- One syscall, including the entire variable length OS segment. -/
private theorem invoke (q : Request) (bytes : Payload) (i : Nat)
    (fits : i + q.amount (cursorAt q bytes i) ≤ bytes.size) :
    Block q (.start (cursorAt q bytes i)) (.back (cursorAt q bytes i) (answerAt q bytes i)) := by
  let c := cursorAt q bytes i
  let out := prefixAt q bytes (i + q.amount c)
  let raw := q.raw c
  have service : Block q (.kernel c) (.sysret c out raw) := by
    have first : Block q (.kernel c) (q.service c) := tick rfl
    cases sink : q.sink with
    | discard =>
      simpa only [Request.service, out, raw, prefixAt, sink, ObservedSink.output] using first
    | copy =>
      apply seq first
      have run := walk_total q bytes (i + q.amount c) (.copied c raw) fits
        (i := i) (Nat.le_add_right _ _)
      simp only [Request.service, out, c, cursorAt, prefixAt, sink, ObservedSink.output,
        Destination.land, raw] at run ⊢
      exact run
  have os : SyscallSpec (execution q).edge (At (.trap c)) (At (.resume c out raw)) :=
    ⟨seq (tick (r := .kernel c) rfl) (seq service (tick rfl))⟩
  exact thenReach (tick (r := .wrapper c) rfl) fun _ h =>
    syscall_compose (tick rfl) os (tick rfl) h

def Ended (q : Request) (result : Int) (out : Payload)
    (err : Option Nat) (s : State) : Prop :=
  ∃ r, At (.halt q.link.image.os.target.entry r) s ∧ r.total = result ∧
    r.observed = out ∧ r.errno = err ∧
    CallFrame (sysVAMD64 Nat) ABIState.frame q.frame.caller r.abi q.link.image.user.invoke.endPC ∧
    r.abi.regs .rax = (BitVec.ofInt 64 r.result).toNat ∧
    match q.failure with
    | none => r.raw = r.result ∧ 0 ≤ r.result ∧ r.result ≤ (q.link.image.cap : Int)
    | some e => r.raw = e.raw ∧ r.result = e.result

def Window (F : Frame) (out : Payload) (m : PhysicalMemory) :=
  ∀ a, span F.buffer (min F.capacity out.size) a →
    out[(a - F.buffer).toNat]? = some (m a)

def Stored (F : Frame) (r : Receipt) (m : PhysicalMemory) :=
  Window F r.observed m ∧ ∀ e, r.errno = some e →
    ∀ a, span F.tls 4 a → m a = UInt8.ofNat (e >>> (8 * (a - F.tls).toNat))

private def consistent (F : Frame) (m : PhysicalMemory) : Phase → Prop
  | .resume _ out _ => Window F out m
  | .back _ r | .quit r | .exitTrap r | .group r | .halt _ r => Stored F r m
  | _ => True

private theorem store_correct (q : Request) (valid : q.frame.Valid)
    (m : PhysicalMemory) (p r : Phase) (next : advance q p = some r)
    (before : consistent q.frame m p) : consistent q.frame (store q m p) r := by
  cases p with
  | walk src n acc dest =>
    rw [advance] at next
    split at next
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp next
      trivial
    · cases Option.some.inj next
      cases dest <;> trivial
  | kernel c =>
    cases Option.some.inj next
    cases h : q.sink <;> simp [Request.service, h, consistent]
  | sysret c out raw =>
    cases Option.some.inj next
    intro a ha
    have lt : (a - q.frame.buffer).toNat < out.size :=
      Nat.lt_of_lt_of_le ha (Nat.min_le_right _ _)
    rw [store, write_at ha, Array.getElem?_eq_getElem lt]
    rfl
  | resume c out raw =>
    cases Option.some.inj next
    change Window q.frame out m at before
    rw [store]
    constructor
    · change Window q.frame out _
      intro a ha
      cases he : (translate q.link.image.maxError raw).2 with
      | none => exact before a ha
      | some e =>
        dsimp only
        rw [write_frame (valid.privateSlot a
          (Nat.lt_of_lt_of_le ha (Nat.min_le_left _ _)))]
        exact before a ha
    · intro e err a ha
      change (translate q.link.image.maxError raw).2 = some e at err
      rw [err]
      exact write_at ha
  | back c receipt =>
    cases Option.some.inj next
    unfold Request.continueAt
    split
    · trivial
    · exact before
  | halt => contradiction
  | _ => cases Option.some.inj next <;> first | exact before | trivial

private def storeContract (q : Request) (valid : q.frame.Valid) :
    FrameContract (execution q) id (fun s => consistent q.frame s.memory s.memorySys) where
  localStep := (execution q).step
  frame := fun _ _ _ e => .inr e
  stable := by
    rintro s _ _ h ⟨p, step, _, rfl⟩
    exact store_correct q valid s.memory _ p step h

def Total (q : Request) (result : Int) (out : Payload) (err : Option Nat) :=
  MustReach (execution q).edge
    (fun s => Ended q result out err s ∧ intact q.frame s.memory ∧
      ∀ r, At (.halt q.link.image.os.target.entry r) s → Stored q.frame r s.memory) (initial q)

private theorem exitPath (q : Request) (r : Receipt) :
    Block q (.quit r) (.halt q.link.image.os.target.entry r) :=
  seq (tick (r := .exitTrap r) rfl) (seq (tick (r := .group r) rfl) (tick rfl))

private theorem positive (q : Request) (complete : q.failure = none)
    (valid : q.frame.Valid) (bytes : Payload) :
    ∀ s, At (.start (cursorAt q bytes 0)) s →
    MustReach (execution q).edge (Ended q bytes.size (q.sink.output bytes) none) s := by
  let inv := fun j (s : State) =>
    j ≤ bytes.size ∧ At (.start (cursorAt q bytes j)) s
  let goal := Ended q bytes.size (q.sink.output bytes) none
  have sim : CutpointSim (execution q).edge inv goal (remaining bytes.size) (· < ·) := by
    refine ⟨Nat.lt_wfRel.wf, fun j => ⟨?_⟩⟩
    rintro s ⟨hj, start⟩
    let c := cursorAt q bytes j
    let r := answerAt q bytes j
    let k := q.amount c
    have cap := (linked_fragments q.link).1.1
    have amount : k = min q.link.image.cap (bytes.size - j) := by
      simp [k, Request.amount, complete, c, cursorAt]
    have fits : j + k ≤ bytes.size := by omega
    have raw : q.raw c = (k : Int) := by simp [Request.raw, complete, k]
    have ok : translate q.link.image.maxError (q.raw c) = ((k : Int), none) := by
      simp [raw, translate]
    have total : r.total = ((j + k : Nat) : Int) := by
      change (j : Int) + (translate _ (q.raw c)).1 = _
      rw [ok]; simp
    have out : r.observed = prefixAt q bytes (j + k) := rfl
    have back : Block q (.start c) (q.continueAt c r) :=
      seq (invoke q bytes j fits) (tick rfl)
    obtain ⟨progress, all⟩ := back.run s start
    refine ⟨progress, fun t e => (all t e).bind ?_⟩
    intro u hu
    by_cases more : j + k < bytes.size
    · have next : q.continueAt c r = .start (cursorAt q bytes (j+k)) := by
        simp only [Request.continueAt, complete, total, Int.toNat_natCast, out]
        exact ite_eq_left ⟨trivial, more⟩
      rw [next] at hu
      exact .done (.inr ⟨j+k, ⟨fits, hu⟩, by unfold remaining; omega⟩)
    · have final : j + k = bytes.size := by omega
      have next : q.continueAt c r = .quit r := by
        simp [Request.continueAt, total, final, c, cursorAt]
      rw [next] at hu
      apply (MustReach.of_step ((exitPath q r).run u hu)).mono
      intro v halt
      have abi := abi_return q valid c (prefixAt q bytes (j+k)) (q.raw c)
      refine .inl ⟨r, halt, by rw [total, final], ?_, congrArg Prod.snd ok,
        abi.1, abi.2, ?_⟩
      · rw [out, final]; simp [prefixAt]
      · rw [complete]
        change q.raw c = (translate _ (q.raw c)).1 ∧ 0 ≤ (translate _ (q.raw c)).1 ∧
          (translate _ (q.raw c)).1 ≤ _
        rw [ok, raw]
        exact ⟨rfl, Int.natCast_nonneg _, Int.ofNat_le.mpr (amount ▸ Nat.min_le_left _ _)⟩
  exact fun _ h => sim.total (i := 0) ⟨Nat.zero_le _, h⟩

private theorem complete_run (q : Request) (valid : q.frame.Valid)
    (bound : q.n ≤ q.payload.size) {value : Int} {out : Payload} {err : Option Nat}
    (run : ∀ s, At (.start (cursorAt q (q.payload.extract 0 q.n) 0)) s →
      MustReach (execution q).edge (Ended q value out err) s) :
    Total q value out err := by
  have prepare : Block q (initialPhase q) (.start (cursorAt q (q.payload.extract 0 q.n) 0)) := by
    have first := walk_total q q.payload q.n .prepared bound (Nat.zero_le _)
    cases sink : q.sink <;>
      simpa [initialPhase, cursorAt, prefixAt, sink, ObservedSink.output, Destination.land] using first
  have path := (protection q valid).preserve
    (MustReach.of_step ((thenReach prepare run).run (initial q) rfl)) (fun _ _ => rfl)
  apply ((storeContract q valid).preserve path (by trivial)).mono
  rintro s ⟨⟨done, frame⟩, stored⟩
  refine ⟨done, frame, fun r final => ?_⟩
  change consistent q.frame s.memory s.memorySys at stored
  rw [show s.memorySys = _ from final] at stored
  exact stored

/-- The two sinks have different external effects. The return count is the
accumulated result. The receipt also records the last, capped, ABI result. -/
theorem cross_layer_unbounded_write_total (link : LinkedTriple)
    (payload : Array UInt8) (n : Nat) (F : Frame) (sink : ObservedSink)
    (bound : n ≤ payload.size) (valid : F.Valid) :
    Total ⟨link, payload, n, F, sink, none⟩ n (sink.output (payload.extract 0 n)) none := by
  let q : Request := ⟨link, payload, n, F, sink, none⟩
  apply complete_run q valid bound
  have run := positive q rfl valid (payload.extract 0 n)
  rw [Array.size_extract, Nat.min_eq_left bound, Nat.sub_zero] at run
  exact run

theorem translate_error {limit cap n : Nat} (e : ErrorOutcome) (ok : e.Valid limit cap n) :
    translate limit e.raw = (e.result, e.error) := by
  cases e with
  | negative k =>
    obtain ⟨lo, hi⟩ := ok
    simp [translate, ErrorOutcome.raw, ErrorOutcome.result, ErrorOutcome.error, hi, Nat.ne_of_gt lo]
  | short k => simp [translate, ErrorOutcome.raw, ErrorOutcome.result, ErrorOutcome.error]

theorem cross_layer_unbounded_failure_safe (link : LinkedTriple)
    (payload : Array UInt8) (n : Nat) (err : ErrorOutcome) (F : Frame) (sink : ObservedSink)
    (bound : n ≤ payload.size) (valid : F.Valid)
    (ok : err.Valid link.image.maxError link.image.cap n) :
    Total ⟨link, payload, n, F, sink, some err⟩ err.result
      (sink.output (payload.extract 0 err.count)) err.error := by
  let q : Request := ⟨link, payload, n, F, sink, some err⟩
  let bytes := payload.extract 0 n
  let c := cursorAt q bytes 0
  let r := answerAt q bytes 0
  have le : err.count ≤ n := by
    cases err with
    | negative => exact Nat.zero_le _
    | short k => exact Nat.le_of_lt ok.1
  have fits : 0 + q.amount c ≤ bytes.size := by
    change 0 + err.count ≤ (payload.extract 0 n).size
    simp [Nat.min_eq_left bound, le]
  apply complete_run q valid bound
  intro s start
  have resume : q.continueAt c r = .quit r := by simp [Request.continueAt, q]
  have back : Block q (.start c) (q.continueAt c r) :=
    seq (invoke q bytes 0 fits) (tick rfl)
  rw [resume] at back
  apply (MustReach.of_step ((seq back (exitPath q r)).run s start)).mono
  intro u halt
  have translated := translate_error err ok
  have abi := abi_return q valid c (prefixAt q bytes (0 + q.amount c)) (q.raw c)
  refine ⟨r, halt, ?_, ?_, congrArg Prod.snd translated, abi.1, abi.2,
    show r.raw = err.raw ∧ r.result = err.result from ⟨rfl, congrArg Prod.fst translated⟩⟩
  · change (0 : Nat) + (translate link.image.maxError err.raw).1 = _
    simp [translated]
  · change sink.output ((payload.extract 0 n).extract 0 (0 + err.count)) = _
    simp [Array.extract_extract, Nat.min_eq_left le]

/-- A physical caller can use the same result for an installed byte array. -/
theorem resident_preserved (q : Request) (valid : q.frame.Valid)
    (loaded : Resident q.frame q.payload q.n) (s : State)
    (reach : Reachable (execution q) (initial q) s) :
    Array.ofFn (NativeCells.cell s.memory q.frame.input q.n) = q.payload.extract 0 q.n := by
  rw [← loaded.2]
  apply congrArg Array.ofFn
  funext i
  apply every_step_safe q valid s reach
  left
  rw [span_linear valid.source]
  have endAddr := valid.source
  have size := loaded.1
  have fits : q.frame.input.toNat + i.val < 2^64 := by omega
  simp [NativeCells.pointer, Nat.mod_eq_of_lt fits]
  omega

/-- Materialize any interval of a stream in the caller's reusable
input region. Neither the logical offset nor the entire array has to fit
in a machine word. Loading preserves all other addresses. -/
theorem stage_interval (payload : Payload) (j count : Nat) (F : Frame)
    (valid : F.Valid) (bound : j + count ≤ payload.size) (fits : count ≤ F.inputSize) :
    Nonempty {m : PhysicalMemory //
      Resident { F with memory := m } (payload.extract j (j + count)) count ∧
      WritesWithin (span F.input count) F.memory m ∧ Agree F.visible m F.memory} := by
  let bytes := payload.extract j (j + count)
  let m := write F.memory F.input count (fun i => bytes[i]?.getD 0)
  have size : bytes.size = count := by simp [bytes, Array.size_extract_of_le bound]
  have eff : WritesWithin (span F.input count) F.memory m := write_visible_frame (fun _ h => h)
  refine ⟨⟨m, ⟨fits, ?_⟩, eff, ?_⟩⟩
  · change Array.ofFn (NativeCells.cell m F.input count) = bytes.extract 0 count
    rw [Array.extract_eq_self_of_le (Nat.le_of_eq size)]
    apply Array.ext (by simp [size])
    intro i hi hj
    rw [Array.getElem_ofFn]
    let k : Fin count := ⟨i, by simpa using hi⟩
    have endAddr := valid.source
    have small : F.input.toNat + i < 2^64 := by omega
    have addr : (NativeCells.pointer F.input k).toNat = F.input.toNat + i := by
      simp [NativeCells.pointer, k, Nat.mod_eq_of_lt small]
    have off : (NativeCells.pointer F.input k - F.input).toNat = i := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, addr]; omega), addr]
      omega
    have inside : span F.input count (NativeCells.pointer F.input k) := by
      rw [span, off]
      exact k.isLt
    change m (NativeCells.pointer F.input k) = _
    unfold m
    rw [write_at inside, off, Array.getElem?_eq_getElem hj]
    rfl
  · intro a visible
    apply eff a
    exact fun hit => valid.callerSeparate a (Nat.lt_of_lt_of_le hit fits) visible

private def sample (n : Nat) : Frame :=
  ⟨8, n, UInt64.ofNat (2^63), n, 0, span 4 4,
    ⟨fun _ => 0, 16, 0, 7⟩, fun _ => 0⟩

private theorem sample_valid (n : Nat) (fits : n ≤ 2^62) : (sample n).Valid := by
  constructor
  · simp [sample]
  · simp [sample]; omega
  · simp [sample]; omega
  · rw [NativeCells.check, decide_eq_true_eq]
    simp [sample, NativeCells.Fits]
  · apply disjoint_symm; apply disjoint_spans <;> simp [sample] <;> omega
  · unfold Frame.writable Frame.protectedBytes
    apply disjoint_union <;> apply disjoint_symm <;> apply disjoint_union
    · apply disjoint_spans <;> simp [sample] <;> omega
    · apply disjoint_spans <;> simp [sample] <;> omega
    · apply disjoint_symm; apply disjoint_spans <;> simp [sample] <;> omega
    · apply disjoint_symm; apply disjoint_spans <;> simp [sample] <;> omega
  · apply disjoint_symm; apply disjoint_spans <;> simp [sample] <;> omega

/-- For every mathematical length, a nonempty caller region and disjoint
physical windows. This does not claim an infinite AMD64 address space. -/
theorem cross_layer_satisfiable_forall_len (n : Nat) :
    Nonempty {x : Payload × Frame // x.1.size = n ∧ x.2.Valid ∧
      (∃ a, x.2.visible a) ∧ (n ≤ 2^62 → Resident x.2 x.1 n ∧ n ≤ x.2.capacity)} := by
  let w := min n (2^62)
  refine ⟨⟨(Array.replicate n 0, sample w), Array.size_replicate, sample_valid w
    (Nat.min_le_right _ _), ⟨4, by simp [sample, span]⟩, ?_⟩⟩
  intro h
  have eq : w = n := Nat.min_eq_left h
  refine ⟨⟨show n ≤ w from Nat.le_of_eq eq.symm, ?_⟩, Nat.le_of_eq eq.symm⟩
  apply Array.ext (by simp)
  intro i hi hj
  simp [NativeCells.cell, sample]

/-! Installed ISA fragments. The byte-machine steps below are separate
from the cutpoint machine. The same checked windows determine both. -/
section Native
open Solver.Machine.Arch.X86 _root_.X86
abbrev Native := Solver.Machine.Arch.X86.State

@[local simp] private theorem no_trunc (x : Val) : x &&& Size.q.mask = x :=
  BitVec.and_allOnes

private theorem endpoints (t : LinkedTriple) : Endpoints t.image := by
  have h := t.checked
  simp only [wellLinked, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2

/-- Fixed CPU and fixed installed text. A cutpoint may resume only after
all enabled byte-level successors reach the end of its segment. -/
def nativeEdge (code : List Slice) (mem : PhysicalMemory) (i : CpuId)
    (a z : Native) : Prop :=
  ∃ op, fromBytes code mem a.isa.rip.toNat op ∧ ready op a ∧ z = (effect op i a).2

private theorem path_total {code : List Slice} {g : Graph} {i : CpuId}
    {a z : Native} {tr : Trace} (path : Path g i a tr z)
    (lifted : lift code = some g) (unique : Functional g)
    {mem : PhysicalMemory} (installed : Bound code mem) :
    MustReach (nativeEdge code mem i) (· = z) a := by
  have fetch : ∀ pc op, fromBytes code mem pc op ↔ (pc, op) ∈ g := by
    intro pc op
    rw [lift_exact lifted]
    constructor <;> rintro ⟨x, hx, rfl, dec⟩ <;> exact ⟨x, hx, rfl, by simpa [installed x hx] using dec⟩
  induction path with
  | done => exact .done rfl
  | @next a b z l tr op member active eq _ ih =>
    refine .next ⟨_, op, (fetch _ _).mpr member, active, rfl⟩ ?_
    rintro _ ⟨other, enabled, _, rfl⟩
    have same : op = other := unique _ member _ ((fetch _ _).mp enabled) rfl
    rw [← same, eq]
    exact ih

private theorem segment {P : Platform} {code : List Slice} {g : Graph} {i : CpuId}
    {a z : Native} {tr : Trace} (path : Path g i a tr z)
    (proof : lift code = some g ∧ Functional g) (s : MachineState (platform P))
    (bound : Bound code s.memory) (init : (s.cpus i).arch = a) :
    ∃ t, Steps (machine P (fromBytes code)) s tr t ∧ (t.cpus i).arch = z ∧
      MustReach (nativeEdge code s.memory i) (· = z) a := by
  obtain ⟨t, run, last⟩ := path.steps proof.1 s bound init
  exact ⟨t, run, last, path_total path proof.1 proof.2 bound⟩

def InstalledRun (site : Site) (a : Native) (tr : Trace) (z : Native) : Prop :=
  ∀ (P : Platform) (s : MachineState (platform P)) (i : CpuId),
    Bound (layout site.pc site.code) s.memory → (s.cpus i).arch = a →
    ∃ t, Steps (machine P (fromBytes (layout site.pc site.code))) s tr t ∧ (t.cpus i).arch = z ∧
      MustReach (nativeEdge (layout site.pc site.code) s.memory i) (· = z) a

/-- The argument moves and CALL execute before any loader assumption. -/
theorem caller_call (t : LinkedTriple) (a : Native)
    (start : a.isa.rip = BitVec.ofNat 64 t.image.user.invoke.pc)
    (live : a.isa.stopped = false)
    (valid : canonical (BitVec.ofNat 64 t.image.user.plt.pc) = true) :
    ∃ z : Native, InstalledRun t.image.user.invoke a [.tau,.tau,.tau,.tau] z ∧
      z.isa.rip = BitVec.ofNat 64 t.image.user.plt.pc ∧
      z.isa.regs.get .rsi = a.isa.regs.get .r14 ∧ z.isa.regs.get .rdx = a.isa.regs.get .rbx ∧
      z.isa.regs.get .rsp = a.isa.regs.get .rsp - 8 := by
  let b := arg1.apply a
  let c := arg2.apply b
  let d := arg3.apply c
  let dst := BitVec.ofNat 64 t.image.user.plt.pc
  let disp := dst - (BitVec.ofNat 64 t.image.user.invoke.pc + 13)
  let z := retire d ((d.isa.push .q (d.isa.rip + 5)).setRip dst)
  refine ⟨z, ?_, rfl, ?arg2, ?arg3, ?stack⟩
  case arg2 => simp [z, d, c, b, arg3, arg2, arg1, Stub.Move.apply, retire, Cpu.push, Cpu.setReg,
    Cpu.getReg, Cpu.writeMem, Cpu.advance, Cpu.setRip, Value.trunc]
  case arg3 => simp [z, d, c, b, arg3, arg2, arg1, Stub.Move.apply, retire, Cpu.push, Cpu.setReg,
    Cpu.getReg, Cpu.writeMem, Cpu.advance, Cpu.setRip, Value.trunc]
  case stack => simp [z, d, c, b, arg3, arg2, arg1, Stub.Move.apply, retire, Cpu.push, Cpu.setReg,
    Cpu.getReg, Cpu.writeMem, Cpu.advance, Cpu.setRip, Value.trunc]
  intro P s i mem init
  have lifted := (endpoints t).1
  unfold Decodes at lifted
  rw [← start] at lifted
  apply segment _ lifted s mem init
  refine .next (op := arg1.insn) (.head _) ⟨live, by simp [arg1, Stub.Move.insn]⟩
    (arg1.correct i a live) ?_
  refine .next (op := arg2.insn) (.tail _ (.head _)) ⟨live, by simp [arg2, Stub.Move.insn]⟩
    (arg2.correct i b live) ?_
  refine .next (op := arg3.insn) (.tail _ (.tail _ (.head _))) ⟨live, by simp [arg3, Stub.Move.insn]⟩
    (arg3.correct i c live) ?_
  refine .next (op := .user ⟨.call (.rel disp), 5⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) ⟨live, by simp⟩ ?_ (.done _)
  have target : d.isa.rip + 5#64 + disp = dst := by
    change a.isa.rip + 2 + 3 + 3 + 5 + disp = dst
    rw [start]
    simp only [disp, BitVec.add_assoc]
    rw [← BitVec.add_assoc (2 : Val) 3, ← BitVec.add_assoc (2 + 3 : Val) 3,
      ← BitVec.add_assoc (2 + 3 + 3 : Val) 5]
    rw [← BitVec.add_assoc, BitVec.add_comm _ (dst - _)]
    exact BitVec.sub_add_cancel _ _
  have running : d.isa.stopped = false := live
  change effect _ i d = _
  simp [effect, step, running, target, show canonical dst = true from valid, z]

private theorem leaf (site : Site) (m : Stub.Move) (a : Native)
    (code : Decodes site (leafOps m)) (start : a.isa.rip = BitVec.ofNat 64 site.pc)
    (live : a.isa.stopped = false)
    (valid : canonical ((m.apply a).isa.readMem .q ((m.apply a).isa.regs.get .rsp)) = true) :
    InstalledRun site a [.tau,.tau] (Stub.popReturn (m.apply a)) := by
  intro P s i mem init
  unfold Decodes at code
  rw [← start] at code
  apply segment _ code s mem init
  refine .next (op := m.insn) (.head _) ⟨live, by simp [Stub.Move.insn]⟩
    (m.correct i a live) ?_
  apply Stub.leafReturn i _ _ _ valid
  · unfold Stub.Move.apply; cases m.action <;> exact .tail _ (.head _)
  · unfold Stub.Move.apply; cases m.action <;> exact live

theorem count_return (t : LinkedTriple) (a : Native)
    (start : a.isa.rip = BitVec.ofNat 64 t.image.os.count.pc)
    (live : a.isa.stopped = false)
    (valid : canonical (a.isa.readMem .q (a.isa.regs.get .rsp)) = true) :
    ∃ z : Native, InstalledRun t.image.os.count a [.tau,.tau] z ∧
      z.isa.regs.get .rax = a.isa.regs.get .rdx ∧ z.isa.mem = a.isa.mem ∧
      z.isa.rip = a.isa.readMem .q (a.isa.regs.get .rsp) :=
  ⟨_, leaf _ countMove a (linked_fragments t).2.2.2.1 start live valid,
    by simp [Stub.popReturn, countMove, Stub.Move.apply, retire, Cpu.setReg, Cpu.getReg,
      Cpu.advance, Cpu.setRip, Value.trunc], rfl, rfl⟩

theorem negative_return (t : LinkedTriple) (a : Native)
    (start : a.isa.rip = BitVec.ofNat 64 t.image.os.reject.pc)
    (live : a.isa.stopped = false)
    (valid : canonical (a.isa.readMem .q (a.isa.regs.get .rsp)) = true) :
    ∃ z : Native, InstalledRun t.image.os.reject a [.tau,.tau] z ∧
      z.isa.regs.get .rax = -(BitVec.ofNat 64 (denied t.image)) ∧
      translate t.image.maxError (-(denied t.image : Int)) = (-1, some (denied t.image)) := by
  obtain ⟨_, code, lo, hi, _⟩ := endpoints t
  exact ⟨_, leaf _ (rejectMove t.image) a code start live valid,
    by simp [Stub.popReturn, rejectMove, Stub.Move.apply, retire, Cpu.setReg, Cpu.advance,
      Cpu.setRip, Value.trunc],
    translate_error (cap := 0) (n := 0) (.negative (denied t.image)) ⟨lo, hi⟩⟩

private theorem trapRun (site : Site) (ms : List Stub.Move) (code : Decodes site (Stub.entry ms))
    (P : Platform) (s : MachineState (platform P)) (i : CpuId) (a : Native)
    (installed : Bound (layout site.pc site.code) s.memory) (init : (s.cpus i).arch = a)
    (pc : a.isa.rip = BitVec.ofNat 64 site.pc)
    (live : a.isa.stopped = false) (enabled : (a.read .efer)[0] = true) :
    ∃ z, Steps (machine P (fromBytes (layout site.pc site.code))) s (Stub.trace ms i a) z ∧
      (z.cpus i).arch = syscall (Stub.shuffle ms a) ∧
      MustReach (nativeEdge (layout site.pc site.code) s.memory i)
        (· = syscall (Stub.shuffle ms a)) a := by
  unfold Decodes at code
  rw [← pc] at code
  exact segment (Stub.enters ms i a (List.Subset.refl _) live enabled) code s installed init

theorem wrapper_trap (t : LinkedTriple) (P : Platform) (s : MachineState (platform P))
    (i : CpuId) (a : Native) (init : (s.cpus i).arch = a)
    (installed : Bound (layout t.image.lib.enter.pc t.image.lib.enter.code) s.memory)
    (pc : a.isa.rip = BitVec.ofNat 64 t.image.lib.enter.pc)
    (live : a.isa.stopped = false) (enabled : (a.read .efer)[0] = true)
    (number : (a.isa.regs.get .rbx).toNat = t.image.number) :
    ∃ z, Steps (machine P (fromBytes (layout t.image.lib.enter.pc t.image.lib.enter.code))) s
      (List.replicate 7 .tau ++ [.vis (.syscallEnter i t.image.number)]) z ∧
      let b : Native := (z.cpus i).arch
      MustReach (nativeEdge (layout t.image.lib.enter.pc t.image.lib.enter.code) s.memory i)
        (· = b) a ∧ b.mode = .kernel ∧ b.isa.rip = b.read .lstar ∧
      b.isa.regs.get .rdi = a.isa.regs.get .rdx ∧
      b.isa.regs.get .rsi = a.isa.regs.get .rcx ∧
      b.isa.regs.get .rdx = a.isa.regs.get .r8 := by
  obtain ⟨z, path, last, total⟩ := trapRun _ _ (linked_fragments t).2.1 P s i a installed init pc live enabled
  have args : let b := (Stub.shuffle trapMoves a).isa.regs
      b.get .rax = a.isa.regs.get .rbx ∧ b.get .rdi = a.isa.regs.get .rdx ∧
      b.get .rsi = a.isa.regs.get .rcx ∧ b.get .rdx = a.isa.regs.get .r8 := by
    simp [Stub.shuffle, trapMoves, Stub.Move.apply, Cpu.getReg, Cpu.setReg, Cpu.advance,
      Value.trunc, retire]
  unfold Stub.trace at path
  rw [args.1, number] at path
  refine ⟨z, path, ?_⟩
  rw [last]
  have saved := (Stub.trap_frame trapMoves a).2.2.2
  exact ⟨total, rfl, rfl, (saved .rdi (by decide) (by decide)).trans args.2.1,
    (saved .rsi (by decide) (by decide)).trans args.2.2.1,
    (saved .rdx (by decide) (by decide)).trans args.2.2.2⟩

theorem exit_trap (t : LinkedTriple) (P : Platform) (s : MachineState (platform P))
    (i : CpuId) (a : Native) (init : (s.cpus i).arch = a)
    (installed : Bound (layout t.image.lib.terminate.pc t.image.lib.terminate.code) s.memory)
    (pc : a.isa.rip = BitVec.ofNat 64 t.image.lib.terminate.pc)
    (live : a.isa.stopped = false) (enabled : (a.read .efer)[0] = true) :
    ∃ z, Steps (machine P (fromBytes (layout t.image.lib.terminate.pc t.image.lib.terminate.code))) s
      [.tau, .vis (.syscallEnter i t.image.stopNumber)] z ∧
      (z.cpus i).arch = syscall (Stub.shuffle (exitMoves t.image.stopNumber) a) ∧
      MustReach (nativeEdge (layout t.image.lib.terminate.pc t.image.lib.terminate.code) s.memory i)
        (· = syscall (Stub.shuffle (exitMoves t.image.stopNumber) a)) a ∧
      ((show Native from (z.cpus i).arch).isa.regs.get .rax).toNat = t.image.stopNumber := by
  have h := linked_fragments t
  obtain ⟨z, path, last, total⟩ := trapRun _ _ h.2.2.1 P s i a installed init pc live enabled
  have fits := h.1.2.2.2.2
  have num : ((Stub.shuffle (exitMoves t.image.stopNumber) a).isa.regs.get .rax).toNat =
      t.image.stopNumber := by
    simp [Stub.shuffle, exitMoves, Stub.Move.apply, retire, Cpu.setReg, Cpu.advance,
      Value.writeView, Value.trunc, Size.mask, BitVec.toNat_and, Nat.mod_eq_of_lt
        (show t.image.stopNumber < 2^64 by omega)]
    rw [Nat.and_assoc, Nat.and_self]
    change t.image.stopNumber &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt fits]
  unfold Stub.trace at path
  rw [num] at path
  refine ⟨z, path, last, total, ?_⟩
  rw [last, (Stub.trap_frame (exitMoves t.image.stopNumber) a).2.2.2 .rax (by decide) (by decide)]
  exact num

/-- Each actual copy instruction yields precisely the corresponding interval
of the logical stream, also for an empty interval. No disassembly replay is
unrolled at the data-dependent count. -/
theorem copy_interval (t : LinkedTriple) (payload : Array UInt8) (first n : Nat)
    (bound : first + n ≤ payload.size)
    (P : Platform) (s : MachineState (platform P)) (i : CpuId) (a : Native)
    (installed : Bound (layout t.image.os.copy.pc t.image.os.copy.code) s.memory)
    (init : (s.cpus i).arch = a) (pc : a.isa.rip = BitVec.ofNat 64 t.image.os.copy.pc)
    (live : a.isa.stopped = false) (df : a.isa.flags.df = false)
    (len : (a.isa.regs.get .rcx).toNat = n)
    (safe : Transfer.Forward.Safe .copy (a.isa.regs.get .rdi).toNat
      (a.isa.regs.get .rsi).toNat n)
    (source : ∀ j, (h : j < n) →
      a.isa.mem.read (BitVec.ofNat 64 ((a.isa.regs.get .rsi).toNat + j)) =
        (payload[first+j]'(by omega)).toBitVec) :
    ∃ z, Steps (machine P (fromBytes (layout t.image.os.copy.pc t.image.os.copy.code))) s
      (List.replicate (n+1) .tau) z ∧
      let b : Native := (z.cpus i).arch
      MustReach (nativeEdge (layout t.image.os.copy.pc t.image.os.copy.code) s.memory i)
        (· = b) a ∧ b.isa.regs.get .rcx = 0 ∧
      (∀ j, (h : j < n) → b.isa.mem.read (BitVec.ofNat 64 ((a.isa.regs.get .rdi).toNat + j)) =
        (payload[first+j]'(by omega)).toBitVec) ∧
      ∀ x : Val, x.toNat < (a.isa.regs.get .rdi).toNat ∨
        (a.isa.regs.get .rdi).toNat + n ≤ x.toNat → b.isa.mem.read x = a.isa.mem.read x := by
  have h := t.checked
  simp only [wellLinked, Bool.and_eq_true_iff] at h
  have decoded : summarize t.image.os.copy.pc t.image.os.copy.code = some copyFamily := by
    have checked := h.2
    unfold copyOK at checked
    split at checked
    · assumption
    · contradiction
  have lifted := (summarize_sound decoded).2
  rw [← pc] at lifted
  let graph := chain a.isa.rip copyFamily.ops
  have unique : Functional graph := by simp [Functional, graph, copyFamily, Family.ops, chain]
  obtain ⟨b, path, mem, zero, _, _⟩ := Transfer.repeated_state (g := graph) .copy .b 2 i a
    (.head _) live n len
  obtain ⟨z, steps, last, total⟩ := segment path ⟨lifted, unique⟩ s installed init
  let p := Transfer.plan .copy .b a.isa
  have width : n * p.size.bytes = n := Nat.mul_one _
  have bytes := Transfer.Forward.bytes n p a.isa.mem
    (a.isa.regs.get .rdi).toNat (a.isa.regs.get .rsi).toNat df
    (by simp [p, Transfer.plan, Transfer.Forward.addr])
    (by simp [p, Transfer.plan, Transfer.Forward.addr])
    (by rw [width]; exact safe)
  rw [← mem] at bytes
  unfold Transfer.Forward.Bytes at bytes
  rw [width] at bytes
  refine ⟨z, steps, ?_⟩
  rw [last]
  exact ⟨total, zero, fun j hj => (bytes.1 j hj).trans (source j hj), bytes.2⟩


/-- The unsigned branch implements the signed error interval for every
possible in-range syscall result, including the lower endpoint. -/
theorem classify (t : LinkedTriple) (raw : Int)
    (lo : -(t.image.maxError : Int) ≤ raw) (hi : raw ≤ (t.image.cap : Int)) :
    ((BitVec.ofInt 64 raw).toNat < (threshold t.image).toNat ↔ 0 ≤ raw) := by
  obtain ⟨_, cap, pos, small, _⟩ := (linked_fragments t).1
  have thr : (threshold t.image).toNat = 2^64 - t.image.maxError := by
    rw [threshold, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [thr]
  cases raw with
  | ofNat k =>
    change (k : Int) ≤ _ at hi
    change (BitVec.ofInt 64 (k : Int)).toNat < _ ↔ 0 ≤ (k : Int)
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  | negSucc k =>
    rw [Int.negSucc_eq, ← Int.natCast_succ, BitVec.ofInt_neg, BitVec.ofInt_natCast,
      BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem result_branch (t : LinkedTriple) (a : Native) (raw : Int)
    (lo : -(t.image.maxError : Int) ≤ raw) (hi : raw ≤ (t.image.cap : Int))
    (value : a.isa.regs.get .rdi = BitVec.ofInt 64 raw)
    (start : a.isa.rip = BitVec.ofNat 64 t.image.lib.result.pc)
    (live : a.isa.stopped = false) (valid : canonical (passPC t.image) = true) :
    ∃ z : Native, InstalledRun (t.image.lib.result.headWindow 3) a [.tau,.tau,.tau] z ∧
      z.isa.rip = (if raw < 0 then failPC t.image else passPC t.image) ∧
      z.isa.regs.get .rax = BitVec.ofInt 64 raw ∧ z.isa.mem = a.isa.mem ∧
      z.isa.regs.get .rbx = a.isa.regs.get .rbx := by
  let b := guardMove.apply a
  let flags := Flags.sub .q (b.isa.getReg .q .rdi) (Value.trunc .q (threshold t.image)) b.isa.flags
  let c := retire b ((b.isa.setFlags flags).advance 7)
  let target := if raw < 0 then failPC t.image else passPC t.image
  let z := retire c (c.isa.setRip target)
  refine ⟨z, ?_, rfl, ?_, rfl, ?keep⟩
  case keep =>
    simp [z, c, b, retire, Cpu.setRip, Cpu.advance, Cpu.setFlags, guardMove, Stub.Move.apply,
      Cpu.setReg, Cpu.getReg]
  case refine_2 =>
    simp [z, c, b, retire, Cpu.setRip, Cpu.advance, Cpu.setFlags, guardMove, Stub.Move.apply,
      Cpu.setReg, Cpu.getReg, Value.trunc, value]
  intro P s i mem init
  obtain ⟨_, _, _, _, _, lifted, _⟩ := endpoints t
  unfold Decodes at lifted
  change _ = some (chain (BitVec.ofNat 64 t.image.lib.result.pc) _) ∧
    Functional (chain (BitVec.ofNat 64 t.image.lib.result.pc) _) at lifted
  rw [← start] at lifted
  apply segment _ lifted s mem init
  refine .next (op := guardMove.insn) (.head _) ⟨live, by simp [guardMove, Stub.Move.insn]⟩
    (guardMove.correct i a live) ?_
  refine .next (op := .user ⟨.bin .cmp .q (.reg .rdi) (.imm (threshold t.image)), 7⟩)
    (.tail _ (.head _)) ⟨live, by simp⟩ (b := c) ?_ ?_
  · have running : b.isa.stopped = false := live
    change effect _ i b = _
    simp [effect, step, running, wellFormed2, Operand.isMem, Cpu.readOperand,
      c, flags, Cpu.advance, Cpu.setRip]
  refine .next (op := .user ⟨.jcc .b (passPC t.image - failPC t.image), 2⟩)
    (.tail _ (.tail _ (.head _))) ⟨live, by simp⟩ ?_ (.done _)
  have running : c.isa.stopped = false := live
  have fall : c.isa.rip + 2#64 = failPC t.image := by
    change a.isa.rip + 3 + 7 + 2 = _
    rw [start, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have taken : failPC t.image + (passPC t.image - failPC t.image) = passPC t.image := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have test : Cc.b.eval c.isa.flags = true ↔ 0 ≤ raw := by
    change flags.cf = true ↔ _
    simp [flags, Flags.sub, Flags.subCF, Value.uval, Cpu.getReg, Value.trunc, b, guardMove,
      Stub.Move.apply, retire, Cpu.advance, Cpu.setReg, value]
    exact classify t raw lo hi
  change effect _ i c = _
  simp [effect, step, running, fall, taken, test, z, target, Cpu.setRipChecked, valid, Cpu.setRip]
  split <;> split <;> first | rfl | omega

theorem exit_target (t : LinkedTriple) (a : Native)
    (start : a.isa.rip = BitVec.ofNat 64 t.image.os.finish.pc)
    (live : a.isa.stopped = false)
    (valid : canonical (BitVec.ofNat 64 t.image.os.target.entry) = true) :
    ∃ z : Native, InstalledRun t.image.os.finish a [.tau] z ∧
      z.isa.rip = BitVec.ofNat 64 t.image.os.target.entry := by
  let dst := BitVec.ofNat 64 t.image.os.target.entry
  let z := retire a ((a.isa.push .q (a.isa.rip + 5)).setRip dst)
  refine ⟨z, ?_, rfl⟩
  intro P s i mem init
  obtain ⟨_, _, _, _, _, _, lifted, _⟩ := endpoints t
  unfold Decodes at lifted
  rw [← start] at lifted
  apply segment _ lifted s mem init
  refine .next (op := exitCall t.image) (.head _) ⟨live, by simp [exitCall]⟩ ?_ (.done _)
  simp [exitCall, effect, step, live, dst, z, start]
  rw [BitVec.add_comm _ (_ - _), BitVec.sub_add_cancel]
  simp [valid]

/-! Link the installed runs in one ambient execution. A connector must
supply progress on all paths between the stated cutpoints. At the checked
instructions it may neither omit nor add a successor. -/
structure Runtime where
  cfg : Config
  text : PhysicalMemory
  step : Native → Native → Prop
  domain : Native → Prop
  closed : ∀ a b, domain a → step a b → domain b

def Runtime.Covers (rt : Runtime) (site : Site) : Prop :=
  let code := layout site.pc site.code
  Bound code rt.text ∧
    ∀ a, (∃ b, nativeEdge code rt.text 0 a b) →
      ∀ b, rt.step a b ↔ nativeEdge code rt.text 0 a b

private def snapshot (m : PhysicalMemory) (a : Native) : MachineState (platform cutpoints) :=
  ⟨fun _ => ⟨a, (), fun _ => none, ()⟩, m, .walk #[] 0 #[] .prepared, fun _ => (), (), (), ()⟩

private theorem covered {rt : Runtime} {site : Site} {a : Native} {Q : Native → Prop}
    (covers : rt.Covers site)
    (run : MustReach (nativeEdge (layout site.pc site.code) rt.text 0) Q a) :
    MustReach rt.step Q a := by
  induction run with
  | done h => exact .done h
  | @next a progress _ ih =>
    have agree := covers.2 a progress
    obtain ⟨b, next⟩ := progress
    exact .next ⟨b, (agree b).mpr next⟩ fun x e => ih x ((agree x).mp e)

private theorem onSite {rt : Runtime} {site : Site} {a b : Native} {tr : Trace}
    (covers : rt.Covers site) (run : InstalledRun site a tr b) :
    MustReach rt.step (· = b) a := by
  obtain ⟨_, _, _, total⟩ := run cutpoints (snapshot rt.text a) 0 covers.1 rfl
  exact covered covers total

def Entry (site : Site) (a : Native) :=
  a.isa.rip = BitVec.ofNat 64 site.pc ∧ a.isa.stopped = false

/-- A single externally selected write outcome. A negative return can
originate before dispatch. Positive short writes copy only the accepted
prefix. The cap applies per invocation, never to the stream induction. -/
structure Invocation where
  link : LinkedTriple
  payload : Payload
  first : Nat
  requested : Nat
  base : Val
  sink : ObservedSink
  raw : Int
  inBounds : first + requested ≤ payload.size
  lower : -(link.image.maxError : Int) ≤ raw
  upper : raw ≤ (link.image.cap : Int)
  accepted : raw.toNat ≤ requested

def Invocation.call (v : Invocation) (a : Native) :=
  Entry v.link.image.user.invoke a ∧ a.isa.regs.get .r14 = v.base ∧
    (a.isa.regs.get .rbx).toNat = v.requested

def Invocation.lib (v : Invocation) (a : Native) :=
  Entry v.link.image.lib.enter a ∧ (a.read .efer)[0] = true ∧
    (a.isa.regs.get .rbx).toNat = v.link.image.number ∧
    a.isa.regs.get .rcx = v.base ∧ (a.isa.regs.get .r8).toNat = v.requested

def Invocation.handler (v : Invocation) (a : Native) : Prop :=
  if v.raw = -(denied v.link.image : Int) then
    Entry v.link.image.os.reject a ∧ canonical (a.isa.readMem .q (a.isa.regs.get .rsp)) = true
  else if v.raw < 0 then a.isa.regs.get .rax = BitVec.ofInt 64 v.raw
  else match v.sink with
  | .discard => Entry v.link.image.os.count a ∧
      canonical (a.isa.readMem .q (a.isa.regs.get .rsp)) = true ∧
      (a.isa.regs.get .rdx).toNat = v.raw.toNat
  | .copy => Entry v.link.image.os.copy a ∧ a.isa.flags.df = false ∧
      a.isa.regs.get .rsi = v.base ∧
      (a.isa.regs.get .rcx).toNat = v.raw.toNat ∧
      Transfer.Forward.Safe .copy (a.isa.regs.get .rdi).toNat (a.isa.regs.get .rsi).toNat v.raw.toNat ∧
      ∀ j, (h : j < v.raw.toNat) →
        a.isa.mem.read (BitVec.ofNat 64 ((a.isa.regs.get .rsi).toNat + j)) =
          (v.payload[v.first+j]'(by have := v.inBounds; have := v.accepted; omega)).toBitVec

def Invocation.written (v : Invocation) (a : Native) : Prop :=
  if v.raw < 0 then a.isa.regs.get .rax = BitVec.ofInt 64 v.raw
  else match v.sink with
  | .discard => (a.isa.regs.get .rax).toNat = v.raw.toNat
  | .copy => a.isa.regs.get .rcx = 0 ∧ ∃ d : Nat, d + v.raw.toNat ≤ 2^64 ∧
      ∀ j, (h : j < v.raw.toNat) → a.isa.mem.read (BitVec.ofNat 64 (d+j)) =
        (v.payload[v.first+j]'(by have := v.inBounds; have := v.accepted; omega)).toBitVec

def Retired (site : Site) (z : Native) := z.isa.rip = BitVec.ofNat 64 site.entry

def returnPC (t : LinkedTriple) := BitVec.ofNat 64 t.image.user.invoke.endPC

structure ErrorStack (t : LinkedTriple) (a : Native) (err : Nat) : Prop where
  entry : Entry (returnSite t.image.lib.result 7) a
  value : a.isa.getReg .d .rbx = BitVec.ofNat 64 err
  room : (a.isa.regs.get .rax).toNat + 4 ≤ 2^64
  stack : (a.isa.regs.get .rsp).toNat + 16 ≤ 2^64
  separate : (a.isa.regs.get .rsp).toNat + 16 ≤ (a.isa.regs.get .rax).toNat ∨
    (a.isa.regs.get .rax).toNat + 4 ≤ (a.isa.regs.get .rsp).toNat
  target : a.isa.readMem .q (a.isa.regs.get .rsp + 8) = returnPC t

def ErrnoBytes (z : Native) (addr : Val) (e : Nat) :=
  ∀ j, j < 4 → z.isa.mem.read (addr + BitVec.ofNat 64 j) =
    ((BitVec.ofNat 64 e) >>> (8*j)).setWidth 8

private def popSaved (a : Native) : Native :=
  let (old, cpu) := a.isa.popValue .q
  retire a ((cpu.setReg .q .rbx old).advance 1)

/-- Disjointness protects both stack slots while the low four error bytes
are assigned. The saved register and caller PC are then consumed by POP
and RET in the installed code. -/
theorem errno_return (t : LinkedTriple) (a : Native) (e : Nat)
    (ready : ErrorStack t a e) (canon : canonical (returnPC t) = true) :
    ∃ z : Native, InstalledRun (returnSite t.image.lib.result 7) a [.tau,.tau,.tau,.tau] z ∧
      z.isa.rip = returnPC t ∧ z.isa.regs.get .rax = -1 ∧
      z.isa.regs.get .rbx = a.isa.readMem .q (a.isa.regs.get .rsp) ∧
      z.isa.regs.get .rsp = a.isa.regs.get .rsp + 16 ∧
      ErrnoBytes z (a.isa.regs.get .rax) e ∧
      ∀ x : Val, x.toNat < (a.isa.regs.get .rax).toNat ∨
        (a.isa.regs.get .rax).toNat + 4 ≤ x.toNat → z.isa.mem.read x = a.isa.mem.read x := by
  let b := errnoStore.apply a
  let c := minusOne.apply b
  let d := popSaved c
  let z := Stub.popReturn d
  let dest := a.isa.regs.get .rax
  let sp := a.isa.regs.get .rsp
  let p : Transfer.Plan := ⟨.fill, .d, false, dest, 0, BitVec.ofNat 64 e⟩
  have mem : b.isa.mem = Transfer.run 1 p a.isa.mem := by
    simp [b, errnoStore, Stub.Move.apply, retire, Cpu.advance, Cpu.writeMem, Ea.addr, Ea.offset,
      ready.value, Transfer.run, Transfer.Plan.put, p, dest]
  have bytes := Transfer.Forward.bytes 1 p a.isa.mem dest.toNat 0 rfl
    (by simp [p, Transfer.Forward.addr]) (by simp [p])
    ⟨ready.room, by simp [p]⟩
  rw [← mem] at bytes
  have stack : ∀ off : Nat, off ≤ 8 →
      b.isa.readMem .q (sp + BitVec.ofNat 64 off) = a.isa.readMem .q (sp + BitVec.ofNat 64 off) := by
    intro off h
    apply Mem.readN_congr
    intro j hj
    apply bytes.2
    change j < 8 at hj
    have fits : sp.toNat + 16 ≤ 2^64 := ready.stack
    have sep : sp.toNat + 16 ≤ dest.toNat ∨ dest.toNat + 4 ≤ sp.toNat := ready.separate
    change _ < _ ∨ dest.toNat + 4 ≤ _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + off < 2^64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + off + j < 2^64)]
    omega
  have target : d.isa.readMem .q (d.isa.regs.get .rsp) = returnPC t :=
    (stack 8 (by decide)).trans ready.target
  refine ⟨z, ?_, target, ?_, ?_, ?_, ?_, bytes.2⟩
  · intro P s i bound init
    obtain ⟨pc, live⟩ := ready.entry
    obtain ⟨_, _, _, _, _, _, _, _, _, _, code, _⟩ := endpoints t
    unfold Decodes at code
    rw [← pc] at code
    apply segment _ code s bound init
    refine .next (op := errnoStore.insn) (.head _) ⟨live, by simp [errnoStore, Stub.Move.insn]⟩
      (errnoStore.correct i a live) ?_
    refine .next (op := minusOne.insn) (.tail _ (.head _)) ⟨live, by simp [minusOne, Stub.Move.insn]⟩
      (minusOne.correct i b live) ?_
    refine .next (op := .user ⟨.pop .q (.reg .rbx), 1⟩)
      (.tail _ (.tail _ (.head _))) ⟨live, by simp⟩ (b := d) ?_ ?_
    · have running : c.isa.stopped = false := live
      change effect _ i c = _
      simp [effect, step, running, d, popSaved, Cpu.writeOperand, Cpu.advance, Cpu.setRip]
      rfl
    · exact Stub.leafReturn i d (.tail _ (.tail _ (.tail _ (.head _)))) live (target ▸ canon)
  · simp [z, d, c, Stub.popReturn, popSaved, minusOne, Stub.Move.apply, retire,
      Cpu.setRip, Cpu.advance, Cpu.popValue, Cpu.setReg, Value.trunc]
  · have same := stack 0 (by decide)
    simp only [BitVec.add_zero] at same
    exact same
  · change sp + 8 + 8 = sp + 16
    rw [BitVec.add_assoc]; rfl
  · intro j hj
    have hit := bytes.1 j hj
    change b.isa.mem.read (Transfer.Forward.addr (dest.toNat + j)) =
      ((BitVec.ofNat 64 e) >>> (8 * (j % 4))).setWidth 8 at hit
    rw [Nat.mod_eq_of_lt hj] at hit
    simp [Transfer.Forward.addr, BitVec.ofNat_add] at hit
    exact hit

def Invocation.returnedToCaller (v : Invocation) (z : Native) :=
  z.isa.rip = returnPC v.link ∧ (z.isa.regs.get .rbx).toNat = v.requested ∧
    if v.raw < 0 then z.isa.regs.get .rax = -1 ∧ ∃ slot, ErrnoBytes z slot v.raw.natAbs
    else z.isa.regs.get .rax = BitVec.ofInt 64 v.raw

structure ReturnLinks (rt : Runtime) (v : Invocation) : Prop where
  canonicalPC : canonical (returnPC v.link) = true
  normal : rt.Covers (returnSite v.link.image.lib.result 10)
  error : rt.Covers (returnSite v.link.image.lib.result 7)
  slot : ∀ a, rt.domain a → a.isa.rip = passPC v.link.image →
    a.isa.regs.get .rax = BitVec.ofInt 64 v.raw →
    a.isa.stopped = false ∧ a.isa.readMem .q (a.isa.regs.get .rsp) = returnPC v.link
  lookup : v.raw < 0 → ∀ a, rt.domain a → a.isa.rip = failPC v.link.image →
    a.isa.regs.get .rax = BitVec.ofInt 64 v.raw →
    MustReach rt.step (fun b => ErrorStack v.link b v.raw.natAbs ∧
      (b.isa.readMem .q (b.isa.regs.get .rsp)).toNat = v.requested) a

private theorem return_total {rt : Runtime} {v : Invocation} (h : ReturnLinks rt v)
    (a : Native) (dom : rt.domain a)
    (pc : a.isa.rip = (if v.raw < 0 then failPC v.link.image else passPC v.link.image))
    (value : a.isa.regs.get .rax = BitVec.ofInt 64 v.raw)
    (cursor : (a.isa.regs.get .rbx).toNat = v.requested) :
    MustReach rt.step v.returnedToCaller a := by
  by_cases failure : v.raw < 0
  · rw [ite_eq_left failure] at pc
    apply (h.lookup failure a dom pc value).bind
    rintro b ⟨ready, saved⟩
    obtain ⟨z, run, endPC, result, back, _, errno, _⟩ :=
      errno_return v.link b v.raw.natAbs ready h.canonicalPC
    apply (onSite h.error run).mono
    rintro _ rfl
    exact ⟨endPC, by rw [back, saved], by rw [ite_eq_left failure]; exact ⟨result, _, errno⟩⟩
  rw [ite_eq_right failure] at pc
  obtain ⟨live, slot⟩ := h.slot a dom pc value
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, endInfo⟩ := endpoints v.link
  have ret : InstalledRun (returnSite v.link.image.lib.result 10) a [.tau] (Stub.popReturn a) := by
    intro P s i mem init
    have code := endInfo.1
    unfold Decodes at code
    rw [← endInfo.2, ← pc] at code
    exact segment (Stub.leafReturn i a (.head _) live (slot ▸ h.canonicalPC)) code s mem init
  apply (onSite h.normal ret).mono
  rintro _ rfl
  exact ⟨slot, cursor, by rw [ite_eq_right failure]; exact value⟩

/-- A handler result belongs to this invocation only when it comes from
the selected handler entry. Equal return values are not invocation IDs. -/
def Invocation.finished (v : Invocation) (rt : Runtime) (d k : Native) :=
  let run := fun (s : Site) =>
    MustReach (nativeEdge (layout s.pc s.code) rt.text 0) (· = k) d
  if v.raw = -(denied v.link.image : Int) then run v.link.image.os.reject
  else if v.raw < 0 then k = d
  else match v.sink with
  | .copy => run v.link.image.os.copy
  | .discard => run v.link.image.os.count

/-- The privileged transfer uses the architectural CPU rule. The
connector supplies the saved frame, mapping and fetch, not the successor. -/
def ReturnEdge (rt : Runtime) (a z : Native) :=
  ∃ d, rule rt.cfg (fun _ _ op => op = .sysret) 0 ((snapshot rt.text a).cpus 0)
    (.vis (.syscallReturn 0)) d ∧ d.arch = z

def ReturnReady (t : LinkedTriple) (rt : Runtime) (a : Native) :=
  Entry t.image.os.leave a ∧
  Solver.Isa.Jit.Continuation.X64.fetch a (t.image.os.leave.code.flatten.map UInt8.toBitVec) ∧
  enabled rt.cfg a .sysret

theorem installed_sysret (t : LinkedTriple) (rt : Runtime) (a : Native)
    (ready : ReturnReady t rt a) (z : Native) : ReturnEdge rt a z ↔ z = sysret a := by
  constructor
  · rintro ⟨d, ⟨op, rfl, _, eq⟩, rfl⟩
    exact congrArg (fun pair => pair.2.arch) eq.symm
  rintro rfl
  have bytes := (linked_fragments t).2.2.2.2.1.1
  obtain ⟨⟨_, live⟩, fetch, ok⟩ := ready
  rw [← bytes] at fetch
  exact ⟨_, Solver.Isa.Syscall.refine rt.cfg .leave 0 ((snapshot rt.text a).cpus 0)
    _ _ ⟨⟨live, fetch, ok⟩, rfl, rfl⟩, rfl⟩

def Invocation.restored (v : Invocation) (rt : Runtime) (b : Native) :=
  ReturnReady v.link rt b ∧
  b.isa.regs.get .rax = BitVec.ofInt 64 v.raw ∧
  (∀ z, rt.step b z ↔ ReturnEdge rt b z) ∧
  ((sysret b).mode = .user → (sysret b).isa.regs.get .rax = BitVec.ofInt 64 v.raw →
    MustReach rt.step (fun a => Entry v.link.image.lib.result a ∧
      a.isa.regs.get .rdi = BitVec.ofInt 64 v.raw ∧ (a.isa.regs.get .rbx).toNat = v.requested)
      (sysret b))

/-- Each intervening path has its own progress obligation. Restoration
supplies the hardware frame. ReturnLinks locates the TLS and stack slots. -/
structure CallLinks (rt : Runtime) (v : Invocation) : Prop where
  returns : ReturnLinks rt v
  caller : rt.Covers v.link.image.user.invoke
  plt : canonical (BitVec.ofNat 64 v.link.image.user.plt.pc) = true
  marshal : ∀ a, rt.domain a → a.isa.rip = BitVec.ofNat 64 v.link.image.user.plt.pc →
    a.isa.regs.get .rsi = v.base → (a.isa.regs.get .rdx).toNat = v.requested →
    MustReach rt.step v.lib a
  trap : rt.Covers v.link.image.lib.enter
  dispatch : ∀ a, rt.domain a → a.mode = .kernel → a.isa.rip = a.read .lstar →
    a.isa.regs.get .rsi = v.base → (a.isa.regs.get .rdx).toNat = v.requested →
    MustReach rt.step (fun d => v.handler d ∧ ∀ k, rt.domain k → v.finished rt d k →
      v.written k → MustReach rt.step (v.restored rt) k) a
  copy : rt.Covers v.link.image.os.copy
  count : rt.Covers v.link.image.os.count
  reject : rt.Covers v.link.image.os.reject
  leave : Bound (layout v.link.image.os.leave.pc v.link.image.os.leave.code) rt.text
  result : rt.Covers (v.link.image.lib.result.headWindow 3)
  good : canonical (passPC v.link.image) = true

def Exiting (t : LinkedTriple) (a : Native) :=
  Entry t.image.lib.terminate a ∧ (a.read .efer)[0] = true

structure ExitLinks (rt : Runtime) (t : LinkedTriple) : Prop where
  terminate : rt.Covers t.image.lib.terminate
  selectExit : ∀ a, rt.domain a → a.mode = .kernel → (a.isa.regs.get .rax).toNat = t.image.stopNumber →
    MustReach rt.step (Entry t.image.os.finish) a
  finish : rt.Covers t.image.os.finish
  canonicalExit : canonical (BitVec.ofNat 64 t.image.os.target.entry) = true

structure Connectors (rt : Runtime) (v : Invocation) : Prop extends CallLinks rt v where
  exit : ExitLinks rt v.link
  continuation : ∀ a, rt.domain a → v.returnedToCaller a →
    MustReach rt.step (fun b => Entry v.link.image.lib.terminate b ∧ (b.read .efer)[0] = true) a

private theorem handler_total {rt : Runtime} {v : Invocation} (h : CallLinks rt v)
    (a : Native) (ready : v.handler a) :
    MustReach rt.step (fun k => v.written k ∧ v.finished rt a k) a := by
  unfold Invocation.handler at ready
  unfold Invocation.written Invocation.finished
  by_cases deniedResult : v.raw = -(denied v.link.image : Int)
  · have pos := (endpoints v.link).2.2.1
    have failed : v.raw < 0 := by omega
    simp only [deniedResult, ↓reduceIte] at ready
    obtain ⟨⟨pc, live⟩, canon⟩ := ready
    obtain ⟨z, run, result, _⟩ := negative_return v.link a pc live canon
    obtain ⟨_, _, _, total⟩ := run cutpoints (snapshot rt.text a) 0 h.reject.1 rfl
    apply (covered h.reject total).mono
    rintro _ rfl
    simp only [failed, ↓reduceIte]
    simp only [↓reduceIte, deniedResult, BitVec.ofInt_neg, BitVec.ofInt_natCast]
    exact ⟨result, total⟩
  simp only [deniedResult, ↓reduceIte] at ready ⊢
  by_cases failed : v.raw < 0
  · simp only [failed, ↓reduceIte] at ready ⊢
    exact .done ⟨ready, rfl⟩
  simp only [failed, ↓reduceIte] at ready ⊢
  cases sink : v.sink with
  | discard =>
    rw [sink] at ready
    obtain ⟨⟨pc, live⟩, canon, length⟩ := ready
    obtain ⟨z, run, result, _⟩ := count_return v.link a pc live canon
    obtain ⟨_, _, _, total⟩ := run cutpoints (snapshot rt.text a) 0 h.count.1 rfl
    apply (covered h.count total).mono
    rintro _ rfl
    exact ⟨by rw [result, length], total⟩
  | copy =>
    rw [sink] at ready
    obtain ⟨⟨pc, live⟩, df, _, len, safe, src⟩ := ready
    have fits : v.first + v.raw.toNat ≤ v.payload.size :=
      Nat.le_trans (Nat.add_le_add_left v.accepted _) v.inBounds
    obtain ⟨z, _, total, zero, copied, _⟩ := copy_interval v.link v.payload v.first v.raw.toNat
      fits cutpoints (snapshot rt.text a) 0 a h.copy.1 rfl pc live df len safe src
    apply (covered h.copy total).mono
    rintro b rfl
    exact ⟨⟨zero, (a.isa.regs.get .rdi).toNat, safe.1, copied⟩, total⟩

private theorem Runtime.bind {rt : Runtime} {A B : Native → Prop} {a : Native}
    (dom : rt.domain a) (path : MustReach rt.step A a)
    (next : ∀ z, rt.domain z → A z → MustReach rt.step B z) : MustReach rt.step B a := by
  induction path with
  | done hit => exact next _ dom hit
  | next progress _ ih =>
    exact .next progress fun z edge => ih z edge (rt.closed _ _ dom edge)

private theorem through_call {rt : Runtime} {v : Invocation} {post : Native → Prop}
    (h : CallLinks rt v) (a : Native) (dom : rt.domain a) (start : v.call a)
    (next : ∀ z, rt.domain z → v.returnedToCaller z → MustReach rt.step post z) :
    MustReach rt.step (fun k => v.written k ∧ MustReach rt.step
      (fun z => v.returnedToCaller z ∧ MustReach rt.step post z) k) a := by
  obtain ⟨⟨pc, live⟩, base, len⟩ := start
  obtain ⟨u, call, plt, ptr, n, _⟩ := caller_call v.link a pc live h.plt
  apply Runtime.bind dom (onSite h.caller call)
  rintro _ du rfl
  apply Runtime.bind du (h.marshal _ du plt (ptr.trans base) ((congrArg BitVec.toNat n).trans len))
  rintro b db ⟨⟨pcB, liveB⟩, enabled, num, addr, size⟩
  obtain ⟨_, _, enter, mode, entry, _, buf, count⟩ := wrapper_trap v.link cutpoints
    (snapshot rt.text b) 0 b rfl h.trap.1 pcB liveB enabled num
  apply Runtime.bind db (covered h.trap enter)
  rintro _ dc rfl
  apply Runtime.bind dc (h.dispatch _ dc mode entry (buf.trans addr)
    ((congrArg BitVec.toNat count).trans size))
  rintro d dd ⟨ready, restore⟩
  apply Runtime.bind dd (handler_total h d ready)
  rintro k dk ⟨written, finished⟩
  refine .done ⟨written, ?_⟩
  apply Runtime.bind dk (restore k dk finished written)
  rintro f df ⟨ready, value, covers, resume⟩
  have only := fun z => (covers z).trans (installed_sysret v.link rt f ready z)
  have ret : rt.step f (sysret f) := (only _).mpr rfl
  refine .next ⟨_, ret⟩ ?_
  intro user e
  have eq := (only _).mp e
  subst user
  have userDom := rt.closed _ _ df ret
  have facts := Solver.Isa.Syscall.exit_frame f
  have result : (sysret f).isa.regs.get .rax = BitVec.ofInt 64 v.raw := by
    rw [facts.2.2.2.2.1, value]
  apply Runtime.bind userDom (resume facts.1 result)
  rintro g dg ⟨⟨pcG, liveG⟩, arg, cursor⟩
  obtain ⟨z, branch, selected, saved, _, keep⟩ :=
    result_branch v.link g v.raw v.lower v.upper arg pcG liveG h.good
  apply Runtime.bind dg (onSite h.result branch)
  rintro _ dz rfl
  apply Runtime.bind dz (return_total h.returns _ dz selected saved (by rw [keep, cursor]))
  exact fun r dr ret => .done ⟨ret, next r dr ret⟩

private theorem through_exit {rt : Runtime} {t : LinkedTriple} (h : ExitLinks rt t)
    (x : Native) (dx : rt.domain x) (start : Exiting t x) :
    MustReach rt.step (Retired t.image.os.target) x := by
  obtain ⟨⟨pcX, liveX⟩, sce⟩ := start
  obtain ⟨_, _, last, stop, number⟩ := exit_trap t cutpoints
    (snapshot rt.text x) 0 x rfl h.terminate.1 pcX liveX sce
  apply Runtime.bind dx (covered h.terminate stop)
  rintro _ dy rfl
  rw [last] at number
  apply Runtime.bind dy (h.selectExit _ dy rfl number)
  rintro w _ ⟨pcW, liveW⟩
  obtain ⟨dst, run, target⟩ := exit_target t w pcW liveW h.canonicalExit
  exact (onSite h.finish run).mono fun _ eq => eq.symm ▸ target

/-- Composition in the actual native state space. For each installed
invocation the handler observation is mandatory before reaching the exit.
No connector can skip a selected instruction by adding a second edge. -/
theorem cross_layer_installed {rt : Runtime} {v : Invocation} (h : Connectors rt v)
    (a : Native) (dom : rt.domain a) (start : v.call a) :
    MustReach rt.step (fun k => v.written k ∧
      MustReach rt.step (fun z => v.returnedToCaller z ∧
        MustReach rt.step (Retired v.link.image.os.target) z) k) a := by
  apply through_call h.toCallLinks a dom start
  intro z dz back
  apply Runtime.bind dz (h.continuation z dz back)
  exact through_exit h.exit

private def adjust (a : Native) (r : GPR) (sub : Bool) : Native :=
  let x := a.isa.getReg .q r
  let y := a.isa.getReg .q .rax
  let flags := if sub then Flags.sub .q x y a.isa.flags else Flags.add .q x y a.isa.flags
  let value := if sub then Flags.subResult .q x y else Flags.addResult .q x y
  retire a (((a.isa.setFlags flags).setReg .q r value).advance 3)

private theorem adjust_effect (a : Native) (r : GPR) (sub : Bool) (i : CpuId)
    (live : a.isa.stopped = false) :
    effect (.user ⟨.bin (if sub then .sub else .add) .q (.reg r) (.reg .rax), 3⟩) i a =
      (.tau, adjust a r sub) := by
  cases sub <;> simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, adjust, Cpu.advance, Cpu.setRip]

/-- The decoded back edge updates all three registers. Progress is required
from the environment: zero progress would leave the machine rank unchanged. -/
theorem retry_update (t : LinkedTriple) (a : Native) (start : Entry (updateSite t.image) a)
    (canonicalPC : canonical (header t.image) = true)
    (positive : 0 < (a.isa.regs.get .rax).toNat)
    (fits : (a.isa.regs.get .rax).toNat ≤ (a.isa.regs.get .r14).toNat) :
    ∃ z : Native, InstalledRun (updateSite t.image) a [.tau,.tau,.tau,.tau] z ∧
      z.isa.rip = header t.image ∧ z.isa.stopped = false ∧ z.isa.mem = a.isa.mem ∧
      z.isa.regs.get .rbx = a.isa.regs.get .rbx + a.isa.regs.get .rax ∧
      z.isa.regs.get .r15 = a.isa.regs.get .r15 + a.isa.regs.get .rax ∧
      (z.isa.regs.get .r14).toNat = (a.isa.regs.get .r14).toNat - (a.isa.regs.get .rax).toNat ∧
      (z.isa.regs.get .r14).toNat < (a.isa.regs.get .r14).toNat := by
  obtain ⟨pc, live⟩ := start
  let b := adjust a .rbx false
  let c := adjust b .r15 false
  let d := adjust c .r14 true
  let z := retire d (d.isa.setRip (header t.image))
  have eq : z.isa.regs.get .rbx = a.isa.regs.get .rbx + a.isa.regs.get .rax ∧
      z.isa.regs.get .r15 = a.isa.regs.get .r15 + a.isa.regs.get .rax ∧
      z.isa.regs.get .r14 = a.isa.regs.get .r14 - a.isa.regs.get .rax := by
    simp [z, d, c, b, adjust, retire, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip,
      Cpu.advance, Flags.addResult, Flags.subResult, Value.trunc]
  have rem := (congrArg BitVec.toNat eq.2.2).trans
    (BitVec.toNat_sub_of_le (BitVec.le_def.mpr fits))
  refine ⟨z, ?_, rfl, live, rfl, eq.1, eq.2.1, rem, by omega⟩
  intro P s i mem init
  obtain ⟨_, _, _, _, _, _, _, lifted, _⟩ := endpoints t
  unfold Decodes at lifted
  rw [← pc] at lifted
  apply segment _ lifted s mem init
  refine .next (op := .user ⟨.bin .add .q (.reg .rbx) (.reg .rax), 3⟩)
    (.head _) ⟨live, by simp⟩ (adjust_effect a .rbx false i live) ?_
  refine .next (op := .user ⟨.bin .add .q (.reg .r15) (.reg .rax), 3⟩)
    (.tail _ (.head _)) ⟨live, by simp⟩ (adjust_effect b .r15 false i live) ?_
  refine .next (op := .user ⟨.bin .sub .q (.reg .r14) (.reg .rax), 3⟩)
    (.tail _ (.tail _ (.head _))) ⟨live, by simp⟩ (adjust_effect c .r14 true i live) ?_
  refine .next (op := .user ⟨.jmp (.rel (loopDisplacement t.image)), 2⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) ⟨live, by simp⟩ ?_ (.done _)
  have run : d.isa.stopped = false := live
  have jump : d.isa.rip + 2#64 + loopDisplacement t.image = header t.image := by
    change a.isa.rip + 3 + 3 + 3 + 2 + _ = _
    rw [pc, BitVec.add_assoc _ 3 3, BitVec.add_assoc _ 3 (3 + 3), BitVec.add_assoc _ (3 + (3 + 3)) 2]
    rfl
  change effect _ i d = _
  simp [effect, step, run, jump, Cpu.setRipChecked, canonicalPC, z, Cpu.setRip]

/-- A native batch lives in one address space. Unlike the abstract stream,
its initial count and source interval must be representable. -/
private theorem loop_ok (t : LinkedTriple) : LoopOK t.image := by
  have h := t.checked
  simp only [wellLinked, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.2

/-- The physical remaining-count test selects the return block precisely
at zero. The instruction leaves every general register untouched. -/
theorem remaining_test (t : LinkedTriple) (a : Native)
    (pc : a.isa.rip = header t.image) (live : a.isa.stopped = false)
    (canon : canonical (donePC t.image) = true) :
    ∃ z : Native, InstalledRun t.image.user.test a [.tau,.tau] z ∧
      z.isa.rip = (if (a.isa.regs.get .r14).toNat = 0 then donePC t.image else bodyPC t.image) ∧
      z.isa.stopped = false ∧ z.isa.regs = a.isa.regs ∧ z.isa.mem = a.isa.mem := by
  let n := a.isa.getReg .q .r14
  let b := retire a ((a.isa.undefBit.2.setFlags
    (Flags.logic .q (Value.trunc .q (n &&& n)) a.isa.undefBit.1 a.isa.flags)).advance 3)
  let dst := if (a.isa.regs.get .r14).toNat = 0 then donePC t.image else bodyPC t.image
  let z := retire b (b.isa.setRip dst)
  refine ⟨z, ?_, rfl, live, rfl, rfl⟩
  intro P s i mem init
  obtain ⟨_, _, start, code, _⟩ := loop_ok t
  unfold Decodes at code
  rw [← start, ← pc] at code
  apply segment _ code s mem init
  refine .next (op := .user ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩)
    (.head _) ⟨live, by simp⟩ (b := b) ?_ ?_
  · simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand, b, n, Cpu.advance, Cpu.setRip]
  refine .next (op := .user ⟨.jcc .e (donePC t.image - bodyPC t.image), 2⟩)
    (.tail _ (.head _)) ⟨live, by simp⟩ ?_ (.done _)
  have running : b.isa.stopped = false := live
  have fall : b.isa.rip + 2#64 = bodyPC t.image := by
    change a.isa.rip + 3 + 2 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have taken : bodyPC t.image + (donePC t.image - bodyPC t.image) = donePC t.image := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have test : Cc.e.eval b.isa.flags = true ↔ (a.isa.regs.get .r14).toNat = 0 := by
    simp [b, n, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Cpu.getReg,
      Cpu.setFlags, Cpu.advance, retire, BitVec.toNat_eq]
  change effect _ i b = _
  simp [effect, step, running, fall, taken, test, z, dst, Cpu.setRipChecked, canon, Cpu.setRip]
  split <;> rfl

structure Batch where
  link : LinkedTriple
  payload : Payload
  n : Nat
  frame : Frame
  sink : ObservedSink
  bound : n ≤ payload.size
  valid : frame.Valid
  resident : Resident frame payload n
  representable : n < 2^64

def Batch.amount (b : Batch) (j : Nat) := min b.link.image.cap (b.n - j)

def Batch.part (b : Batch) (j : Nat) (more : j < b.n) : Invocation where
  link := b.link
  payload := b.payload
  first := j
  requested := b.n - j
  base := BitVec.ofNat 64 (b.frame.input.toNat + j)
  sink := b.sink
  raw := b.amount j
  inBounds := by have := b.bound; omega
  lower := by omega
  upper := Int.ofNat_le.mpr (Nat.min_le_left _ _)
  accepted := by simp only [Int.toNat_natCast]; exact Nat.min_le_right _ _

def Batch.preserved (b : Batch) (a : Native) :=
  intact b.frame (fun p => UInt8.ofBitVec (a.isa.mem.read p.toBitVec))

def Batch.registers (b : Batch) (j : Nat) (a : Native) :=
  a.isa.regs.get .rbx = BitVec.ofNat 64 j ∧
  a.isa.regs.get .r15 = BitVec.ofNat 64 (b.frame.input.toNat + j) ∧
  (a.isa.regs.get .r14).toNat = b.n - j ∧ b.preserved a

private def popGpr (a : Native) (r : GPR) (len : Nat) : Native :=
  let (old, cpu) := a.isa.popValue .q
  retire a ((cpu.setReg .q r old).advance len)

private theorem pop_effect (a : Native) (r : GPR) (len : Nat) (i : CpuId)
    (live : a.isa.stopped = false) :
    effect (.user ⟨.pop .q (.reg r),len⟩) i a = (.tau, popGpr a r len) := by
  simp [effect, step, live, popGpr, Cpu.writeOperand, Cpu.advance, Cpu.setRip]
  rfl

private def unpad (a : Native) : Native :=
  let x := a.isa.getReg .q .rsp
  let flags := Flags.add .q x 8 a.isa.flags
  retire a (((a.isa.setFlags flags).setReg .q .rsp (Flags.addResult .q x 8)).advance 4)

private theorem read_set (rs : Regs) (r : GPR) (v : Val) (k : GPR) :
    (rs.set r v).get k = if k = r then v else rs.get k := by
  split
  · subst k; simp
  · exact Regs.get_set_ne _ _ _ _ (Ne.symm ‹k ≠ r›)

private theorem pop_get (a : Native) (r k : GPR) (len : Nat) :
    (popGpr a r len).isa.regs.get k =
      if k = r then a.isa.readMem .q (a.isa.regs.get .rsp)
      else if k = .rsp then a.isa.regs.get .rsp + 8 else a.isa.regs.get k := by
  simp [popGpr, Cpu.popValue, retire, Cpu.advance, Cpu.setReg, read_set]

private theorem pad_get (a : Native) (k : GPR) :
    (unpad a).isa.regs.get k =
      if k = .rsp then a.isa.regs.get .rsp + 8 else a.isa.regs.get k := by
  simp [unpad, Cpu.getReg, Cpu.setFlags, retire, Cpu.advance, Cpu.setReg, Value.trunc,
    Flags.addResult, read_set]

private theorem ret_get (a : Native) (k : GPR) :
    (Stub.popReturn a).isa.regs.get k =
      if k = .rsp then a.isa.regs.get .rsp + 8 else a.isa.regs.get k := by
  simp [Stub.popReturn, retire, Cpu.setRip, Cpu.setReg, read_set]

private theorem move_get (a : Native) (k : GPR) :
    (resultMove.apply a).isa.regs.get k =
      if k = .rax then a.isa.regs.get .rbx else a.isa.regs.get k := by
  simp [resultMove, Stub.Move.apply, retire, Cpu.getReg, Cpu.advance, Cpu.setReg, Value.trunc,
    read_set]

def Batch.continuation (b : Batch) := BitVec.ofNat 64 b.link.image.user.prepare.endPC

/-- The saved stack image belongs to the original caller. Two more
nonvolatile registers are live across the whole loop. -/
def Batch.saved (b : Batch) (a : Native) : Prop :=
  let sp := a.isa.regs.get .rsp
  let slot := fun (off : Val) => a.isa.readMem .q (sp + off)
  let reg := fun r => BitVec.ofNat 64 (b.frame.caller.regs r)
  sp.toNat + 48 < 2^64 ∧ sp + 48 = BitVec.ofNat 64 b.frame.caller.sp ∧
    slot 8 = reg .rbx ∧ slot 16 = reg .r14 ∧ slot 24 = reg .r15 ∧ slot 32 = reg .rbp ∧
    slot 40 = b.continuation ∧ a.isa.regs.get .r12 = reg .r12 ∧ a.isa.regs.get .r13 = reg .r13

def Batch.returned (b : Batch) (a : Native) : Prop :=
  let reg := fun r => BitVec.ofNat 64 (b.frame.caller.regs r)
  a.isa.rip = b.continuation ∧ a.isa.regs.get .rax = BitVec.ofNat 64 b.n ∧
    a.isa.regs.get .rsp = BitVec.ofNat 64 b.frame.caller.sp ∧
    a.isa.regs.get .rbx = reg .rbx ∧ a.isa.regs.get .rbp = reg .rbp ∧
    a.isa.regs.get .r12 = reg .r12 ∧ a.isa.regs.get .r13 = reg .r13 ∧
    a.isa.regs.get .r14 = reg .r14 ∧ a.isa.regs.get .r15 = reg .r15 ∧ b.preserved a

/-- The final move, stack adjustment, four pops and RET execute on
installed bytes. The return value is the accumulated count. -/
theorem batch_return (b : Batch) (a : Native)
    (entry : Entry b.link.image.user.epilogue a) (saved : b.saved a)
    (regs : b.registers b.n a) (canon : canonical b.continuation = true) :
    ∃ z : Native, InstalledRun b.link.image.user.epilogue a (List.replicate 7 .tau) z ∧
      b.returned z := by
  let m := resultMove.apply a
  let u := unpad m
  let r := popGpr u .rbx 1
  let s := popGpr r .r14 2
  let t := popGpr s .r15 2
  let f := popGpr t .rbp 1
  let z := Stub.popReturn f
  obtain ⟨pc, live⟩ := entry
  obtain ⟨_, sp, bx, r14, r15, bp, dest, r12, r13⟩ := saved
  have target : f.isa.readMem .q (f.isa.regs.get .rsp) = b.continuation := by
    simp [f, t, s, r, u, m, pop_get, pad_get, move_get, BitVec.add_assoc]
    exact dest
  refine ⟨z, ?_, ?_⟩
  · intro P state i mem init
    have code := (loop_ok b.link).2.2.2.2.1
    unfold Decodes at code
    rw [← pc] at code
    apply segment _ code state mem init
    refine .next (op := resultMove.insn) (.head _) ⟨live, by simp [resultMove, Stub.Move.insn]⟩
      (resultMove.correct i a live) ?_
    refine .next (op := .user ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩)
      (.tail _ (.head _)) ⟨live, by simp⟩ (b := u) ?_ ?_
    · have running : m.isa.stopped = false := live
      change effect _ i m = _
      simp [effect, step, running, wellFormed2, Operand.isMem, Cpu.readOperand,
        u, unpad, Cpu.advance, Cpu.setRip, Cpu.writeOperand, Value.trunc]
    refine .next (op := .user ⟨.pop .q (.reg .rbx),1⟩)
      (.tail _ (.tail _ (.head _))) ⟨live, by simp⟩ (pop_effect u .rbx 1 i live) ?_
    refine .next (op := .user ⟨.pop .q (.reg .r14),2⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) ⟨live, by simp⟩ (pop_effect r .r14 2 i live) ?_
    refine .next (op := .user ⟨.pop .q (.reg .r15),2⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ⟨live, by simp⟩ (pop_effect s .r15 2 i live) ?_
    refine .next (op := .user ⟨.pop .q (.reg .rbp),1⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ⟨live, by simp⟩
      (pop_effect t .rbp 1 i live) ?_
    exact Stub.leafReturn i f (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      live (target ▸ canon)
  · refine ⟨target, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, regs.2.2.2⟩
    all_goals simp [z, f, t, s, r, u, m, ret_get, pop_get, pad_get, move_get, BitVec.add_assoc]
    · exact regs.1
    · exact sp
    · exact bx
    · exact bp
    · exact r12
    · exact r13
    · exact r14
    · exact r15

def Batch.loop (b : Batch) (rt : Runtime) (j : Nat) (a : Native) :=
  rt.domain a ∧ j ≤ b.n ∧ a.isa.rip = header b.link.image ∧
    a.isa.stopped = false ∧ b.registers j a

def Batch.body (b : Batch) (j : Nat) (a : Native) :=
  a.isa.rip = bodyPC b.link.image ∧ a.isa.stopped = false ∧ b.registers j a

def Batch.exited (b : Batch) (rt : Runtime) (a : Native) :=
  MustReach rt.step (fun z => b.returned z ∧
    MustReach rt.step (Retired b.link.image.os.target) z) a

/-- A return must actually supply the positive count and restore the saved
cursor. The update arithmetic, back edge, transfer, branch and traps are
outside the connector obligations. -/
structure LoopLinks (rt : Runtime) (b : Batch) : Prop where
  test : rt.Covers b.link.image.user.test
  done : canonical (donePC b.link.image) = true
  enter : ∀ j (h : j < b.n) a, rt.domain a → b.body j a → MustReach rt.step (b.part j h).call a
  call : ∀ j (h : j < b.n), CallLinks rt (b.part j h)
  resume : ∀ j, j < b.n → ∀ z, rt.domain z → z.isa.rip = returnPC b.link →
    (z.isa.regs.get .rbx).toNat = b.n - j → z.isa.regs.get .rax = BitVec.ofNat 64 (b.amount j) →
    MustReach rt.step (fun a => Entry (updateSite b.link.image) a ∧ b.registers j a ∧
      (a.isa.regs.get .rax).toNat = b.amount j) z
  update : rt.Covers (updateSite b.link.image)
  back : canonical (header b.link.image) = true
  slots : ∀ a, b.loop rt b.n a → b.saved a
  epilogue : rt.Covers b.link.image.user.epilogue
  caller : canonical b.continuation = true

structure BatchLinks (rt : Runtime) (b : Batch) : Prop extends LoopLinks rt b where
  leave : ∀ a, rt.domain a → b.returned a → MustReach rt.step (Exiting b.link) a
  exit : ExitLinks rt b.link

private theorem at_test {rt : Runtime} {b : Batch} (links : LoopLinks rt b)
    (j : Nat) (a : Native) (pos : b.loop rt j a) :
    ∃ z, MustReach rt.step (· = z) a ∧
      z.isa.rip = (if b.n - j = 0 then donePC b.link.image else bodyPC b.link.image) ∧
      z.isa.stopped = false ∧ z.isa.regs = a.isa.regs ∧ z.isa.mem = a.isa.mem ∧ b.registers j z := by
  obtain ⟨_, _, pc, live, regs⟩ := pos
  obtain ⟨z, run, target, running, same, mem⟩ := remaining_test b.link a pc live links.done
  rw [regs.2.2.1] at target
  refine ⟨z, onSite links.test run, target, running, same, mem, ?_⟩
  unfold Batch.registers Batch.preserved at regs ⊢
  rw [same, mem]
  exact regs

private theorem loop_done {rt : Runtime} {b : Batch} (links : LoopLinks rt b)
    (a : Native) (pos : b.loop rt b.n a) : MustReach rt.step b.returned a := by
  obtain ⟨z, total, pc, live, same, mem, regs⟩ := at_test links b.n a pos
  simp only [Nat.sub_self, ↓reduceIte] at pc
  have slots := links.slots a pos
  have saved : b.saved z := by
    unfold Batch.saved at slots ⊢
    simp only [Cpu.readMem, same, mem] at slots ⊢
    exact slots
  obtain ⟨u, run, back⟩ := batch_return b z ⟨pc, live⟩ saved regs links.caller
  apply Runtime.bind pos.1 total
  rintro _ dz rfl
  exact (onSite links.epilogue run).mono fun _ eq => eq.symm ▸ back

private theorem batch_done {rt : Runtime} {b : Batch} (links : BatchLinks rt b)
    (a : Native) (pos : b.loop rt b.n a) : b.exited rt a := by
  apply Runtime.bind pos.1 (loop_done links.toLoopLinks a pos)
  intro u du back
  exact .done ⟨back, Runtime.bind du (links.leave u du back) (through_exit links.exit)⟩

private theorem batch_round {rt : Runtime} {b : Batch} (links : LoopLinks rt b)
    (j : Nat) (more : j < b.n) :
    BlockSpec rt.step (b.loop rt j) (fun k =>
      (b.part j more).written k ∧ MustReach rt.step (b.loop rt (j + b.amount j)) k) := by
  constructor
  intro x inv
  have dom := inv.1
  obtain ⟨z, path, pc, live, _, _, regs⟩ := at_test links j x inv
  rw [ite_eq_right (by omega : ¬ b.n - j = 0)] at pc
  have diff : x ≠ z := by
    intro eq
    rw [← eq, inv.2.2.1, bodyPC] at pc
    rw [BitVec.add_comm] at pc
    have bad := congrArg (fun x => x - header b.link.image) pc
    simp [BitVec.add_sub_cancel] at bad
  have actual : MustReach₁ rt.step (· = z) x := by
    cases path with
    | done hit => exact (diff hit).elim
    | next progress all => exact ⟨progress, all⟩
  refine ⟨actual.1, fun y edge => ?_⟩
  apply Runtime.bind (rt.closed _ _ dom edge) (actual.2 y edge)
  rintro _ dz rfl
  apply Runtime.bind dz (links.enter j more _ dz ⟨pc, live, regs⟩)
  intro u du start
  let next := fun z => Entry (updateSite b.link.image) z ∧ b.registers j z ∧
    (z.isa.regs.get .rax).toNat = b.amount j
  have path := through_call (post := next) (links.call j more) u du start (by
    rintro z dz ⟨pc, cursor, value⟩
    simp [Batch.part] at value
    exact links.resume j more z dz pc cursor value)
  apply Runtime.bind du path
  rintro k dk ⟨written, cont⟩
  refine .done ⟨written, ?_⟩
  apply Runtime.bind dk cont
  rintro ret dr ⟨_, resumed⟩
  apply Runtime.bind dr resumed
  rintro f df ⟨pos, ⟨total, buf, left, keep⟩, count⟩
  have cap := (linked_fragments b.link).1.1
  have size : b.amount j = min b.link.image.cap (b.n-j) := rfl
  obtain ⟨z, run, pc, live, mem, added, advanced, rem, less⟩ :=
    retry_update b.link f pos links.back (by omega) (by omega)
  apply Runtime.bind df (onSite links.update run)
  rintro _ dz rfl
  refine .done ⟨dz, by omega, pc, live, ?_, ?_, by omega, ?_⟩
  · rw [added, total, BitVec.ofNat_add, ← count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [advanced, buf, ← Nat.add_assoc, BitVec.ofNat_add (b.frame.input.toNat + j),
      ← count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · unfold Batch.preserved at keep ⊢
    rw [mem]
    exact keep

/-- Total count in the actual accumulator, a preserved caller region and
an exit at the selected native entry. Empty input needs no syscall. -/
theorem cross_layer_batch_total {rt : Runtime} {b : Batch} (links : BatchLinks rt b)
    (a : Native) (init : b.loop rt 0 a) :
    MustReach rt.step (fun z => b.loop rt b.n z ∧ b.exited rt z) a := by
  have reaches : MustReach rt.step (b.loop rt b.n) a := by
    by_cases zero : 0 = b.n
    · exact .done (zero ▸ init)
    let inv := fun j s => j < b.n ∧ b.loop rt j s
    have sim : CutpointSim rt.step inv (b.loop rt b.n) (remaining b.n) (· < ·) := by
      refine ⟨Nat.lt_wfRel.wf, fun j => ⟨?_⟩⟩
      rintro s ⟨more, atHeader⟩
      obtain ⟨progress, all⟩ := (batch_round links.toLoopLinks j more).run s atHeader
      refine ⟨progress, fun u e => (all u e).bind ?_⟩
      rintro k ⟨_, cont⟩
      apply cont.mono
      intro z reached
      by_cases next : j + b.amount j < b.n
      · have cap := (linked_fragments b.link).1.1
        exact .inr ⟨_, ⟨next, reached⟩, by unfold remaining Batch.amount; omega⟩
      · have eq := Nat.le_antisymm reached.2.1 (Nat.le_of_not_lt next)
        rw [eq] at reached
        exact .inl reached
    exact sim.total (i := 0) ⟨by omega, init⟩
  apply reaches.mono
  intro z atEnd
  exact ⟨atEnd, batch_done links z atEnd⟩

/-- Every requested index belongs to an actually reached transfer. For
a copy, 'written' identifies the destination and *all* bytes of this
interval in native memory. For a discard, only the count is observable. -/
theorem cross_layer_batch_observed {rt : Runtime} {b : Batch} (links : BatchLinks rt b)
    (a : Native) (init : b.loop rt 0 a) (index : Nat) (valid : index < b.n) :
    MustReach rt.step (fun k => ∃ j, ∃ more : j < b.n,
      j ≤ index ∧ index < j + b.amount j ∧ (b.part j more).written k) a := by
  let inv := fun j s => j ≤ index ∧ b.loop rt j s
  let goal := fun k => ∃ j, ∃ more : j < b.n,
    j ≤ index ∧ index < j + b.amount j ∧ (b.part j more).written k
  have sim : CutpointSim rt.step inv goal (remaining b.n) (· < ·) := by
    refine ⟨Nat.lt_wfRel.wf, fun j => ⟨?_⟩⟩
    rintro s ⟨before, atHeader⟩
    have more : j < b.n := by omega
    obtain ⟨progress, all⟩ := (batch_round links.toLoopLinks j more).run s atHeader
    refine ⟨progress, fun u e => (all u e).bind ?_⟩
    rintro k ⟨bytes, cont⟩
    by_cases hit : index < j + b.amount j
    · exact .done (.inl ⟨j, more, before, hit, bytes⟩)
    have cap := (linked_fragments b.link).1.1
    exact cont.mono fun _ reached =>
      .inr ⟨j + b.amount j, ⟨by omega, reached⟩, by unfold remaining Batch.amount; omega⟩
  exact sim.total (i := 0) ⟨Nat.zero_le _, init⟩

/-- Observations are read from native memory at the transfer boundary.
The count-only operation reports no bytes. No payload appears in this predicate. -/
def Captured (sink : ObservedSink) (count : Nat) (a : Native) (bytes : Payload) : Prop :=
  match sink with
  | .discard => (a.isa.regs.get .rax).toNat = count ∧ bytes = #[]
  | .copy => a.isa.regs.get .rcx = 0 ∧ ∃ dst : Nat, dst + count ≤ 2^64 ∧
      bytes = Array.ofFn (fun i : Fin count =>
        UInt8.ofBitVec (a.isa.mem.read (BitVec.ofNat 64 (dst + i.val))))

/-- One ordered observation per handler return. The next observation
starts at the next loop header on the same execution. The terminal
clause requires equality of the entire accumulated output and exit. -/
def Batch.stream (b : Batch) (rt : Runtime) (out : Payload) (j : Nat)
    (acc : Payload) (a : Native) : Prop :=
  if _more : j < b.n then
    MustReach rt.step (fun k => ∃ bytes, Captured b.sink (b.amount j) k bytes ∧
      MustReach rt.step (fun z => b.loop rt (j + b.amount j) z ∧
        b.stream rt out (j + b.amount j) (acc ++ bytes) z) k) a
  else j = b.n ∧ acc = out ∧ b.exited rt a
termination_by b.n - j
decreasing_by
  have cap := (linked_fragments b.link).1.1
  unfold Batch.amount
  omega

private theorem capture_part (b : Batch) (j : Nat) (more : j < b.n) (k : Native)
    (hit : (b.part j more).written k) :
    Captured b.sink (b.amount j) k (b.sink.output (b.payload.extract j (j + b.amount j))) := by
  simp [Invocation.written, Batch.part] at hit
  cases s : b.sink with
  | discard =>
    rw [s] at hit
    exact ⟨hit, rfl⟩
  | copy =>
    rw [s] at hit
    obtain ⟨zero, dst, room, bytes⟩ := hit
    refine ⟨zero, dst, room, ?_⟩
    have bound : j + b.amount j ≤ b.payload.size := by
      have := b.bound
      unfold Batch.amount
      omega
    change b.payload.extract j (j + b.amount j) = _
    apply Array.ext (by simp [Array.size_extract_of_le bound])
    intro i hi hj
    have lt : i < b.amount j := by simpa using hj
    rw [Array.getElem_extract, Array.getElem_ofFn, bytes i lt]

/-- Stronger than separate per-index eventualities: the byte arrays
captured in order along every path concatenate to the entire prefix. -/
theorem cross_layer_batch_stream {rt : Runtime} {b : Batch} (links : BatchLinks rt b)
    (a : Native) (init : b.loop rt 0 a) :
    b.stream rt (b.sink.output (b.payload.extract 0 b.n)) 0 #[] a := by
  suffices all : ∀ j z, b.loop rt j z →
      b.stream rt (b.sink.output (b.payload.extract 0 b.n)) j
        (b.sink.output (b.payload.extract 0 j)) z by
    have h := all 0 a init
    have empty : b.sink.output #[] = #[] := by cases b.sink <;> rfl
    rwa [Array.extract_zero, empty] at h
  intro j
  induction j using WellFounded.induction (InvImage.wf (remaining b.n) Nat.lt_wfRel.wf) with
  | _ j ih =>
    intro z pos
    rw [Batch.stream]
    split
    next more =>
      apply (MustReach.of_step ((batch_round links.toLoopLinks j more).run z pos)).mono
      rintro k ⟨hit, cont⟩
      refine ⟨_, capture_part b j more k hit, ?_⟩
      have append : b.sink.output (b.payload.extract 0 j) ++
          b.sink.output (b.payload.extract j (j + b.amount j)) =
          b.sink.output (b.payload.extract 0 (j + b.amount j)) := by
        cases b.sink <;> simp [ObservedSink.output, Array.extract_append_extract,
          Nat.max_eq_right (Nat.le_add_right j (b.amount j))]
      rw [append]
      apply cont.mono
      intro x after
      have cap := (linked_fragments b.link).1.1
      have dec : remaining b.n (j + b.amount j) < remaining b.n j := by
        unfold remaining Batch.amount
        omega
      exact ⟨after, ih _ dec x after⟩
    next done =>
      have eq := Nat.le_antisymm pos.2.1 (Nat.le_of_not_lt done)
      subst j
      exact ⟨rfl, rfl, batch_done links z pos⟩

/-- The streaming branch reuses the buffer. Its counter is modular,
while the induction variable counting observed bytes is a natural. -/
theorem repeat_read (t : LinkedTriple) (a : Native)
    (entry : Entry t.image.user.repeatBlock a)
    (unlimited : a.isa.regs.get .rbx = 0) (canonicalPC : canonical (nextRead t.image) = true) :
    ∃ z : Native, InstalledRun t.image.user.repeatBlock a [.tau,.tau,.tau] z ∧
      z.isa.rip = nextRead t.image ∧ z.isa.stopped = false ∧ z.isa.mem = a.isa.mem ∧
      z.isa.regs.get .r15 = a.isa.regs.get .r15 + a.isa.regs.get .r13 := by
  obtain ⟨pc, live⟩ := entry
  let x := a.isa.getReg .q .r15
  let y := a.isa.getReg .q .r13
  let b := retire a (((a.isa.setFlags (Flags.add .q x y a.isa.flags)).setReg .q .r15
    (Flags.addResult .q x y)).advance 3)
  let n := b.isa.getReg .q .rbx
  let c := retire b ((b.isa.undefBit.2.setFlags
    (Flags.logic .q (Value.trunc .q (n &&& n)) b.isa.undefBit.1 b.isa.flags)).advance 3)
  let z := retire c (c.isa.setRip (nextRead t.image))
  refine ⟨z, ?_, rfl, live, rfl, ?sum⟩
  case sum =>
    simp [z, c, b, retire, Cpu.setRip, Cpu.advance, Cpu.setFlags, Cpu.setReg,
      Cpu.undefBit, x, y, Flags.addResult, Cpu.getReg, Value.trunc]
  intro P s i mem init
  have code := (loop_ok t).2.2.2.2.2.2.2.2.1
  unfold Decodes at code
  rw [← pc] at code
  apply segment _ code s mem init
  refine .next (op := .user ⟨.bin .add .q (.reg .r15) (.reg .r13),3⟩)
    (.head _) ⟨live, by simp⟩ (b := b) ?_ ?_
  · simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      b, x, y, Cpu.advance, Cpu.setRip]
  refine .next (op := .user ⟨.bin .test .q (.reg .rbx) (.reg .rbx),3⟩)
    (.tail _ (.head _)) ⟨live, by simp⟩ (b := c) ?_ ?_
  · have running : b.isa.stopped = false := live
    change effect _ i b = _
    simp [effect, step, running, wellFormed2, Operand.isMem, Cpu.readOperand,
      c, n, Cpu.advance, Cpu.setRip]
  let fall := BitVec.ofNat 64 t.image.user.repeatBlock.pc + 8
  refine .next (op := .user ⟨.jcc .e (nextRead t.image - fall),2⟩)
    (.tail _ (.tail _ (.head _))) ⟨live, by simp⟩ ?_ (.done _)
  have running : c.isa.stopped = false := live
  have advance : c.isa.rip + 2#64 = fall := by
    change a.isa.rip + 3 + 3 + 2 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have taken : fall + (nextRead t.image - fall) = nextRead t.image := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have test : Cc.e.eval c.isa.flags = true := by
    simp [c, b, n, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc,
      Cpu.getReg, Cpu.setFlags, Cpu.advance, retire, Cpu.setReg, unlimited]
  change effect _ i c = _
  simp [effect, step, running, advance, taken, test, z, Cpu.setRipChecked, canonicalPC, Cpu.setRip]

/-- A read may reuse the same addresses on the next iteration. The local
domain can end on return. Wherever a local step occurs, the ambient
relation has exactly those successors on the same installed text. -/
structure Runtime.Segment (rt inner : Runtime) : Prop where
  text : inner.text = rt.text
  config : inner.cfg = rt.cfg
  steps : ∀ a, inner.domain a → (∃ z, inner.step a z) → ∀ z, rt.step a z ↔ inner.step a z

private theorem embed {rt inner : Runtime} (seg : rt.Segment inner) {a : Native}
    {P : Native → Prop} (dom : inner.domain a) (path : MustReach inner.step P a) :
    MustReach rt.step (fun z => inner.domain z ∧ P z) a := by
  induction path with
  | done h => exact .done ⟨dom, h⟩
  | @next x progress _ ih =>
    have eq := seg.steps x dom progress
    obtain ⟨y, step⟩ := progress
    exact .next ⟨y, (eq y).mpr step⟩ fun z e =>
      ih z ((eq z).mp e) (inner.closed x z dom ((eq z).mp e))

/-- Transfer control from the input loop to its writer without changing
the pointer or count. The return address is the checked continuation. -/
theorem prepared_call (t : LinkedTriple) (a : Native)
    (entry : Entry t.image.user.prepare a)
    (valid : canonical (BitVec.ofNat 64 t.image.user.retry.entry) = true) :
    ∃ z : Native, InstalledRun t.image.user.prepare a [.tau] z ∧
      z.isa.rip = BitVec.ofNat 64 t.image.user.retry.entry ∧
      z.isa.regs.get .rsi = a.isa.regs.get .rsi ∧ z.isa.regs.get .rdx = a.isa.regs.get .rdx ∧
      z.isa.regs.get .rsp = a.isa.regs.get .rsp - 8 := by
  obtain ⟨pc, live⟩ := entry
  let dst := BitVec.ofNat 64 t.image.user.retry.entry
  let z := retire a ((a.isa.push .q (a.isa.rip + 5)).setRip dst)
  refine ⟨z, ?_, rfl, ?ptr, ?len, ?stack⟩
  case ptr => simp [z, retire, Cpu.push, Cpu.setReg, Cpu.writeMem, Cpu.setRip]
  case len => simp [z, retire, Cpu.push, Cpu.setReg, Cpu.writeMem, Cpu.setRip]
  case stack => simp [z, retire, Cpu.push, Cpu.setReg, Cpu.writeMem, Cpu.setRip]
  intro P s i mem init
  have code := (loop_ok t).2.2.2.2.2.2.2.2.2
  unfold Decodes at code
  rw [← pc] at code
  apply segment _ code s mem init
  refine .next (op := preparedCall t.image) (.head _) ⟨live, by simp [preparedCall]⟩ ?_ (.done _)
  simp [preparedCall, effect, step, live, dst, z, pc]
  rw [BitVec.add_comm _ (_ - _), BitVec.sub_add_cancel]
  simp [valid]

structure Reader where
  link : LinkedTriple
  payload : Payload
  n : Nat
  frame : Frame
  sink : ObservedSink
  bound : n ≤ payload.size
  valid : frame.Valid
  pending : Nat → Mem → Prop

def Reader.untouched (r : Reader) (m : Mem) :=
  Agree r.frame.visible (fun p => UInt8.ofBitVec (m.read p.toBitVec)) r.frame.memory

def Reader.atRead (r : Reader) (rt : Runtime) (j : Nat) (a : Native) :=
  rt.domain a ∧ j ≤ r.n ∧ a.isa.rip = nextRead r.link.image ∧ a.isa.stopped = false ∧
    a.isa.regs.get .r15 = BitVec.ofNat 64 j ∧ r.untouched a.isa.mem ∧ r.pending j a.isa.mem

def Reader.update (r : Reader) (j count : Nat) (a : Native) :=
  Entry r.link.image.user.repeatBlock a ∧ a.isa.regs.get .rbx = 0 ∧
    a.isa.regs.get .r15 = BitVec.ofNat 64 j ∧ a.isa.regs.get .r13 = BitVec.ofNat 64 count ∧
    r.untouched a.isa.mem ∧ r.pending (j + count) a.isa.mem

/-- Input delivery determines the next positive chunk, including short
reads. Its bytes must be resident and the caller region must be the same.
Only the individual chunk, never the stream, is bounded by the write cap. -/
structure ReadChunk (r : Reader) (rt : Runtime) (j : Nat) (a : Native)
    (b : Batch) (inner : Runtime) : Prop where
  segment : rt.Segment inner
  image : b.link = r.link
  sink : b.sink = r.sink
  visible : b.frame.visible = r.frame.visible
  caller : r.untouched a.isa.mem
  positive : 0 < b.n
  bounded : b.n ≤ b.link.image.cap
  fits : j + b.n ≤ r.n
  bytes : b.payload.extract 0 b.n = r.payload.extract j (j + b.n)
  entry : Entry r.link.image.user.prepare a
  count : (a.isa.regs.get .rdx).toNat = b.n
  source : a.isa.regs.get .rsi = b.frame.input.toBitVec
  prologue : ∀ z, rt.domain z → InstalledRun r.link.image.user.prepare a [.tau] z →
    z.isa.rip = BitVec.ofNat 64 r.link.image.user.retry.entry →
    (z.isa.regs.get .rdx).toNat = b.n → z.isa.regs.get .rsi = b.frame.input.toBitVec →
    MustReach rt.step (b.loop inner 0) z
  links : LoopLinks inner b
  advance : ∀ z, inner.domain z → b.returned z → MustReach rt.step (r.update j b.n) z

structure ReadLinks (rt : Runtime) (r : Reader) : Prop where
  read : ∀ j, j < r.n → ∀ a, r.atRead rt j a →
    MustReach rt.step (fun s => ∃ b inner, ReadChunk r rt j s b inner) a
  prepare : rt.Covers r.link.image.user.prepare
  callee : canonical (BitVec.ofNat 64 r.link.image.user.retry.entry) = true
  repeatBlock : rt.Covers r.link.image.user.repeatBlock
  canonicalPC : canonical (nextRead r.link.image) = true
  eof : ∀ a, r.atRead rt r.n a → MustReach rt.step (Exiting r.link) a
  exit : ExitLinks rt r.link

/-- An ordered stream of observations of actual transfer states. At each
read the hardware count is the low word of the mathematical count. -/
def Reader.observes (r : Reader) (rt : Runtime) (out : Payload) (j : Nat)
    (acc : Payload) (a : Native) : Prop :=
  if _more : j < r.n then
    MustReach rt.step (fun k => ∃ count, ∃ _pos : 0 < count, ∃ bytes,
      Captured r.sink count k bytes ∧ MustReach rt.step (fun z =>
        r.atRead rt (j + count) z ∧ r.observes rt out (j + count) (acc ++ bytes) z) k) a
  else j = r.n ∧ acc = out ∧ MustReach rt.step (Retired r.link.image.os.target) a
termination_by r.n - j
decreasing_by omega

private theorem read_round {r : Reader} {rt : Runtime} (links : ReadLinks rt r)
    (j : Nat) (more : j < r.n) (a : Native) (init : r.atRead rt j a) :
    MustReach rt.step (fun k => ∃ count, 0 < count ∧
      Captured r.sink count k (r.sink.output (r.payload.extract j (j + count))) ∧
      MustReach rt.step (r.atRead rt (j + count)) k) a := by
  apply Runtime.bind init.1 (links.read j more a init)
  rintro s ds ⟨b, inner, chunk⟩
  have size : b.amount 0 = b.n := by simp [Batch.amount, Nat.min_eq_right chunk.bounded]
  obtain ⟨c, call, pcC, ptr, len, _⟩ := prepared_call r.link s chunk.entry links.callee
  apply Runtime.bind ds (onSite links.prepare call)
  rintro w dw eq
  subst w
  apply Runtime.bind dw (chunk.prologue c dw call pcC ((congrArg BitVec.toNat len).trans chunk.count)
    (ptr.trans chunk.source))
  intro x dx start
  have round := MustReach.of_step ((batch_round chunk.links 0 chunk.positive).run x start)
  apply Runtime.bind dx (embed chunk.segment start.1 round)
  rintro k dk ⟨localK, hit, cont⟩
  have capture := capture_part b 0 chunk.positive k hit
  rw [size, Nat.zero_add, chunk.bytes, chunk.sink] at capture
  refine .done ⟨b.n, chunk.positive, capture, ?_⟩
  rw [size, Nat.zero_add] at cont
  apply Runtime.bind dk (embed chunk.segment localK cont)
  rintro y dy ⟨localY, final⟩
  apply Runtime.bind dy (embed chunk.segment localY (loop_done chunk.links y final))
  rintro z dz ⟨localZ, returned⟩
  apply Runtime.bind dz (chunk.advance z localZ returned)
  rintro u du ⟨entry, zero, offset, count, frame, pending⟩
  obtain ⟨v, run, pc, live, mem, sum⟩ := repeat_read r.link u entry zero links.canonicalPC
  apply Runtime.bind du (onSite links.repeatBlock run)
  rintro w dw eq
  subst w
  rw [offset, count, ← BitVec.ofNat_add] at sum
  exact .done ⟨dw, chunk.fits, pc, live, sum, mem ▸ frame, mem ▸ pending⟩

/-- There is no representability condition on the full stream. All read
sizes can vary, and the last read need not fill the buffer. -/
theorem cross_layer_read_stream {rt : Runtime} {r : Reader} (links : ReadLinks rt r)
    (a : Native) (init : r.atRead rt 0 a) :
    r.observes rt (r.sink.output (r.payload.extract 0 r.n)) 0 #[] a ∧
    MustReach rt.step (fun z => r.atRead rt r.n z ∧
      MustReach rt.step (Retired r.link.image.os.target) z) a := by
  let out := fun j => r.sink.output (r.payload.extract 0 j)
  let done := fun z => r.atRead rt r.n z ∧ MustReach rt.step (Retired r.link.image.os.target) z
  suffices all : ∀ j z, r.atRead rt j z →
      r.observes rt (out r.n) j (out j) z ∧ MustReach rt.step done z by
    have empty : out 0 = #[] := by unfold out; rw [Array.extract_zero]; cases r.sink <;> rfl
    rw [← empty]
    exact all 0 a init
  intro j
  induction j using WellFounded.induction (InvImage.wf (remaining r.n) Nat.lt_wfRel.wf) with
  | _ j ih =>
    intro z hz
    rw [Reader.observes]
    split
    next more =>
      have step := read_round links j more z hz
      constructor
      · apply step.mono
        rintro k ⟨count, pos, capture, cont⟩
        refine ⟨count, pos, _, capture, ?_⟩
        have append : out j ++ r.sink.output (r.payload.extract j (j + count)) = out (j + count) := by
          unfold out
          cases r.sink <;> simp [ObservedSink.output, Array.extract_append_extract,
            Nat.max_eq_right (Nat.le_add_right j count)]
        rw [append]
        have dec : remaining r.n (j + count) < remaining r.n j := by unfold remaining; omega
        exact cont.mono fun x hx => ⟨hx, (ih _ dec x hx).1⟩
      · apply step.bind
        rintro k ⟨count, pos, _, cont⟩
        have dec : remaining r.n (j + count) < remaining r.n j := by unfold remaining; omega
        exact cont.bind fun x hx => (ih _ dec x hx).2
    next endOfInput =>
      have eq := Nat.le_antisymm hz.2.1 (Nat.le_of_not_lt endOfInput)
      subst j
      have exit := Runtime.bind hz.1 (links.eof z hz) (through_exit links.exit)
      exact ⟨⟨rfl, rfl, exit⟩, .done ⟨hz, exit⟩⟩

end Native
end Solver.Certificate.CrossLayerUnbounded
