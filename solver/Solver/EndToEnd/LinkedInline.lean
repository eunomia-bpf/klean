import Solver.Isa.Transfer
import Solver.Isa.LockedAtomic
import Solver.Machine.Memory.Lock
import Solver.Certificate.LinkedArray
import Solver.Isa.Refinement

/-! Segment-relative inline instructions at a checked ELF cutpoint.
The symbol is an offset from the segment base. RIP-relative encodings
recover that same offset using the address *after* the instruction. -/
namespace Solver.EndToEnd.LinkedInline
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedArray _root_.X86
open Klean.Isa.IsaDischarge

inductive Family where
  | mov (dst : GPR)
  | store (src : GPR)
  | inc
  | dec

structure Binding where
  keys : List EnvSpec.Asm.Key
  fn : Symbol
  obj : Symbol
  operand : String
  seg : Seg
  width : Size
  family : Family
  relative : Bool
  code : Slice

def suffix : Size → String
  | .b => "b" | .w => "w" | .d => "l" | .q => "q"

def Binding.accepts (x : Binding) (k : EnvSpec.Asm.Key) : Bool :=
  let s := k.site
  let ty := "i" ++ toString x.width.bits
  let arg := "ptr nonnull elementtype(" ++ ty ++ ") @" ++ x.operand
  let segment := match x.seg with | .fs => " %fs:" | .gs => " %gs:"
  let tail := suffix x.width ++ segment
  let cc := ["dirflag", "fpsr", "flags"]
  let rest := ",~{dirflag},~{fpsr},~{flags}"
  x.fn.name == k.function.toUTF8.data.toList &&
  "x86_64-".toList.isPrefixOf s.triple.toList && !s.callbr && s.successors.isEmpty &&
  (s.flags.isEmpty || s.flags == ["sideeffect"]) &&
  match x.family with
  | .mov dst =>
    let out := if x.width == .b then "=q" else "=r"
    dst != .rsp && s.signature == ty && s.result.isSome && s.clobbers == cc &&
    ((!x.relative && s.text == "mov" ++ tail ++ "${1:a}, $0" &&
      s.constraints == out ++ ",i" ++ rest && s.operands == ["ptr nonnull @" ++ x.operand]) ||
     (s.text == "mov" ++ tail ++ "$1, $0" && s.constraints == out ++ ",*m" ++ rest &&
      (s.operands == [arg] || (x.width == .q &&
        s.operands == ["ptr nonnull elementtype(ptr) @" ++ x.operand]))))
  | .store src =>
    src != .rsp && x.width == .q && s.result.isNone && s.signature == "void" &&
    s.text == "movq $1," ++ segment ++ "$0" && s.clobbers == cc &&
    s.constraints == "=*m,re" ++ rest &&
    match s.operands with
    | [dest, value] => dest == arg && "i64 %".toList.isPrefixOf value.toList && value.length > 5
    | _ => false
  | .inc | .dec =>
    let op := match x.family with | .inc => "inc" | _ => "dec"
    s.text == op ++ tail ++ "$0" && s.operands == [arg, arg] &&
    ((s.signature == "void" && s.result.isNone && s.clobbers == cc &&
      s.constraints == "=*m,*m" ++ rest) ||
     (s.signature == "i8" && s.result.isSome && s.flags == ["sideeffect"] &&
      s.clobbers == "memory" :: cc && s.constraints == "=*m,={@cce},*m,~{memory}" ++ rest))

def Binding.shape (x : Binding) : Bool :=
  !x.keys.isEmpty && x.keys.all x.accepts &&
  x.obj.name == x.operand.toUTF8.data.toList && x.obj.size == x.width.bytes

def Binding.ea (x : Binding) : Ea :=
  let next := BitVec.ofNat 64 x.code.pc + BitVec.ofNat 64 x.code.bytes.length
  let offset := BitVec.ofNat 64 x.obj.addr
  { seg := some x.seg, ripRel := x.relative, disp := if x.relative then offset - next else offset }

def Binding.op (x : Binding) : Instr :=
  let mem := Operand.mem x.ea
  let op := match x.family with
    | .mov dst => Op.mov x.width (.reg dst) mem
    | .store src => .mov x.width mem (.reg src)
    | .inc => .un .inc x.width mem
    | .dec => .un .dec x.width mem
  ⟨op, x.code.bytes.length⟩

def Binding.result (x : Binding) (c : Cpu) : Cpu :=
  let addr := c.segBase (some x.seg) + BitVec.ofNat 64 x.obj.addr
  let t := match x.family with
    | .mov dst => c.setReg x.width dst (c.readMem x.width addr)
    | .store src => c.writeMem x.width addr (c.getReg x.width src)
    | .inc => Rmw.inc.effect x.width addr c
    | .dec => Rmw.dec.effect x.width addr c
  t.advance x.code.bytes.length

/-- The resolved effect includes arithmetic flags (in particular ZF for
the equality output), the entire virtual memory and the next PC. -/
theorem effect (x : Binding) (c : Cpu) (rip : c.rip.toNat = x.code.pc)
    (live : c.stopped = false) :
    X86.step x.op c = x.result c ∧ (x.result c).stopped = false := by
  have addr (d : Cpu) : x.ea.addr d (c.rip + BitVec.ofNat 64 x.code.bytes.length) =
      d.segBase (some x.seg) + BitVec.ofNat 64 x.obj.addr := by
    rw [Ea.addr_eq_segBase_add]
    cases h : x.relative <;> simp [Binding.ea, Ea.offset, h, ← rip]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  cases h : x.family <;> refine ⟨?_, by simp only [Binding.result, h]; exact live⟩ <;>
    simp [Binding.op, h, X86.step, live, Cpu.readOperand, Cpu.writeOperand, addr, Operand.isMem,
      Binding.result, Rmw.effect, Cpu.advance, Cpu.setFlags, Cpu.setRip] <;>
    first | rfl | cases x.seg <;> simp [Cpu.segBase]

def inspect (f : File) (r : Mapping) (x : Binding) : Bool :=
  x.shape && x.fn.matches f true && x.obj.matches f false &&
  decide (x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len ∧
    x.code.pc + x.code.bytes.length ≤ 2^64) &&
  f.slice (r.off + (x.code.pc - r.base)) x.code.bytes.length == x.code.bytes &&
  decide (decode x.code.bytes = some (.user x.op))

/-- Any assignment inside a repeated family works: every PC proves the
effect for every key. A memory clobber is a compiler marker on the inline
side only. The byte machine retires silently. -/
def Closed (f : File) (img : Image) (x : Binding) : Prop :=
  parse f.bytes false = some img ∧ x.shape = true ∧
  x.fn.matches f true = true ∧ x.obj.matches f false = true ∧
  x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f ∈ img.segments ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len) ∧
  ∀ prior, let m := load img prior
    fetch m x.code.pc x.code.bytes.length = x.code.bytes ∧
    decode (fetch m x.code.pc x.code.bytes.length) = some (.user x.op) ∧
    ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      let u : State := (s.cpus i).arch
      s.memory = m → u.isa.rip.toNat = x.code.pc → u.isa.stopped = false →
      ∃ t, (machine p (fromBytes [x.code])).step s .tau t ∧
        ((t.cpus i).arch : State).isa.stopped = false ∧
        ∀ k ∈ x.keys, x.accepts k = true ∧
          Solver.Isa.x86Rule (p := p) k.site x.result i (s.cpus i)
            (Solver.Isa.marker k.site i) (t.cpus i)

theorem replay {f : File} {img : Image} {r : Mapping} {x : Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : inspect f r x = true) :
    Closed f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨shape, fn⟩, obj⟩, start, stop, lo, hi, _⟩, raw⟩, dec⟩ := ok
  refine ⟨parsed, shape, fn, obj, start, stop, ⟨r, valid, mem, lo, hi⟩, ?_⟩
  intro prior m
  have got := (fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans raw
  refine ⟨got, got.symm ▸ dec, ?_⟩
  intro p s i u store rip live
  obtain ⟨step, running⟩ := effect x u.isa rip live
  let t := replaceCpu s i { s.cpus i with arch := retire u (X86.step x.op u.isa) }
  refine ⟨t, ⟨i, .user x.op, ⟨x.code, by simp, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩, ?_, ?_⟩
  · rw [store, got, dec]
  · simpa [t, replaceCpu, retire, step] using running
  · intro k hk
    simp only [Binding.shape, Bool.and_eq_true, List.all_eq_true] at shape
    exact ⟨shape.1.1.2 k hk, live, rfl, by simp [t, replaceCpu, step, u]⟩

/-- Share the loader and repeated symbol reads within a batch. -/
theorem replayAll {f : File} {img : Image} {r : Mapping} {xs : List Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : xs.all (inspect f r) = true) :
    ∀ x ∈ xs, Closed f img x :=
  fun _ h => replay parsed valid mem (List.all_eq_true.mp ok _ h)

end Solver.EndToEnd.LinkedInline

/-! Locked immediate masks. The instruction machine uses virtual memory.
Relate its single changed byte to the same update in the physical byte
semantics given translation, coherence and a drained issuing CPU. -/
namespace Solver.EndToEnd.LinkedMask
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedArray _root_.X86
open Klean.Isa.IsaDischarge
open Solver.Machine hiding Mapping

structure Binding where
  keys : List EnvSpec.Asm.Key
  fn : Symbol
  code : Slice
  base : GPR
  index : Option GPR
  scale : Scale
  disp : Val
  setBits : Bool
  mask : Int

def Binding.ea (x : Binding) : Ea :=
  { base := some x.base, index := x.index, scale := x.scale, disp := x.disp, lock := true }

def Binding.imm (x : Binding) : Val := (BitVec.ofInt 8 x.mask).signExtend 64

def Binding.op (x : Binding) : Instr :=
  ⟨.bin (if x.setBits then .or else .and) .b (.mem x.ea) (.imm x.imm), x.code.bytes.length⟩

def Binding.accepts (x : Binding) (k : EnvSpec.Asm.Key) : Bool :=
  let s := k.site
  let cc := ["dirflag", "fpsr", "flags"]
  let clobbers := if x.setBits then "memory" :: cc else cc
  x.fn.name == k.function.toUTF8.data.toList && "x86_64-".toList.isPrefixOf s.triple.toList &&
  s.kind == .x86LockRmw && !s.callbr && s.successors.isEmpty &&
  s.signature == "void" && s.result.isNone && s.flags == ["sideeffect"] &&
  s.text == (if x.setBits then "lock orb ${1:b},$0" else "lock andb ${1:b},$0") &&
  s.clobbers == clobbers &&
  s.constraints == "=*m,iq,*m" ++ String.join (clobbers.map (",~{" ++ · ++ "}")) &&
  match s.operands with
  | [dst, v, input] =>
    input == dst && ("ptr elementtype(i8) %".toList.isPrefixOf dst.toList ||
      "ptr nonnull elementtype(i8) %".toList.isPrefixOf dst.toList) && v == "i32 " ++ toString x.mask
  | _ => false

def Binding.addr (x : Binding) (c : Cpu) :=
  x.ea.addr c (c.rip + BitVec.ofNat 64 x.code.bytes.length)

def Binding.update (x : Binding) (v : Val) :=
  let mask := Value.trunc .b x.imm
  if x.setBits then v ||| mask else v &&& mask

def Binding.result (x : Binding) (c : Cpu) :=
  (logicWrite c .b (x.addr c) (x.update (c.readMem .b (x.addr c)))).advance x.code.bytes.length

theorem effect (x : Binding) (c : Cpu) (live : c.stopped = false) :
    X86.step x.op c = x.result c ∧ (x.result c).stopped = false := by
  refine ⟨?_, live⟩
  cases h : x.setBits <;>
    simp [Binding.op, Binding.result, Binding.update, Binding.addr, Binding.ea, h, X86.step,
      live, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem, logicWrite,
      Cpu.advance, Cpu.setFlags, Cpu.undefBit, Ea.offset] <;> rfl

def Binding.byte (x : Binding) (old : UInt8) : UInt8 :=
  ⟨(Value.trunc .b (x.update (old.toBitVec.setWidth 64))).setWidth 8⟩

theorem footprint (x : Binding) (c : Cpu) :
    (x.result c).mem = c.mem.write (x.addr c)
      (x.byte ⟨c.mem.read (x.addr c)⟩).toBitVec := by
  have read : c.readMem .b (x.addr c) = (c.mem.read (x.addr c)).setWidth 64 := by
    simp [Cpu.readMem, Mem.readSize, Size.bytes, Mem.readN]
  unfold Binding.result
  rw [read]
  rfl

/-- A single physical transition admits both the LOCK and seq_cst labels.
The same CPU can fence on both sides without an intervening propagation. -/
def Atomic (x : Binding) (c : Cpu) : Prop :=
  ∀ (P : Platform) (s : Memory.State P .x86Tso) (i : CpuId) (translate : Val → PhysAddr),
    let pa := translate (x.addr c)
    let b := x.byte (s.memory pa)
    s.memory pa = ⟨c.mem.read (x.addr c)⟩ → Memory.Lock.buffer s i = [] →
    ∃ t : Memory.State P .x86Tso,
      Memory.Step P .x86Tso s (.vis (.atomicRMW i pa 1 (s.memory pa).toUInt64 b.toUInt64 .locked)) t ∧
      Memory.Step P .x86Tso s (.vis (.atomicRMW i pa 1 (s.memory pa).toUInt64 b.toUInt64 .seqCst)) t ∧
      Memory.fenceReady s.memorySys i .mfence ∧ Memory.fenceReady t.memorySys i .mfence ∧
      t.memory pa = b ∧ (x.result c).mem.read (x.addr c) = b.toBitVec ∧
      (∀ q, q ≠ pa → t.memory q = s.memory q) ∧
      (∀ q, q ≠ x.addr c → (x.result c).mem.read q = c.mem.read q)

theorem atomic (x : Binding) (c : Cpu) : Atomic x c := by
  intro P s i translate pa b same drained
  refine ⟨Memory.commit s i pa b,
    .rmw (o := .locked) s trivial trivial pa b drained,
    .rmw (o := .seqCst) s trivial trivial pa b drained,
    drained, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Memory.commit, Memory.fenceReady, Memory.Lock.buffer] using drained
  · simp [Memory.commit, Memory.put]
  · simp [footprint, b, same]
  · intro q ne
    simp [Memory.commit, Memory.put, ne]
  · intro q ne
    simp [footprint, ne]

def Binding.shape (x : Binding) : Bool :=
  !x.keys.isEmpty && x.keys.all x.accepts && decide (-2^31 ≤ x.mask ∧ x.mask < 2^31)

def inspect (f : File) (r : Mapping) (x : Binding) : Bool :=
  x.shape && x.fn.matches f true &&
  decide (x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len) &&
  f.slice (r.off + (x.code.pc - r.base)) x.code.bytes.length == x.code.bytes &&
  decide (decode x.code.bytes = some (.user x.op))

def Closed (f : File) (img : Image) (x : Binding) : Prop :=
  parse f.bytes false = some img ∧ x.shape = true ∧ x.fn.matches f true = true ∧
  x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
  ∀ prior, let m := load img prior
    fetch m x.code.pc x.code.bytes.length = x.code.bytes ∧
    decode (fetch m x.code.pc x.code.bytes.length) = some (.user x.op) ∧
    ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      let u : State := (s.cpus i).arch
      s.memory = m → u.isa.rip.toNat = x.code.pc → u.isa.stopped = false →
      Atomic x u.isa ∧ ∃ t, (machine p (fromBytes [x.code])).step s .tau t ∧
        ((t.cpus i).arch : State).isa.stopped = false ∧
        ∀ k ∈ x.keys, x.accepts k = true ∧
          Solver.Isa.x86Rule (p := p) k.site x.result i (s.cpus i)
            (Solver.Isa.marker k.site i) (t.cpus i)

theorem replay {f : File} {img : Image} {r : Mapping} {x : Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : inspect f r x = true) :
    Closed f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨shape, fn⟩, start, stop, lo, hi⟩, raw⟩, dec⟩ := ok
  refine ⟨parsed, shape, fn, start, stop, ?_⟩
  intro prior m
  have got := (fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans raw
  refine ⟨got, got.symm ▸ dec, ?_⟩
  intro p s i u store rip live
  obtain ⟨step, running⟩ := effect x u.isa live
  let t := replaceCpu s i { s.cpus i with arch := retire u (X86.step x.op u.isa) }
  refine ⟨atomic x _, t, ⟨i, .user x.op, ⟨x.code, by simp, rip.symm, ?_⟩,
    ⟨live, by simp⟩, rfl, rfl⟩, ?_, ?_⟩
  · rw [store, got, dec]
  · simpa [t, replaceCpu, retire, step] using running
  · intro k hk
    simp only [Binding.shape, Bool.and_eq_true, List.all_eq_true] at shape
    exact ⟨shape.1.2 k hk, live, rfl, by simp [t, replaceCpu, step, u]⟩

theorem replayAll {f : File} {img : Image} {r : Mapping} {xs : List Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : xs.all (inspect f r) = true) :
    ∀ x ∈ xs, Closed f img x :=
  fun _ h => replay parsed valid mem (List.all_eq_true.mp ok _ h)

/-- Conversely every physical LOCK byte transition requires a drain. An
MFENCE, a seq_cst RMW and another MFENCE have the same endpoints. -/
theorem locked_order {P : Platform} {s t : Memory.State P .x86Tso}
    {i : CpuId} {pa : PhysAddr} {old new : UInt64}
    (step : Memory.Step P .x86Tso s (.vis (.atomicRMW i pa 1 old new .locked)) t) :
    Memory.Lock.buffer s i = [] ∧ Memory.Lock.buffer t i = [] ∧
    Steps (Memory.semantics P .x86Tso) s
      [.vis (.fence i .mfence), .vis (.atomicRMW i pa 1 old new .seqCst),
       .vis (.fence i .mfence)] t := by
  cases step with
  | rmw _ _ _ _ b drain =>
    have after : Memory.Lock.buffer (Memory.commit s i pa b) i = [] := by
      simpa [Memory.Lock.buffer, Memory.commit] using drain
    exact ⟨drain, after, .step (Memory.Step.fence (o := .mfence) s trivial drain)
      (.step (Memory.Step.rmw (o := .seqCst) s trivial trivial pa b drain)
        (Steps.single (Memory.Step.fence (o := .mfence) _ trivial after)))⟩

end Solver.EndToEnd.LinkedMask

namespace Solver.EndToEnd.LinkedAtomic
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedArray _root_.X86
open Solver.Isa.LockedAtomic

structure Allocation where
  kind : Update
  width : Size
  ea : Ea

def Allocation.instr (a : Allocation) (len : Nat) : Instr :=
  ⟨a.kind.op a.width a.ea, len⟩

/-- Exact LOCK slices. Reuse the scalar decoder for the common ModRM,
SIB and displacement fields. 0F C1/B1 have the operand layout of 01.
0F BA /5 and /6 have the layout of 83 /5 and /6 with a bit index below
64, so the sign extension of the surrogate immediate is immaterial.
Only the original length contributes to RIP. -/
def parseLock (bs : List UInt8) : Option Allocation := do
  guard (bs.length ≤ 15)
  -- Memory XCHG is implicitly locked even without F0. Preserve the
  -- memory-first operand order so the address uses the incoming registers.
  if let some (.user ⟨.xchg sz (.mem e) (.reg r false), _⟩) := decode bs then
    guard (r != .rsp)
    return ⟨.xchg r, sz, { e with lock := true }⟩
  if let some (.user ⟨.bin k sz (.mem e) src, _⟩) := decode bs then
    guard e.lock
    let sub ← match k with
      | .add => some false
      | .sub => some true
      | _ => none
    return ⟨.arith sub src, sz, e⟩
  let 0xf0 :: h :: tail := bs | none
  let rex := h / 16 == 4
  let pre := if rex then [h] else []
  let body := if rex then tail else h :: tail
  match body with
  | 0xff :: _ =>
    let some (.user ⟨.un k sz (.mem e), _⟩) := decode (pre ++ body) | none
    let kind ← match k with
      | .inc => some Update.inc
      | .dec => some Update.dec
      | _ => none
    return ⟨kind, sz, { e with lock := true }⟩
  | 0x0f :: 0xba :: args =>
    let some (.user ⟨.bin k .q (.mem e) (.imm i), _⟩) := decode (pre ++ 0x83 :: args) | none
    guard (i.toNat < 64)
    let set ← match k with
      | .sub => some true
      | .xor => some false
      | _ => none
    return ⟨.bit set i, .q, { e with lock := true }⟩
  | 0x0f :: op :: args =>
    guard (op == 0xc1 || op == 0xb1)
    let some (.user ⟨.bin .add sz (.mem e) (.reg r false), _⟩) :=
      decode (pre ++ 0x01 :: args) | none
    guard (r != .rsp)
    return ⟨if op == 0xc1 then .xadd r else .cmpxchg r, sz, { e with lock := true }⟩
  | _ => none

private def pointer (dst ty : String) : Bool :=
  let arg := "elementtype(" ++ ty ++ ") %"
  ["ptr ", "ptr nonnull "].any fun p =>
    (p ++ arg).toList.isPrefixOf dst.toList && dst.length > p.length + arg.length

/-- Inputs in allocated registers denote their values at instruction entry.
No SSA value or order is inferred from a linked address. -/
def Allocation.accepts (a : Allocation) (s : EnvSpec.Asm.Site) : Bool :=
  let ty := "i" ++ toString a.width.bits
  let suffix := LinkedInline.suffix a.width
  let cc := ["dirflag", "fpsr", "flags"]
  let clobbers := match a.kind with
    | .xadd _ | .xchg _ => "memory" :: "cc" :: cc
    | .arith _ _ => if s.operands.isEmpty then "memory" :: "cc" :: cc else "memory" :: cc
    | _ => "memory" :: cc
  let form := fun (head : String) =>
    s.constraints == head ++ String.join (clobbers.map (",~{" ++ · ++ "}"))
  let returns := fun (t : String) => s.signature == t && s.result.isSome
  let void := s.signature == "void" && s.result.isNone
  "x86_64-".toList.isPrefixOf s.triple.toList && !s.callbr && s.successors.isEmpty &&
  s.flags == ["sideeffect"] && s.clobbers == clobbers &&
  (a.width == .d || a.width == .q) && a.ea.base.isSome && !a.ea.ripRel && a.ea.seg.isNone &&
  match a.kind, s.operands with
  | .inc, [dst, src] | .dec, [dst, src] =>
    let op := match a.kind with | .inc => "inc" | _ => "dec"
    s.kind == .x86LockRmw && s.text == "lock " ++ op ++ suffix ++ " $0" &&
    pointer dst ty && src == dst &&
    ((void && form "=*m,*m") || (returns "i8" && form "=*m,={@cce},*m"))
  | .xchg _, [dst, v, src] =>
    let arg := if a.width == .q && s.signature == "ptr" then "ptr" else ty
    s.kind == .unknown && returns arg && form "=r,=*m,0,*m" &&
    s.text == (if a.width == .q then "xchgq ${0:q}, $1" else "xchgl $0, $1") &&
    pointer dst arg && src == dst && (arg ++ " ").toList.isPrefixOf v.toList
  | .arith false (.imm v), [] =>
    a.width == .d && s.kind == .x86LockRmw && void && v == 0 &&
    s.text == "lock addl $$0,-4(%rsp)" &&
    s.constraints == "~{memory},~{cc},~{dirflag},~{fpsr},~{flags}" &&
    decide (a.ea = { base := some .rsp, disp := -4, lock := true })
  | .arith sub rhs, [dst, v, src] =>
    let op := "lock " ++ (if sub then "sub" else "add") ++ suffix
    let cond := if sub then "={@cce}" else "={@ccs}"
    let mode := if a.width == .q || returns "i8" then "er" else "ir"
    s.kind == .x86LockRmw && pointer dst ty && src == dst &&
    ((void && form ("=*m," ++ mode ++ ",*m") && s.text == op ++ " $1, $0") ||
     (returns "i8" && form ("=*m," ++ cond ++ "," ++ mode ++ ",*m") && s.text == op ++ " $2, $0")) &&
    match rhs with
    | .reg r false => r != .rsp && (ty ++ " %").toList.isPrefixOf v.toList
    | .imm i => v == ty ++ " " ++ toString i.toInt
    | _ => false
  | .xadd _, [dst, v, src] =>
    s.kind == .x86LockXadd && returns ty && form "=r,=*m,0,*m" &&
    s.text == (if a.width == .q then "lock xaddq ${0:q}, $1" else "lock xaddl $0, $1") &&
    pointer dst ty && src == dst && (ty ++ " ").toList.isPrefixOf v.toList
  | .cmpxchg _, [dst, v, t, u] =>
    let arg := if a.width == .q && "ptr ".toList.isPrefixOf v.toList then "ptr" else ty
    s.kind == .x86LockCmpxchg && pointer dst ty && (arg ++ " ").toList.isPrefixOf v.toList &&
    ((s.text == "lock cmpxchg" ++ suffix ++ " $3, $1" &&
      form "={@ccz},=*m,={ax},r,*m,2" && returns ("{ i8, " ++ arg ++ " }") &&
      t == dst && (arg ++ " ").toList.isPrefixOf u.toList) ||
     (s.text == "lock cmpxchg" ++ suffix ++ " $2, $1" && form "={ax},=*m,r,0,*m" &&
      returns arg && u == dst && (arg ++ " ").toList.isPrefixOf t.toList))
  | .bit set i, [dst, v, src] =>
    a.width == .q && s.kind == .x86LockRmw && returns "i8" &&
    form "=*m,={@ccc},Ir,*m" && pointer dst ty && src == dst &&
    s.text == (if set then "lock  btsq  $2, $0" else "lock  btrq  $2, $0") &&
    v == "i64 " ++ toString i.toNat
  | _, _ => false

structure Binding where
  keys : List EnvSpec.Asm.Key
  fn : Symbol
  code : Slice

def Binding.matches (x : Binding) (a : Allocation) : Bool :=
  supported (a.kind.op a.width a.ea) && !x.keys.isEmpty && x.keys.all fun k =>
    x.fn.name == k.function.toUTF8.data.toList && a.accepts k.site

def inspect (f : File) (r : Mapping) (x : Binding) : Bool :=
  x.fn.matches f true &&
  decide (x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len ∧
    x.code.pc + x.code.bytes.length ≤ 2^64) &&
  f.slice (r.off + (x.code.pc - r.base)) x.code.bytes.length == x.code.bytes &&
  (parseLock x.code.bytes).any x.matches

def fromLock (code : Slice) : Select := fun m pc op =>
  code.pc = pc ∧ ∃ a, parseLock (fetch m pc code.bytes.length) = some a ∧
    op = .user (a.instr code.bytes.length)

def Closed (f : File) (img : Image) (x : Binding) : Prop :=
  parse f.bytes false = some img ∧ x.fn.matches f true = true ∧
  x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
  ∃ a : Allocation, x.matches a = true ∧ Receipt (a.instr x.code.bytes.length) ∧
    ∀ prior, let m := load img prior
      fetch m x.code.pc x.code.bytes.length = x.code.bytes ∧
      parseLock (fetch m x.code.pc x.code.bytes.length) = some a ∧
      ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
        let u : State := (s.cpus i).arch
        s.memory = m → u.isa.rip.toNat = x.code.pc → u.isa.stopped = false →
        ∃ t, (machine p (fromLock x.code)).step s .tau t ∧
          ((t.cpus i).arch : State).isa.stopped = false ∧
          ∀ k ∈ x.keys, a.accepts k.site = true ∧
            Solver.Isa.x86Rule (p := p) k.site (a.kind.result a.width a.ea x.code.bytes.length)
              i (s.cpus i) (Solver.Isa.marker k.site i) (t.cpus i)

theorem replay {f : File} {img : Image} {r : Mapping} {x : Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : inspect f r x = true) :
    Closed f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨fn, start, stop, lo, hi, _⟩, raw⟩, accepted⟩ := ok
  cases eq : parseLock x.code.bytes with
  | none => simp [eq] at accepted
  | some a =>
    have shape : x.matches a = true := by simpa [eq] using accepted
    refine ⟨parsed, fn, start, stop, a, shape, ?_, ?_⟩
    · exact receipt _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1
    simp only [Binding.matches, Bool.and_eq_true, List.all_eq_true] at shape
    intro prior m
    have got := (fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans raw
    refine ⟨got, got.symm ▸ eq, ?_⟩
    intro p s i u store rip live
    let op := a.instr x.code.bytes.length
    obtain ⟨step, running⟩ := a.kind.effect a.width a.ea x.code.bytes.length u.isa shape.1.1 live
    let t := replaceCpu s i { s.cpus i with arch := retire u (X86.step op u.isa) }
    refine ⟨t, ⟨i, .user op, ⟨rip.symm, a, ?_, rfl⟩, ⟨live, by simp⟩, rfl, rfl⟩, ?_, ?_⟩
    · change parseLock (fetch s.memory u.isa.rip.toNat _) = _
      rw [store, rip, got, eq]
    · simpa [t, replaceCpu, retire, op, Allocation.instr, step] using running
    · intro k hk
      exact ⟨(shape.2 k hk).2, live, rfl, by simp [t, replaceCpu, op, Allocation.instr, step, u]⟩

theorem replayAll {f : File} {img : Image} {r : Mapping} {xs : List Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : xs.all (inspect f r) = true) :
    ∀ x ∈ xs, Closed f img x :=
  fun _ h => replay parsed valid mem (List.all_eq_true.mp ok _ h)

end Solver.EndToEnd.LinkedAtomic

/-! A direct near call closes only the transfer to the symbol entry.
The return address is data on the new stack, not a proven return edge. -/
namespace Solver.EndToEnd.LinkedCall
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedArray _root_.X86

structure Binding where
  keys : List EnvSpec.Asm.Key
  fn : Symbol
  code : Slice
  callee : Symbol
  target : String

def Binding.op (x : Binding) : Instr :=
  ⟨.call (.rel (BitVec.ofNat 64 x.callee.addr - (BitVec.ofNat 64 x.code.pc + 5))), 5⟩

def Binding.accepts (x : Binding) (k : EnvSpec.Asm.Key) : Bool :=
  let s := k.site
  x.fn.name == k.function.toUTF8.data.toList &&
  "x86_64-".toList.isPrefixOf s.triple.toList && !s.callbr && s.successors.isEmpty &&
  s.kind == .unknown && s.flags == ["sideeffect"] && s.signature == "i64" &&
  s.result.isSome && s.text == "call " ++ x.target &&
  s.constraints == "={rsp},{rsp},~{dirflag},~{fpsr},~{flags}" &&
  s.clobbers == ["dirflag", "fpsr", "flags"] &&
  match s.operands with
  | [v] => "i64 %".toList.isPrefixOf v.toList && v.length > 5
  | _ => false

def Binding.shape (x : Binding) : Bool :=
  !x.keys.isEmpty && x.keys.all x.accepts && !x.target.isEmpty &&
    x.callee.name == x.target.toUTF8.data.toList && canonical (BitVec.ofNat 64 x.callee.addr)

def Binding.result (x : Binding) (s : Cpu) : Cpu :=
  { s with
    rip := BitVec.ofNat 64 x.callee.addr
    regs := s.regs.set .rsp (s.regs.get .rsp - 8)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (s.rip + 5) }

theorem effect (x : Binding) (c : Cpu) (rip : c.rip.toNat = x.code.pc)
    (live : c.stopped = false) (canon : canonical (BitVec.ofNat 64 x.callee.addr) = true) :
    X86.step x.op c = x.result c ∧ (x.result c).stopped = false := by
  refine ⟨?_, live⟩
  unfold Binding.op
  rw [Klean.Isa.Transfer.directCall _ _ (by simpa [Cpu.stopped] using live)]
  have pc : BitVec.ofNat 64 x.code.pc = c.rip := by simp [← rip]
  simp only [pc, BitVec.add_comm (c.rip + 5), BitVec.sub_add_cancel, canon, ite_true, Binding.result]

def inspect (f : File) (r : Mapping) (x : Binding) : Bool :=
  x.shape && x.fn.matches f true && x.callee.matches f true &&
  decide (x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len ∧
    x.code.pc + x.code.bytes.length ≤ 2^64) &&
  f.slice (r.off + (x.code.pc - r.base)) x.code.bytes.length == x.code.bytes &&
  decide (decode x.code.bytes = some (.user x.op))

/-- Any assignment inside a repeated family works: every PC proves the
effect for every key. A memory clobber is a compiler marker on the inline
side only. The byte machine retires silently. -/
def Closed (f : File) (img : Image) (x : Binding) : Prop :=
  parse f.bytes false = some img ∧ x.shape = true ∧
  x.fn.matches f true = true ∧ x.callee.matches f true = true ∧
  x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f ∈ img.segments ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len) ∧
  ∀ prior, let m := load img prior
    fetch m x.code.pc x.code.bytes.length = x.code.bytes ∧
    decode (fetch m x.code.pc x.code.bytes.length) = some (.user x.op) ∧
    ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      let u : State := (s.cpus i).arch
      s.memory = m → u.isa.rip.toNat = x.code.pc → u.isa.stopped = false →
      ∃ t, (machine p (fromBytes [x.code])).step s .tau t ∧
        ((t.cpus i).arch : State).isa.stopped = false ∧
        ∀ k ∈ x.keys, x.accepts k = true ∧
          Solver.Isa.x86Rule (p := p) k.site x.result i (s.cpus i)
            (Solver.Isa.marker k.site i) (t.cpus i)

theorem replay {f : File} {img : Image} {r : Mapping} {x : Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : inspect f r x = true) :
    Closed f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨shape, fn⟩, obj⟩, start, stop, lo, hi, _⟩, raw⟩, dec⟩ := ok
  refine ⟨parsed, shape, fn, obj, start, stop, ⟨r, valid, mem, lo, hi⟩, ?_⟩
  intro prior m
  have got := (fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans raw
  refine ⟨got, got.symm ▸ dec, ?_⟩
  intro p s i u store rip live
  obtain ⟨step, running⟩ := effect x u.isa rip live (Bool.and_eq_true_iff.mp shape).2
  let t := replaceCpu s i { s.cpus i with arch := retire u (X86.step x.op u.isa) }
  refine ⟨t, ⟨i, .user x.op, ⟨x.code, by simp, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩, ?_, ?_⟩
  · rw [store, got, dec]
  · simpa [t, replaceCpu, retire, step] using running
  · intro k hk
    simp only [Binding.shape, Bool.and_eq_true, List.all_eq_true] at shape
    exact ⟨shape.1.1.1.2 k hk, live, rfl, by simp [t, replaceCpu, step, u]⟩

/-- Share the loader and repeated symbol reads within a batch. -/
theorem replayAll {f : File} {img : Image} {r : Mapping} {xs : List Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : xs.all (inspect f r) = true) :
    ∀ x ∈ xs, Closed f img x :=
  fun _ h => replay parsed valid mem (List.all_eq_true.mp ok _ h)

end Solver.EndToEnd.LinkedCall

/-! Register-indexed bit strings and fixed encodings. A fault is a stopped
ISA result at the original PC, never a successful fallthrough. -/
namespace Solver.EndToEnd.LinkedSpecial
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedArray _root_.X86
open Solver.Isa.LockedAtomic

inductive Action where
  | update (set : Bool) (ea : Ea) (index : GPR)
  | relax
  | fault
  deriving DecidableEq

/-- AB/B3 share the ModRM and SIB layout of register BT (A3). Require
REX.W and an actual memory base. Only F0 supplies the lock bit. -/
def parseAction (bs : List UInt8) : Option Action := do
  if bs == [0xf3, 0x90] then return .relax
  if bs == [0x0f, 0x0b] then return .fault
  guard (bs.length ≤ 15)
  let locked := bs.head? == some 0xf0
  let rex :: 0x0f :: op :: args := (if locked then bs.tail else bs) | none
  guard (rex / 8 == 9 && (op == 0xab || op == 0xb3))
  let some (.user ⟨.bit .bt .q (.mem e) (.reg r false), _⟩) :=
    decode (rex :: 0x0f :: 0xa3 :: args) | none
  guard (r != .rsp && e.base.isSome && !e.ripRel && e.seg.isNone)
  return .update (op == 0xab) { e with lock := locked } r

def Action.instr (a : Action) (len : Nat) : Instr :=
  match a with
  | .update set e r => ⟨.bit (if set then .bts else .btr) .q (.mem e) (.reg r), len⟩
  | .relax => ⟨.hintop .pause, 2⟩
  | .fault => ⟨.ud2, 2⟩

def Action.result (a : Action) (len : Nat) (s : Cpu) : Cpu :=
  match a with
  | .update set e r => bitResult set e r len s
  | .relax => s.advance 2
  | .fault => s.halt (.byDesign "ud2: #UD is the instruction's meaning")

theorem Action.effect (a : Action) (len : Nat) (s : Cpu) (live : s.stopped = false) :
    step (a.instr len) s = a.result len s := by
  cases a with
  | update set e r => exact bit_effect set e r len s live
  | relax => simp [instr, result, step, live, Cpu.advance, Cpu.setRip]
  | fault => exact Klean.Isa.Transfer.trap s (by simpa [Cpu.stopped] using live)

def Action.accepts (a : Action) (s : EnvSpec.Asm.Site) : Bool :=
  let cc := ["dirflag", "fpsr", "flags"]
  let tail := "~{dirflag},~{fpsr},~{flags}"
  "x86_64-".toList.isPrefixOf s.triple.toList && !s.callbr && s.successors.isEmpty &&
  s.flags == ["sideeffect"] && s.signature == "void" && s.result.isNone &&
  match a, s.operands with
  | .relax, [] => s.kind == .unknown && s.text == "pause" &&
    s.constraints == "~{memory}," ++ tail && s.clobbers == "memory" :: cc
  | .fault, [] => s.kind == .unknown && s.text == " ud2 " &&
    s.constraints == tail && s.clobbers == cc
  | .update set e _, [dst, idx] =>
    s.kind == (if e.lock then .x86LockRmw else .unknown) &&
    s.text == (if e.lock then "lock  " else " ") ++ (if set then "bts" else "btr") ++ "q  $1,$0" &&
    s.constraints == "*m,Ir,~{memory}," ++ tail && s.clobbers == "memory" :: cc &&
    ["ptr elementtype(i64) %", "ptr nonnull elementtype(i64) %"].any (fun p =>
      p.toList.isPrefixOf dst.toList && dst.length > p.length) &&
    "i64 %".toList.isPrefixOf idx.toList && idx.length > 5
  | _, _ => false

abbrev Binding := LinkedAtomic.Binding

def accepts (x : Binding) (a : Action) : Bool :=
  !x.keys.isEmpty && x.keys.all fun k =>
    x.fn.name == k.function.toUTF8.data.toList && a.accepts k.site

def inspect (f : File) (r : Mapping) (x : Binding) : Bool :=
  x.fn.matches f true &&
  decide (x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len ∧
    x.code.pc + x.code.bytes.length ≤ 2^64) &&
  f.slice (r.off + (x.code.pc - r.base)) x.code.bytes.length == x.code.bytes &&
  (parseAction x.code.bytes).any (accepts x)

def fromAction (code : Slice) : Select := fun m pc op =>
  code.pc = pc ∧ ∃ a, parseAction (fetch m pc code.bytes.length) = some a ∧
    op = .user (a.instr code.bytes.length)

def Closed (f : File) (img : Image) (x : Binding) : Prop :=
  parse f.bytes false = some img ∧ x.fn.matches f true = true ∧
  x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
  ∃ a : Action, accepts x a = true ∧
    (supported (a.instr x.code.bytes.length).op = true → Receipt (a.instr x.code.bytes.length)) ∧
    ∀ prior, let m := load img prior
      fetch m x.code.pc x.code.bytes.length = x.code.bytes ∧
      parseAction (fetch m x.code.pc x.code.bytes.length) = some a ∧
      ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
        let u : State := (s.cpus i).arch
        s.memory = m → u.isa.rip.toNat = x.code.pc → u.isa.stopped = false →
        ∃ t, (machine p (fromAction x.code)).step s .tau t ∧
          ∀ k ∈ x.keys, a.accepts k.site = true ∧
            Solver.Isa.x86Rule (p := p) k.site (a.result x.code.bytes.length)
              i (s.cpus i) (Solver.Isa.marker k.site i) (t.cpus i)

theorem replay {f : File} {img : Image} {r : Mapping} {x : Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : inspect f r x = true) :
    Closed f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨fn, start, stop, lo, hi, _⟩, raw⟩, accepted⟩ := ok
  cases eq : parseAction x.code.bytes with
  | none => simp [eq] at accepted
  | some a =>
    have shape : accepts x a = true := by simpa [eq] using accepted
    refine ⟨parsed, fn, start, stop, a, shape, receipt _, ?_⟩
    simp only [accepts, Bool.and_eq_true, List.all_eq_true] at shape
    intro prior m
    have got := (fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans raw
    refine ⟨got, got.symm ▸ eq, ?_⟩
    intro p s i u store rip live
    let op := a.instr x.code.bytes.length
    let t := replaceCpu s i { s.cpus i with arch := retire u (X86.step op u.isa) }
    refine ⟨t, ⟨i, .user op, ⟨rip.symm, a, ?_, rfl⟩, ⟨live, by simp⟩, rfl, rfl⟩, ?_⟩
    · change parseAction (fetch s.memory u.isa.rip.toNat _) = _
      rw [store, rip, got, eq]
    · intro k hk
      have effect := a.effect x.code.bytes.length u.isa live
      exact ⟨(shape.2 k hk).2, live, rfl, by simp [t, replaceCpu, op, effect, u]⟩

theorem replayAll {f : File} {img : Image} {r : Mapping} {xs : List Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : xs.all (inspect f r) = true) :
    ∀ x ∈ xs, Closed f img x :=
  fun _ h => replay parsed valid mem (List.all_eq_true.mp ok _ h)

end Solver.EndToEnd.LinkedSpecial
