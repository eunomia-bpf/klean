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
  s.triple.startsWith "x86_64-" && !s.callbr && s.successors.isEmpty &&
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
    | [dest, value] => dest == arg && value.startsWith "i64 %" && value.length > 5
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

def Binding.imm (x : Binding) : Val := (BitVec.ofInt 8 x.mask).setWidth 64

def Binding.op (x : Binding) : Instr :=
  ⟨.bin (if x.setBits then .or else .and) .b (.mem x.ea) (.imm x.imm), x.code.bytes.length⟩

def Binding.accepts (x : Binding) (k : EnvSpec.Asm.Key) : Bool :=
  let s := k.site
  let cc := ["dirflag", "fpsr", "flags"]
  let clobbers := if x.setBits then "memory" :: cc else cc
  x.fn.name == k.function.toUTF8.data.toList && s.triple.startsWith "x86_64-" &&
  s.kind == .x86LockRmw && !s.callbr && s.successors.isEmpty &&
  s.signature == "void" && s.result.isNone && s.flags == ["sideeffect"] &&
  s.text == (if x.setBits then "lock orb ${1:b},$0" else "lock andb ${1:b},$0") &&
  s.clobbers == clobbers &&
  s.constraints == "=*m,iq,*m" ++ String.join (clobbers.map (",~{" ++ · ++ "}")) &&
  match s.operands with
  | [dst, v, input] =>
    input == dst && (dst.startsWith "ptr elementtype(i8) %" ||
      dst.startsWith "ptr nonnull elementtype(i8) %") && v == "i32 " ++ toString x.mask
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
