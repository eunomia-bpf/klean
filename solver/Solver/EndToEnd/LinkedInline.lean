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
    | .inc => .un .inc x.width mem
    | .dec => .un .dec x.width mem
  ⟨op, x.code.bytes.length⟩

def Binding.result (x : Binding) (c : Cpu) : Cpu :=
  let addr := c.segBase (some x.seg) + BitVec.ofNat 64 x.obj.addr
  let t := match x.family with
    | .mov dst => c.setReg x.width dst (c.readMem x.width addr)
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
