import Solver.Certificate.LinkedArray
import Solver.Isa.Refinement

/-! A symbolic displacement in an extracted segment load, resolved in the
same ELF file as the containing function and the instruction fetch. -/
namespace Solver.EndToEnd.LinkedInline
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedArray _root_.X86

structure Load where
  key : EnvSpec.Asm.Key
  fn : Symbol
  obj : Symbol
  operand : String
  seg : Seg
  dst : GPR
  code : Slice

def Load.shape (x : Load) : Bool :=
  let s := x.key.site
  let spelling := match x.seg with
    | .fs => "movq %fs:"
    | .gs => "movq %gs:"
  s.text == spelling ++ "${1:a}, $0" &&
  s.triple.startsWith "x86_64-" && s.signature == "i64" && s.result.isSome &&
  !s.callbr && s.successors.isEmpty && s.flags.isEmpty &&
  s.constraints == "=r,i,~{dirflag},~{fpsr},~{flags}" &&
  s.clobbers == ["dirflag", "fpsr", "flags"] &&
  s.operands == ["ptr nonnull @" ++ x.operand] &&
  x.obj.name == x.operand.toUTF8.data.toList && x.obj.size == 8 &&
  x.fn.name == x.key.function.toUTF8.data.toList

def Load.op (x : Load) : Instr :=
  ⟨.mov .q (.reg x.dst) (.mem { seg := some x.seg, disp := BitVec.ofNat 64 x.obj.addr }),
    x.code.bytes.length⟩

def Load.result (x : Load) (c : Cpu) : Cpu :=
  let addr := c.segBase (some x.seg) + BitVec.ofNat 64 x.obj.addr
  (c.setReg .q x.dst (c.readMem .q addr)).advance x.code.bytes.length

def inspect (f : File) (r : Mapping) (x : Load) : Bool :=
  x.shape && x.fn.matches f true && x.obj.matches f false &&
  decide (x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len ∧
    x.code.pc + x.code.bytes.length ≤ 2^64) &&
  f.slice (r.off + (x.code.pc - r.base)) x.code.bytes.length == x.code.bytes &&
  decide (decode x.code.bytes = some (.user x.op)) &&
  !x.key.site.clobbers.contains "memory"

/-- At instruction entry, on every loaded image and every live issuer,
the byte machine takes the exact step required by the inline CPU rule. -/
def Closed (f : File) (img : Image) (x : Load) : Prop :=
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
        Solver.Isa.x86Rule (p := p) x.key.site x.result i (s.cpus i) .tau (t.cpus i) ∧
        ((t.cpus i).arch : State).isa.stopped = false

theorem replay {f : File} {img : Image} {r : Mapping} {x : Load}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : inspect f r x = true) :
    Closed f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨shape, fn⟩, obj⟩, start, stop, lo, hi, _⟩, raw⟩, dec⟩, marker⟩ := ok
  refine ⟨parsed, shape, fn, obj, start, stop, ⟨r, valid, mem, lo, hi⟩, ?_⟩
  intro prior m
  have got := (fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans raw
  refine ⟨got, got.symm ▸ dec, ?_⟩
  intro p s i u store rip live
  let t := replaceCpu s i { s.cpus i with arch := retire u (X86.step x.op u.isa) }
  refine ⟨t, ⟨i, .user x.op, ⟨x.code, by simp, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩, ?_⟩
  · rw [store, got, dec]
  · simp at marker
    apply Solver.Isa.x86_effect (op := x.op) (f := x.result) x.key.site
      (Klean.Isa.IsaDischarge.segmentRead x.seg .q (BitVec.ofNat 64 x.obj.addr) x.dst x.code.bytes.length) i
    exact ⟨live, by simp [Solver.Isa.marker, marker], by simp [t, replaceCpu, u]⟩

end Solver.EndToEnd.LinkedInline
