import Solver.Isa.JitRefinement
import Solver.Machine.Arch.Segment

/-! Segment selector reads and FS/GS base transfers. Only register forms
and successful retirement are covered. Feature policy, faults, selector
updates, physical coherence and linked register allocation remain external. -/
namespace Solver.Isa.Segment
open Solver.Core Solver.Machine.Arch.X86.Segment X86 EnvSpec

abbrev Bytes := List (BitVec 8)

private def reg (rex m : BitVec 8) : GPR :=
  GPR.ofIndex ⟨(rex.toNat % 2) * 8 + m.toNat % 8, by omega⟩

private def selector (rex m : BitVec 8) : Option Code := do
  let s ← match m.toNat / 8 % 8 with
    | 0 => some Selector.es | 1 => some .cs | 2 => some .ss
    | 3 => some .ds | 4 => some .fs | 5 => some .gs | _ => none
  return ⟨.selector s, reg rex m⟩

private def transfer (rex m : BitVec 8) : Code :=
  let s := if m[3] then Seg.gs else .fs
  ⟨if m[4] then .write s rex[3] else .read s rex[3], reg rex m⟩

private def parse (bs : Bytes) : Option Code :=
  match bs with
    | [0x8c, m] => selector 0 m
    | [r, 0x8c, m] => selector r m
    | [0xf3, 0x0f, 0xae, m] => some (transfer 0 m)
    | [0xf3, r, 0x0f, 0xae, m] => some (transfer r m)
    | _ => none

/-- Require the complete canonical encoding. This rejects memory forms,
reserved extension fields, redundant prefixes and trailing bytes. -/
def decode (bs : Bytes) : Option Code := do
  let k ← parse bs
  guard (k.bytes = bs)
  return k

theorem exact_bytes {bs : Bytes} {k : Code} (ok : decode bs = some k) : k.bytes = bs := by
  simp [decode, Option.bind_eq_some_iff, guard] at ok
  grind

theorem roundtrip (k : Code) : decode k.bytes = some k := by
  obtain ⟨op, r⟩ := k
  cases op with
  | selector s => cases s <;> cases r <;> decide +kernel
  | read s w | write s w => cases s <;> cases w <;> cases r <;> decide +kernel

variable {p : Platform}

def entry (cfg : Features) (site : Asm.Site) (k : Code) : Dispatch.Entry (platform p) where
  actual i c l d := k.allowed cfg c.arch ∧ l = marker site i ∧ d = { c with arch := k.finish c.arch }
  effect i c l d := k.allowed cfg c.arch ∧ l = marker site i ∧
    Result k c.arch d.arch ∧ d.control = c.control ∧ d.tlb = c.tlb ∧ d.pending = c.pending
  sound := by
    rintro i c l _ ⟨ok, label, rfl⟩
    exact ⟨ok, label, k.result _, rfl, rfl, rfl⟩

def Effect (k : Code) (bs : Bytes) : Prop :=
  decode bs = some k ∧ ∀ {P : Platform} (cfg : Features) (site : Asm.Site)
    (i : CpuId) (s : MachineState (platform P)),
    k.allowed cfg (s.cpus i).arch →
    ∃ t, (CpuRule.machine (entry cfg site k).actual).step s (marker site i) t ∧
      Result k (s.cpus i).arch (t.cpus i).arch ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb ∧
      t.memory = s.memory ∧ ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem effect (k : Code) {bs : Bytes} (enc : decode bs = some k) : Effect k bs := by
  refine ⟨enc, ?_⟩
  intro P cfg site i s ok
  refine ⟨_, ⟨i, _, ⟨ok, rfl, rfl⟩, rfl⟩, ?_⟩
  simp only [replaceCpu, ite_true]
  exact ⟨k.result _, trivial, trivial, trivial, fun j hj => by simp [hj]⟩

open Jit.Image

abbrev Key := XKey

def layout (p : Platform) : Layout (platform p) Key Val where
  pc a := a.cpu.isa.rip
  read a
    | .inl r => a.cpu.isa.regs.get r
    | .inr x => (a.cpu.isa.mem.read x).setWidth 64

structure Binding where
  site : Asm.Site
  bytes : Bytes

abbrev Program := Val → Option Binding

def row (cfg : Features) (pc : Val) (site : Asm.Site) (k : Code) :
    Row (platform p) Key Val where
  entry := entry cfg site k
  requires := byteRange pc k.bytes
  writes _ key := ∃ r, key = .inl r ∧ k.destination = some r

def table (p : Platform) (cfg : Features) (prog : Program) : Table (platform p) Key Val :=
  fun pc => do
    let b ← prog pc
    let k ← decode b.bytes
    return row cfg pc b.site k

/-- A missing or malformed row has no instruction at this address. -/
theorem domain (cfg : Features) (prog : Program) (pc : Val) :
    (table p cfg prog pc ≠ none) ↔
      ∃ b k, prog pc = some b ∧ decode b.bytes = some k := by
  simp [table]

/-- A live, permitted instruction at a bound PC can actually retire.
The full image invariant supplies the fetch evidence for this row. -/
theorem issue (cfg : Features) (prog : Program) (im : Image Key Val)
    (ok : Valid (layout p) im (table p cfg prog))
    (s : MachineState (platform p)) (i : CpuId) (start : Holds (layout p) im s)
    (b : Binding) (k : Code) (atPC : prog ((s.cpus i).arch : Context).cpu.isa.rip = some b)
    (decoded : decode b.bytes = some k) (allowed : k.allowed cfg (s.cpus i).arch) :
    ∃ t, (CpuRule.machine (issued (layout p) (table p cfg prog))).step s (marker b.site i) t ∧
      (CpuRule.machine (fetched (layout p) (table p cfg prog))).step s (marker b.site i) t ∧
      (t.cpus i).arch = k.finish (s.cpus i).arch ∧ Holds (layout p) im t := by
  let pc := ((s.cpus i).arch : Context).cpu.isa.rip
  let d := { s.cpus i with arch := k.finish (s.cpus i).arch }
  have step : (CpuRule.machine (issued (layout p) (table p cfg prog))).step s
      (marker b.site i) (replaceCpu s i d) := by
    refine ⟨i, d, ⟨row cfg pc b.site k, ?_, allowed, rfl, rfl⟩, rfl⟩
    simp [layout, table, atPC, decoded, pc]
  obtain ⟨fetch, done⟩ := preserve _ _ _ ok start step
  exact ⟨_, step, fetch, by simp only [replaceCpu, ite_true]; rfl, done⟩

/-- Declarations need only cover the byte image and keep protected
registers out of the destination set. All byte locations are framed. -/
theorem valid (cfg : Features) (prog : Program) (im : Image Key Val)
    (covered : ∀ pc b, prog pc = some b → ∀ n : Fin b.bytes.length,
      im (.inr (pc + BitVec.ofNat 64 n.val)) = some ((b.bytes.get n).setWidth 64))
    (safe : ∀ pc b k, prog pc = some b → decode b.bytes = some k →
      ∀ r, k.destination = some r → im (.inl r) = none) :
    Valid (layout p) im (table p cfg prog) := by
  constructor
  · intro pc e found key v req
    simp [table, Option.bind_eq_some_iff] at found
    obtain ⟨b, hb, k, hk, rfl⟩ := found
    obtain ⟨n, rfl, rfl⟩ := req
    have h := covered pc b hb
    rw [← exact_bytes hk] at h
    exact h n
  · intro pc e found i c l d h key outside
    simp [table, Option.bind_eq_some_iff] at found
    obtain ⟨_, _, k, _, rfl⟩ := found
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, mem, _, regs, _⟩, _⟩ := h
    cases key with
    | inl r => exact regs r (fun eq => outside ⟨r, rfl, eq⟩)
    | inr x => simp [layout, mem]
  · intro i c l d e found _ _ key v protectedKey written
    simp [table, Option.bind_eq_some_iff] at found
    obtain ⟨b, hb, k, hk, rfl⟩ := found
    obtain ⟨r, rfl, dest⟩ := written
    rw [safe _ b k hb hk r dest] at protectedKey
    contradiction

end Solver.Isa.Segment
