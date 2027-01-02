import Solver.EndToEnd.PolledRoundtrip
import Solver.EndToEnd.UserSegment

/-! Full synchronous output. A complete poll schedule must account for every
requested byte. A successful replay of a shorter prefix alone is insufficient. -/
namespace Solver.EndToEnd.FullWrite
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath
open TranslatedBlock (tlb Maps)
open LinkedBlock (cpu code)

/-- Evidence at the trap, derived by execution from the import arguments.
The translated source read fixes the request length. -/
structure Call (space : Privilege.Space) (entries : Tlb) (ram : PhysicalMemory)
    (b : Arch.X86.State) (number fd : X86.Val) (payload : List UInt8) : Prop where
  syscall : b.isa.regs.get .rax = number
  descriptor : b.isa.regs.get .rdi = fd
  source : buffer space entries ram b = some payload

theorem read_range {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (read : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ j ∈ xs, (f j).isSome := by
  induction xs generalizing ys with
  | nil => simp at read; simp [read]
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at read
    obtain ⟨_, head, _, tail, rfl⟩ := read
    obtain ⟨len, hits⟩ := ih tail
    refine ⟨by simp [len], fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | h
    · simp [head]
    · exact hits _ h

/-- Invert the physical reads themselves. A matching payload rules out
both a different RDX and any missing effective source translation. -/
theorem Call.readable {space : Privilege.Space} {entries : Tlb} {ram : PhysicalMemory}
    {b : Arch.X86.State} {number fd : X86.Val} {payload : List UInt8}
    (call : Call space entries ram b number fd payload) :
    count b = payload.length ∧ ∀ j < count b, ((userWindow space entries b).resolve j).isSome := by
  have read := (source_eq space entries ram b (userWindow space entries b)).trans call.source
  unfold CopyOut.source at read
  obtain ⟨size, hits⟩ := read_range read
  refine ⟨by simpa using size, fun j hj => ?_⟩
  simpa only [request, Option.isSome_map] using hits j (List.mem_range.mpr hj)

/-- A direct map for a supervisor interval and identity translations for
the rest of user RAM. The interval includes private scratch space. -/
structure Layout where
  va : Nat
  pa : Nat
  limit : Nat
  scratch : Nat
  entry : Nat
  leave : Nat

def Layout.phys (l : Layout) (pc : Nat) := l.pa + (pc - l.va)
def Layout.priv (l : Layout) : Region := fun a => decide (l.pa ≤ a.toNat ∧ a.toNat < l.limit)

def Layout.space (l : Layout) : Privilege.Space where
  kernel v := if v.addr.toNat < l.va then some v.addr else some (l.phys v.addr.toNat).toUInt64
  permitted v := decide (v.addr.toNat < l.va) && !l.priv v.addr

def Layout.dst (l : Layout) : UserCopy.Window :=
  ⟨l.va + (l.scratch - l.pa), l.space.kernel, fun _ => none, fun _ _ => true⟩

theorem Layout.separate (l : Layout) : Separate l.space (fun _ => none) l.priv := by
  intro v pa allowed hit
  simp only [space, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at allowed
  simp [space, allowed.1] at hit
  exact hit ▸ allowed.2

/-- A successful read cannot wrap: it would have to read the last
address, which is outside the user view even on a stale cache hit. -/
theorem Call.fits {l : Layout} {entries : Tlb} {ram : PhysicalMemory}
    {b : Arch.X86.State} {number fd : X86.Val} {payload : List UInt8}
    (call : Call l.space entries ram b number fd payload) (limit : l.va < 2^64) :
    (b.isa.regs.get .rsi).toNat + count b ≤ 2^64 := by
  apply Classical.byContradiction
  intro wrap
  let a := (b.isa.regs.get .rsi).toNat
  have small : a < 2^64 := (b.isa.regs.get .rsi).isLt
  change ¬ a + count b ≤ 2^64 at wrap
  have hit := call.readable.2 (2^64 - 1 - a) (by omega)
  have top : (b.isa.regs.get .rsi).toNat + (2^64 - 1 - a) = 2^64 - 1 := by
    change a + _ = _
    omega
  have denied : l.space.permitted ⟨(2^64 - 1 : Nat).toUInt64⟩ = false := by
    have eq : (2^64 - 1 : Nat).toUInt64.toNat = 2^64 - 1 := by decide
    simp only [Layout.space, show ¬ (2^64 - 1 : Nat).toUInt64.toNat < l.va by omega, decide_false, Bool.false_and]
  simp only [userWindow, UserCopy.Window.resolve, UserCopy.Window.va, top, MMU.translate,
    MMU.walk, Space.user, Space.restrict, denied] at hit
  contradiction

/-- The two sites are fetched from one executable segment of the physical
image. No execution between the landing instruction and SYSRET is implied. -/
def Layout.Text (l : Layout) (ram : PhysicalMemory) : Prop :=
  Image.fetch ram (l.phys l.entry) 4 = [0xf3, 0x0f, 0x1e, 0xfa] ∧
  Image.fetch ram (l.phys l.leave) 3 = [0x48, 0x0f, 0x07]

open Solver.Binary.Artifact in
theorem Layout.loaded {l : Layout} {f : File} {pi vi : Image.Image}
    {v r : Binary.Artifact.Mapping}
    (virt : Image.parse f.bytes false = some vi) (phys : Image.parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (bounds : v.base = l.va ∧ r.base = l.pa ∧ v.off = r.off ∧
      v.base ≤ l.entry ∧ l.entry + 4 ≤ v.base + v.len ∧
      v.base ≤ l.leave ∧ l.leave + 3 ≤ v.base + v.len ∧
      r.base ≤ l.phys l.entry ∧ l.phys l.entry + 4 ≤ r.base + r.len ∧
      r.base ≤ l.phys l.leave ∧ l.phys l.leave + 3 ≤ r.base + r.len)
    (landing : f.slice (v.off + (l.entry - v.base)) 4 = [0xf3, 0x0f, 0x1e, 0xfa])
    (returning : f.slice (v.off + (l.leave - v.base)) 3 = [0x48, 0x0f, 0x07]) :
    ∀ before, l.Text (Image.load pi before) ∧
      Image.fetch (Image.load vi before) l.entry 4 = [0xf3, 0x0f, 0x1e, 0xfa] ∧
      Image.fetch (Image.load vi before) l.leave 3 = [0x48, 0x0f, 0x07] := by
  intro before
  obtain ⟨va, pa, off, a, b, d, e, g, h, j, k⟩ := bounds
  have V := Image.load_loaded (Image.parse_check virt) before
  have P := Image.load_loaded (Image.parse_check phys) before
  refine ⟨⟨?_, ?_⟩, (fetch_slice vv vm V a b).trans landing,
    (fetch_slice vv vm V d e).trans returning⟩
  · rw [fetch_slice pv pm P g h, ← off, pa, Layout.phys, Nat.add_sub_cancel_left, ← va]
    exact landing
  · rw [fetch_slice pv pm P j k, ← off, pa, Layout.phys, Nat.add_sub_cancel_left, ← va]
    exact returning

/-- Finite checks over the proposed translation and the requested size.
They depend on neither the caller state nor the contents of scratch RAM. -/
def Layout.Valid (l : Layout) (site : UserCopy.Site) (n : Nat) (resume : X86.Val) : Prop :=
  l.va < 2^64 ∧ l.entry + 4 ≤ 2^64 ∧ l.leave + 3 ≤ 2^64 ∧
  _root_.X86.canonical (BitVec.ofNat 64 l.entry) = true ∧
  Maps l.space.kernel (fun _ => none) (BitVec.ofNat 64 l.entry).toNat (l.phys l.entry) 4 ∧
  Maps l.space.kernel (fun _ => none) (BitVec.ofNat 64 l.leave).toNat (l.phys l.leave) 3 ∧
  Maps l.space.user (l.space.restrict (fun _ => none)) resume.toNat resume.toNat 1 ∧
  l.dst.base + n ≤ 2^64 ∧
  (∀ j < n, (l.dst.resolve j).isSome) ∧
  (∀ j < n, ∀ d, l.dst.resolve j = some d → l.priv d = true) ∧
  (∀ j < n, ∀ i < j, ∀ d, l.dst.resolve i = some d → l.dst.resolve j ≠ some d) ∧
  (∀ j < n, ∀ k < 2, l.dst.resolve j ≠ some (site.text+k).toUInt64) ∧
  (∀ j < n, ∀ k < 12, l.dst.resolve j ≠ some (site.record+k).toUInt64) ∧
  (∀ j < n, ∀ k < 3, l.dst.resolve j ≠ some (l.phys l.leave+k).toUInt64)

/-- SC and device state supply their own non-RAM components. The output
uses the copy window directly. The handler still supplies its register file. -/
structure Context (p : Platform) (c : Config) where
  i : CpuId
  d : DeviceId
  layout : Layout
  s : LinkedBlock.State p
  sc : Memory.State p .sc
  device : DMA.State p c.bank.spec
  regs : X86.Regs
  cfg : Arch.X86.Config

variable {p : Platform} {c : Config}

def Context.space (x : Context p c) := x.layout.space
def Context.arch (x : Context p c) : Arch.X86.State := (x.s.cpus x.i).arch
def Context.m (x : Context p c) : Memory.State p .sc := { x.sc with memory := x.s.memory }

def Context.copied (x : Context p c) (b : Arch.X86.State) :=
  UserCopy.run (request x.space (tlb x.s x.i) b x.layout.dst) x.s.memory (count b)

def Context.z (x : Context p c) (b : Arch.X86.State) : DMA.State p c.bank.spec :=
  { x.device with memory := (x.copied b).ram }

/-- A synchronous boundary with the trap's system state and translations.
Only the supplied registers and the checked return PC replace CPU fields.
This construction does not establish that a handler reaches this site. -/
def Context.w (x : Context p c) (b : Arch.X86.State) : LinkedBlock.State p :=
  let t := Arch.X86.syscall b
  let a := { t with isa := { t.isa with regs := x.regs, rip := BitVec.ofNat 64 x.layout.leave } }
  { replaceCpu x.s x.i { x.s.cpus x.i with arch := a, control := [] } with
    memory := (x.copied b).ram }

/-- Initialize the architectural inputs of this replay once, before the
first user step. No registers are changed at either library boundary. -/
def launch (s : LinkedBlock.State p) (i : CpuId) (l : Layout) (ram : PhysicalMemory)
    (store : X86.Mem) : LinkedBlock.State p :=
  let a := (s.cpus i).arch
  let arch := { a with mode := .user, isa := { a.isa with mem := store }
                       msrFile := fun
                         | .lstar => BitVec.ofNat 64 l.entry
                         | .efer => a.read .efer ||| 1
                         | r => a.msrFile r }
  let c := { s.cpus i with arch, control := [[0xf3, 0x0f, 0x1e, 0xfa]], tlb := fun _ => none }
  { replaceCpu s i c with memory := ram }

/-- The copy determines the byte count, not the register at SYSRET.
The landing and return sites do not execute the intervening handler:
it must restore the saved frame and put that count in the result register. -/
def Ready (x : Context p c) (b : Arch.X86.State) : Prop :=
  (∀ r, r ≠ X86.GPR.rax → x.regs.get r = (Arch.X86.syscall b).isa.regs.get r) ∧
  x.regs.get .rax = BitVec.ofNat 64 (x.copied b).done

/-! ### The decoded register frame around the handler body -/

open Solver.Binary
open Solver.EndToEnd.UserSegment
open _root_.X86 (GPR Operand Op Ea)

/-- The syscall entry saves a register frame before calling the handler
body, and the exit reloads it through a second stack. Every field is one
fetched instruction. The GS-base exchanges are outside these lists. -/
structure Handler where
  store : Binary.Slice
  load : Binary.Slice
  pushes : List Binary.Slice
  test : Binary.Slice
  branch : Binary.Slice
  pops : List Binary.Slice
  frame : Binary.Slice
  trampoline : Binary.Slice
  pushStack : Binary.Slice
  pushArg : Binary.Slice
  popArg : Binary.Slice
  popStack : Binary.Slice

namespace Handler

def source (q : Binary.Slice) : Operand :=
  match opAt q with
  | some (.push _ o) => o
  | _ => .imm 0

def target (q : Binary.Slice) : GPR :=
  match opAt q with
  | some (.pop _ (.reg r _)) => r
  | _ => .rsp

def operand (q : Binary.Slice) : Ea :=
  match opAt q with
  | some (.mov _ (.mem e) _) => e
  | some (.mov _ _ (.mem e)) => e
  | some (.push _ (.mem e)) => e
  | _ => {}

def after (q : Binary.Slice) : X86.Val := BitVec.ofNat 64 (q.pc + q.bytes.length)

/-- An address which depends on no general-purpose register. -/
def absolute (e : Ea) : Bool := e.base.isNone && e.index.isNone

def words (h : Handler) : Nat := h.pushes.length

/-- The frame slot which the exit reloads into RAX. -/
def result (h : Handler) : Nat := h.words - 1 - (h.pops.map target).idxOf .rax

/-- The first slot left on the kernel stack after the direct pops. -/
def rest (h : Handler) : Nat := h.words - h.pops.length - 1

def save (h : Handler) : List Binary.Slice := h.store :: h.load :: h.pushes

def restore (h : Handler) : List Binary.Slice :=
  h.test :: h.branch :: h.pops ++
    [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]

def registers : List GPR :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
    .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

instance : LawfulBEq GPR where
  rfl {a} := by cases a <;> rfl
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h

theorem mem_registers (r : GPR) : r ∈ registers := by cases r <;> decide

/-- The saved slot that holds the user's stack pointer. -/
def userStack (h : Handler) : Nat := h.rest - (operand h.pushStack).disp.toNat / 8

/-- Finite checks over the fetched instructions. The exit must reload each
register from the slot its entry push wrote. -/
def Checked (h : Handler) : Prop :=
  opAt h.store = some (.mov .q (.mem (operand h.store)) (.reg .rsp false)) ∧
  opAt h.load = some (.mov .q (.reg .rsp false) (.mem (operand h.load))) ∧
  (∀ q ∈ h.pushes, opAt q = some (.push .q (source q)) ∧ independent (source q) = true) ∧
  (∀ q ∈ h.pushes, (source q).isMem = true → (operand q).seg = (operand h.store).seg ∧
    (operand q).offset {} (after q) = (operand h.store).offset {} (after h.store)) ∧
  absolute (operand h.store) = true ∧ absolute (operand h.load) = true ∧
  absolute (operand h.trampoline) = true ∧
  ((List.range h.words).map slot).Pairwise Save.Separate ∧
  opAt h.test = some (.bin .test .b (.reg .rax false) (.reg .rax false)) ∧
  (match opAt h.branch with
    | some (.jcc .e _) => true
    | _ => false) = true ∧
  (∀ q ∈ h.pops, opAt q = some (.pop .q (.reg (target q)))) ∧
  (h.pops.map target).Nodup ∧ GPR.rsp ∉ h.pops.map target ∧ GPR.rdi ∉ h.pops.map target ∧
  GPR.rax ∈ h.pops.map target ∧ h.pops.length < h.words ∧
  (∀ r ∈ registers, r = .rsp ∨ r = .rdi ∨ r ∈ h.pops.map target) ∧
  (∀ j < h.pops.length, (h.pops.map target)[j]? ≠ some .rax →
    (h.pushes.map source)[h.words - 1 - j]? = (h.pops.map target)[j]?.map (.reg · false)) ∧
  opAt h.frame = some (.mov .q (.reg .rdi false) (.reg .rsp false)) ∧
  opAt h.trampoline = some (.mov .q (.reg .rsp false) (.mem (operand h.trampoline))) ∧
  opAt h.pushStack = some (.push .q (.mem (operand h.pushStack))) ∧
  (operand h.pushStack).base = some .rdi ∧ (operand h.pushStack).index = none ∧
  (operand h.pushStack).seg = none ∧ (operand h.pushStack).ripRel = false ∧
  (operand h.pushStack).disp = BitVec.ofNat 64 (8 * (h.rest - h.userStack)) ∧
  h.userStack < h.rest ∧
  (h.pushes.map source)[h.userStack]? = some (.mem (operand (h.pushes[h.userStack]?.getD h.store))) ∧
  (h.pushes.map source)[h.rest]? = some (.reg .rdi false) ∧
  opAt h.pushArg = some (.push .q (.mem (operand h.pushArg))) ∧
  (operand h.pushArg).base = some .rdi ∧ (operand h.pushArg).index = none ∧
  (operand h.pushArg).seg = none ∧ (operand h.pushArg).ripRel = false ∧
  (operand h.pushArg).disp = 0 ∧
  opAt h.popArg = some (.pop .q (.reg .rdi false)) ∧
  opAt h.popStack = some (.pop .q (.reg .rsp false)) ∧
  Straight h.store.pc h.save ∧ Straight h.test.pc h.restore

set_option synthInstance.maxSize 1024 in
instance (h : Handler) : Decidable h.Checked := by
  unfold Checked
  infer_instance

/-- The kernel stack top and the scratch word, read once at entry. -/
def scratch (h : Handler) (a : _root_.X86.Cpu) := (operand h.store).addr a (after h.store)
def top (h : Handler) (a : _root_.X86.Cpu) :=
  a.mem.readSize .q ((operand h.load).addr a (after h.load))

/-- The layout of the two kernel words and the frame. It is initial kernel
state, fixed before either instruction sequence runs. -/
def Stack (h : Handler) (a : _root_.X86.Cpu) : Prop :=
  Save.Separate ((operand h.load).addr a (after h.load)) (h.scratch a) ∧
  ∀ i < h.words, Save.Separate (h.scratch a) (h.top a + slot i)

/-- What the handler body still owes. It returns to the test instruction
with the same frame pointer and a nonzero success byte, leaves each saved
slot alone, and writes the byte count into the result slot. The body itself
is not executed here. -/
structure Body (h : Handler) (a saved c : _root_.X86.Cpu) (count : X86.Val) : Prop where
  live : c.stopped = false
  pc : c.rip.toNat = h.test.pc
  rsp : c.regs.get .rsp = h.top a - BitVec.ofNat 64 (8 * h.words)
  success : X86.Value.trunc .b (c.regs.get .rax) ≠ 0
  gs : c.gsBase = a.gsBase
  kept : ∀ i < h.words, i ≠ h.result →
    c.mem.readSize .q (h.top a + slot i) = saved.mem.readSize .q (h.top a + slot i)
  value : c.mem.readSize .q (h.top a + slot h.result) = count
  apart : Save.Separate
    (c.mem.readSize .q ((operand h.trampoline).addr c (after h.trampoline)) - 8)
    (h.top a + slot h.rest)

end Handler

open Handler

/-- Retire the first handler instruction even when it falls through to
privileged code outside the terminal-block fragment. -/
theorem enter {stub : Binary.Chunks} {ms : List Binary.Stub.Move} (x : Context p c)
    (decoded : Binary.summarize x.arch.isa.rip.toNat stub = some (.entry ms))
    {seed : LinkedBlock.State p} {ram : PhysicalMemory} {store : X86.Mem}
    {cuts : List Binary.Slice} {tr : Trace}
    (run : Steps (UserSegment.machine p x.space x.i cuts)
      (launch seed x.i x.layout ram store) tr x.s)
    (live : x.arch.isa.stopped = false)
    (installed : SyscallEntry.BoundText x.space (fun _ => none) ram
      (Binary.layout x.arch.isa.rip.toNat stub))
    (target : _root_.X86.canonical (BitVec.ofNat 64 x.layout.entry) = true)
    (mapped : Maps x.space.kernel (fun _ => none) (BitVec.ofNat 64 x.layout.entry).toNat
      (x.layout.phys x.layout.entry) 4)
    (text : x.layout.Text x.s.memory) :
    Entered x.space x.s x.i x.arch stub ms x.m x.layout.dst ∧
    _root_.X86.canonical (x.arch.read .lstar) = true := by
  obtain ⟨_, memory, cache, _, enabled⟩ := UserSegment.replay run
  obtain ⟨targetPC, blockCode⟩ := UserSegment.handler run
  have sce : (x.arch.read .efer)[0] = true :=
    enabled.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have pc : x.arch.read .lstar = BitVec.ofNat 64 x.layout.entry :=
    targetPC.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have control : code x.s x.i = [[0xf3, 0x0f, 0x1e, 0xfa]] :=
    blockCode.trans (by simp [launch, code, replaceCpu])
  have cold : tlb x.s x.i = (fun _ => none) :=
    cache.trans (by funext a; simp [launch, tlb, replaceCpu])
  have bound : SyscallEntry.BoundText x.space (tlb x.s x.i) x.s.memory
      (Binary.layout x.arch.isa.rip.toNat stub) := by rw [memory, cold]; exact installed
  have lifted := (Binary.summarize_sound decoded).2
  rw [BitVec.ofNat_toNat] at lifted
  have path := Binary.Stub.enters (g := Binary.chain x.arch.isa.rip (Binary.Stub.entry ms))
    ms x.i x.arch (List.Subset.refl _) live sce
  obtain ⟨t, run, arch, ram, cache, block⟩ :=
    SyscallEntry.translated lifted path (s := x.s) rfl bound
  let b := Binary.Stub.shuffle ms x.arch
  have rip : (cpu t x.i).rip = x.arch.read .lstar := by
    rw [cpu, arch]
    exact (SyscallEntry.shuffle_frame ms x.arch).2.1
  obtain ⟨last, fetch⟩ := TranslatedBlock.read_mapped x.s.memory mapped
  rw [text.1] at fetch
  let h := TranslatedBlock.put t x.i (LinkedBlock.Action.landing.run 4 (cpu t x.i)) [] last
  have step : (TranslatedBlock.machine p x.space.kernel x.i).step t .tau h := by
    refine ⟨rfl, ?_⟩
    rw [block, control]
    have hit : TranslatedBlock.readText x.space.kernel t.memory (tlb t x.i)
        (cpu t x.i).rip.toNat 4 = some ([0xf3, 0x0f, 0x1e, 0xfa], last) := by
      rw [ram, cache, cold, rip, pc]
      exact fetch
    change (match TranslatedBlock.readText x.space.kernel t.memory (tlb t x.i)
        (cpu t x.i).rip.toNat 4 with
      | none => True
      | some (bs, next) => match LinkedBlock.decode bs with
        | none => True
        | some a => (a.run 4 (cpu t x.i)).mem = (cpu t x.i).mem →
            h = TranslatedBlock.put t x.i (a.run 4 (cpu t x.i)) [] next)
    rw [hit]
    exact fun _ => rfl
  refine ⟨⟨t, h, run, arch, rip, ?_, ?_, ?_, ?_, ram⟩, pc ▸ target⟩
  · rw [cache, arch, request, (trapped b).2]
    rfl
  · rw [arch, (trapped b).1]
  · rw [control]
    exact Steps.single step
  · exact TranslatedBlock.code_put ..

/-- Complete older writes to this bank before issuing synchronous requests.
The initial queue may be nonempty. Its effects precede the new payload. -/
def drained (c : Config) (z : DMA.State p c.bank.spec) (d : DeviceId) : DMA.State p c.bank.spec :=
  { z with devices := DMA.update z.devices d (Bus.drain c.bank.spec (z.devices d) (z.bus d))
           bus := DMA.update z.bus d [] }

def Completed (x : Context p c) (stub : Binary.Chunks) (ms : List Binary.Stub.Move)
    (number fd : X86.Val) (payload samples : List UInt8) (u : LinkedBlock.State p) : Prop :=
  let b := Binary.Stub.shuffle ms x.arch
  let i := x.i
  let w := x.w b
  let z := x.z b
  let r := x.copied b
  let tr := trace c i x.d samples payload
  x.arch.mode = .user ∧ _root_.X86.canonical (x.arch.read .lstar) = true ∧
  Entered x.space x.s i x.arch stub ms x.m x.layout.dst ∧
  Call x.space (tlb x.s i) x.s.memory b number fd payload ∧
  r.fault = none ∧ r.done = payload.length ∧
  (∃ path, Steps (Memory.semantics p .sc) x.m path { x.m with memory := r.ram } ∧
    path.length = 2 * payload.length) ∧
  (∃ used, PolledCopy.replay c i x.d x.layout.dst r tr = some used) ∧
  observe c i x.d tr = payload ∧
  (∃ f, Steps (DMA.machine p c.bank.spec) z
      (List.replicate (z.bus x.d).length .tau ++ tr) f ∧ f.bus x.d = [] ∧ f.memory = w.memory ∧
    f.devices x.d = payload.foldl (applyByte c) ((drained c z x.d).devices x.d)) ∧
  (SyscallEntry.returnMachine p x.space x.cfg i).step w (.vis (.syscallReturn i)) u ∧
  u.memory = r.ram ∧ (u.cpus i).arch.mode = .user ∧ (cpu u i).rip = b.isa.rip + 2 ∧
  ((cpu u i).regs.get .rax).toNat = payload.length ∧
  userRead x.space (tlb x.s i) r.ram = userRead x.space (tlb x.s i) x.s.memory ∧
  buffer x.space (tlb u i) u.memory (u.cpus i).arch = some payload

theorem direct (dst : UserCopy.Window) {n : Nat} (fit : dst.base + n ≤ 2^64) :
    CopyOut.Alias dst.table dst.permit dst.cache dst.base dst n := by
  refine ⟨fit, fun j _ b hit => ?_⟩
  simp only [UserCopy.Window.resolve, UserCopy.Window.va] at hit
  cases h : (MMU.translate dst.table dst.cache ⟨(dst.base + j).toUInt64⟩).1 with
  | none => rw [h] at hit; contradiction
  | some a =>
    rw [h] at hit
    by_cases allow : dst.permit (dst.base + j).toUInt64 a = true
    · simp only [Option.bind_eq_bind, Option.bind_some, guard, allow, ↓reduceIte, pure, Option.some.injEq] at hit
      subst a
      exact ⟨rfl, allow⟩
    · simp only [Option.bind_eq_bind, Option.bind_some, guard, allow] at hit
      contradiction

theorem shuffle_efer (ms : List Binary.Stub.Move) (a : Arch.X86.State) :
    (Binary.Stub.shuffle ms a).read .efer = a.read .efer := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨_, _, act, _⟩
    cases act <;> exact ih _

/-- Generate the accepted capture, run the physical copy and device, and
return through the instruction preserved in the same RAM. -/
theorem execute {stub : Binary.Chunks} {ms : List Binary.Stub.Move} {site : UserCopy.Site}
    {number fd : X86.Val} {payload samples : List UInt8} (x : Context p c)
    (valid : c.valid = true) (enough : payload.length ≤ samples.countP c.ready)
    (decoded : Binary.summarize x.arch.isa.rip.toNat stub = some (.entry ms))
    {seed wrapper : LinkedBlock.State p} {image : PhysicalMemory} {store : X86.Mem}
    {cuts route : List Binary.Slice} {tr : Trace}
    (left : Steps (UserSegment.machine p x.space x.i cuts)
      (launch seed x.i x.layout image store) tr wrapper)
    (follow : UserSegment.follow x.i route wrapper = some x.s)
    (copy : UserCopy.Verified site image)
    (routeText : SyscallEntry.BoundText x.space (fun _ => none) image route)
    (installed : SyscallEntry.BoundText x.space (fun _ => none) image
      (Binary.layout x.arch.isa.rip.toNat stub))
    (descriptor : (cpu wrapper x.i).regs.get .rdi = fd)
    (source : buffer x.space (tlb wrapper x.i) wrapper.memory (wrapper.cpus x.i).arch = some payload)
    (transfer : ∀ (a : _root_.X86.Cpu) (z : Arch.X86.State), a.regs.get .rdi = fd →
      (a.regs.get .rdx).toNat = payload.length →
      route.foldl UserSegment.project { a with rip := 0 } = { z.isa with rip := 0 } →
      z.isa.stopped = false ∧ SyscallEntry.args (Binary.Stub.shuffle ms z) =
        (number, fd, a.regs.get .rsi, a.regs.get .rdx))
    (canonical : _root_.X86.canonical ((Binary.Stub.shuffle ms x.arch).isa.rip + 2) = true)
    (text : x.layout.Text image)
    (layout : x.layout.Valid site payload.length ((Binary.Stub.shuffle ms x.arch).isa.rip + 2))
    (ready : Ready x (Binary.Stub.shuffle ms x.arch)) :
    Steps (UserSegment.machine p x.space x.i (cuts ++ route))
      (launch seed x.i x.layout image store) (tr ++ List.replicate route.length .tau) x.s ∧
    ∃ u, Completed x stub ms number fd payload samples u := by
  let b := Binary.Stub.shuffle ms x.arch
  let dst := x.layout.dst
  let r := x.copied b
  let w := x.w b
  obtain ⟨_, ramW, cacheW, _⟩ := UserSegment.replay left
  have initial : tlb (launch seed x.i x.layout image store) x.i = (fun _ => none) := by
    funext a; simp [launch, tlb, replaceCpu]
  have boundW : SyscallEntry.BoundText x.space (tlb wrapper x.i) wrapper.memory route := by
    rw [cacheW, initial, ramW]
    exact routeText
  obtain ⟨right, effect⟩ := UserSegment.follow_sound (cuts := cuts ++ route)
    follow boundW (fun _ h => List.mem_append_right _ h)
  have run := (UserSegment.append_cuts route left).trans right
  refine ⟨run, ?_⟩
  obtain ⟨_, memory, cache, mode, enabled⟩ := UserSegment.replay run
  change x.s.memory = image at memory
  rw [← memory] at copy text
  have user : x.arch.mode = .user := mode.trans (by simp [launch, replaceCpu])
  have sce : (x.arch.read .efer)[0] = true :=
    enabled.trans (by simp [launch, replaceCpu, Arch.X86.State.read])
  have cold := cache.trans initial
  have n : ((cpu wrapper x.i).regs.get .rdx).toNat = payload.length := by
    have read := source
    unfold buffer prefixBytes at read
    simpa [count, cpu] using (read_range read).1
  obtain ⟨live, args⟩ := transfer (cpu wrapper x.i) x.arch descriptor n effect
  simp only [SyscallEntry.args, Prod.mk.injEq] at args
  obtain ⟨num, desc, addr, size⟩ := args
  obtain ⟨_, ram, same, _⟩ := UserSegment.replay right
  have call : Call x.space (tlb x.s x.i) x.s.memory b number fd payload := by
    refine ⟨num, desc, ?_⟩
    unfold b buffer prefixBytes count
    rw [addr, size, ram, same]
    exact source
  obtain ⟨len, srcMapped⟩ := call.readable
  rw [← len] at layout
  obtain ⟨limit, _, _, target, mapped, leave, back, fit, mappedDst, owned, distinct, codeSafe, table, retSafe⟩ := layout
  obtain ⟨entered, entryPC⟩ := enter x decoded run live installed target mapped text
  obtain ⟨frame, result⟩ := ready
  have sep : Separate x.space (tlb x.s x.i) x.layout.priv := by
    rw [cold]; exact x.layout.separate
  have bounds : CopyBounds x.layout.priv b dst :=
    ⟨call.fits limit, fit, owned, fun i j d lt hj => distinct j hj i lt d⟩
  have ok := UserCopy.exact_copy _ x.s.memory _ (safe sep bounds)
  obtain ⟨fault, length⟩ := ok.complete fun j hj => ⟨srcMapped j hj, mappedDst j hj⟩
  have size := length.trans len
  have alias := direct dst (n := r.done) (by unfold r Context.copied; rw [length]; exact fit)
  have src := (source_eq x.space (tlb x.s x.i) x.s.memory b dst).trans call.source
  let tr := trace c x.i x.d samples payload
  obtain ⟨used, replay, _⟩ := replay_generated c x.i x.d samples payload
  have accepted : PolledCopy.replay c x.i x.d dst r tr = some used := by
    unfold PolledCopy.replay CopyOut.withPayload
    erw [CopyOut.buffered_prefix ok alias, length, src]
    exact replay
  have observed : observe c x.i x.d tr = payload := complete c x.i x.d samples payload enough
  have flush := DMA.flush_queue (x.z b) x.d
  have empty : (drained c (x.z b) x.d).bus x.d = [] := by simp [drained, DMA.update]
  obtain ⟨_, _, ⟨path, physical, steps⟩, _, rest, _, _, f, dma, drained, ram, bank, returns⟩ :=
    PolledReturn.execute x.m x.i copy sep bounds codeSafe table c x.d valid dst tr used
      alias accepted (drained c (x.z b) x.d) rfl empty
  have saved : Saved b (w.cpus x.i).arch := by
    simp only [w, Context.w, replaceCpu, ↓reduceIte]; exact frame
  have amount : (cpu w x.i).regs.get .rax = BitVec.ofNat 64 (observe c x.i x.d tr).length := by
    rw [observed, ← size]
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]; exact result
  have cache : tlb w x.i = tlb x.s x.i := by
    funext v; simp [tlb, w, Context.w, replaceCpu]
  have mapping : SameBufferMapping x.space (tlb x.s x.i) (tlb w x.i) b := by
    rw [cache]; exact fun _ _ => rfl
  have bytes : Image.fetch w.memory (x.layout.phys x.layout.leave) 3 = [0x48, 0x0f, 0x07] :=
    (UserCopy.preserved ok retSafe).trans text.2
  have active : (cpu w x.i).stopped = false := by
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]
    exact (SyscallEntry.shuffle_frame ms x.arch).2.2.trans live
  have pc : (cpu w x.i).rip = BitVec.ofNat 64 x.layout.leave := by
    simp only [cpu, w, Context.w, replaceCpu, ↓reduceIte]
  obtain ⟨u, ret, mode, resumed, countEq, _⟩ := returns x.cfg w ram.symm saved amount active
    (by simp only [w, Context.w, replaceCpu, ↓reduceIte]; rfl)
    (by simp only [w, Context.w, replaceCpu, ↓reduceIte]
        change (b.read .efer)[0] = true
        rw [shuffle_efer]; exact sce)
    canonical (x.layout.phys x.layout.leave) (b.isa.rip + 2).toNat
    (by rw [pc, cache, cold]; exact leave)
    (by change (Image.fetch w.memory _ 3).map _ = _; rw [bytes]; rfl)
    (by rw [cache, cold]; exact back) (by rw [cache]; exact sep)
    (by erw [length]; exact mapping)
  rw [observed] at bank countEq
  refine ⟨u, user, entryPC, entered, call, fault, size,
    ⟨path, physical, steps.trans (congrArg (2 * ·) size)⟩, ⟨used, accepted⟩, observed,
    ⟨f, flush.trans dma, drained, ram, bank⟩, ret, ?_, mode, resumed, countEq, unchanged sep bounds _, ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := ret
    rfl
  · rw [returned_buffer ret saved mapping]
    change buffer x.space (tlb x.s x.i) r.ram b = _
    unfold buffer prefixBytes r Context.copied
    rw [unchanged sep bounds]
    exact call.source

private theorem addr_absolute {e : Ea} (free : absolute e = true) {s t : _root_.X86.Cpu}
    (gs : s.gsBase = t.gsBase) (fs : s.fsBase = t.fsBase) (nr : X86.Val) :
    e.addr s nr = e.addr t nr := by
  simp only [absolute, Bool.and_eq_true, Option.isNone_iff_eq_none] at free
  simp only [_root_.X86.Ea.addr, _root_.X86.Ea.offset, free.1, free.2]
  cases e.seg with
  | none => rfl
  | some g => cases g <;> simp only [_root_.X86.Cpu.segBase, gs, fs]

private theorem read_reg (a : _root_.X86.Cpu) (nr : X86.Val) (r : GPR) :
    a.readOperand .q nr (.reg r false) = a.regs.get r := by
  change a.regs.get r &&& BitVec.allOnes 64 = _
  exact BitVec.and_allOnes

private theorem next_eq {a : _root_.X86.Cpu} {q : Binary.Slice} (pc : a.rip.toNat = q.pc) :
    a.rip + BitVec.ofNat 64 q.bytes.length = after q := by
  rw [after, BitVec.ofNat_add, ← pc, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem after_nat {q : Binary.Slice} (fits : q.pc + q.bytes.length < 2^64) :
    (after q).toNat = q.pc + q.bytes.length := by
  rw [after, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

/-- One fetched MOV from memory into a register. -/
private theorem load_step {q : Binary.Slice} {d : GPR} {e : Ea} {qs : List Binary.Slice}
    (dec : opAt q = some (.mov .q (.reg d false) (.mem e))) {a : _root_.X86.Cpu}
    (pc : a.rip.toNat = q.pc) (live : a.stopped = false) :
    run (q :: qs) a = run qs { a with
      regs := a.regs.set d (a.mem.readSize .q (e.addr a (after q))), rip := after q } := by
  rw [run_one dec pc live]
  congr 1
  simp only [_root_.X86.step, live, (opAt_decode dec).2, Bool.false_eq_true, ↓reduceIte,
    next_eq pc]
  rfl

private theorem push_step {q : Binary.Slice} {e : Ea} {qs : List Binary.Slice}
    (dec : opAt q = some (.push .q (.mem e))) {a : _root_.X86.Cpu}
    (pc : a.rip.toNat = q.pc) (live : a.stopped = false) :
    run (q :: qs) a = run qs { a with
      regs := a.regs.set .rsp (a.regs.get .rsp - 8)
      mem := a.mem.writeSize .q (a.regs.get .rsp - 8) (a.mem.readSize .q (e.addr a (after q)))
      rip := after q } := by
  rw [run_one dec pc live]
  congr 1
  simp only [_root_.X86.step, live, (opAt_decode dec).2, Bool.false_eq_true, ↓reduceIte,
    next_eq pc]
  rfl

private theorem pop_step {q : Binary.Slice} {d : GPR} {qs : List Binary.Slice}
    (dec : opAt q = some (.pop .q (.reg d false))) {a : _root_.X86.Cpu}
    (pc : a.rip.toNat = q.pc) (live : a.stopped = false) :
    run (q :: qs) a = run qs { a with
      regs := (a.regs.set .rsp (a.regs.get .rsp + 8)).set d (a.mem.readSize .q (a.regs.get .rsp))
      rip := after q } := by
  rw [run_one dec pc live]
  congr 1
  simp only [_root_.X86.step, live, (opAt_decode dec).2, Bool.false_eq_true, ↓reduceIte,
    next_eq pc]
  rfl

private theorem frame_addr (sp : X86.Val) {n j : Nat} (lt : j < n) :
    sp - BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 (8 * j) = sp + slot (n - 1 - j) := by
  have split : 8 * n = 8 * (n - 1 - j + 1) + 8 * j := by omega
  rw [slot, ← BitVec.sub_eq_add_neg, split, BitVec.ofNat_add, ← BitVec.sub_sub,
    BitVec.sub_add_cancel]

private theorem below (x : X86.Val) : Save.Separate (x - 8) (x - 8 - 8) := by
  unfold Save.Separate
  generalize x - 8 = y
  constructor <;> bv_omega

private theorem keep_word (m : X86.Mem) (x y v : X86.Val) (apart : Save.Separate x y) :
    (m.writeSize .q y v).readSize .q x = m.readSize .q x := by
  have := Save.preserved m x y 0 v (by simpa using apart)
  simpa using this

/-- Replay the entry, then any body that meets its frame obligation, then
the exit. Every register except RAX has its value from the trap. -/
theorem Handler.restores (h : Handler) (ok : h.Checked) (a : _root_.X86.Cpu)
    (live : a.stopped = false) (start : a.rip.toNat = h.store.pc) (stack : h.Stack a) :
    ∃ saved, run h.save a = some saved ∧ ∀ c count, h.Body a saved c count →
      ∃ z, run h.restore c = some z ∧
        ∀ r, z.regs.get r = if r = .rax then count else a.regs.get r := by
  obtain ⟨store, load, pushes, sources, scratchFree, loadFree, trampFree, apart, test, branch,
    pops, nodup, noStack, noArg, hasResult, short, cover, paired, frame, trampoline, pushStack,
    base1, index1, seg1, rel1, disp1, low, userSource, argSource, pushArg, base2, index2, seg2,
    rel2, disp2, popArg, popStack, straightSave, straightRestore⟩ := ok
  -- entry
  obtain ⟨_, fit1, atLoad, fit2, straightPush⟩ := straightSave
  rw [← atLoad] at fit2 straightPush
  let a1 : _root_.X86.Cpu := { a with
    mem := a.mem.writeSize .q (h.scratch a) (a.regs.get .rsp), rip := after h.store }
  have first : run h.save a = run (h.load :: h.pushes) a1 := by
    rw [Handler.save, run_one store start live]
    congr 1
    simp only [_root_.X86.step, live, (opAt_decode store).2, Bool.false_eq_true, ↓reduceIte,
      next_eq start]
    have value := read_reg a (after h.store) .rsp
    change ({ a with
      mem := a.mem.writeSize .q (h.scratch a) (a.readOperand .q (after h.store) (.reg .rsp false))
      rip := after h.store } : _root_.X86.Cpu) = a1
    rw [value]
  have pc1 : a1.rip.toNat = h.load.pc := by
    rw [show a1.rip = after h.store from rfl, after_nat fit1, atLoad]
  let a2 : _root_.X86.Cpu := { a1 with regs := a1.regs.set .rsp (h.top a), rip := after h.load }
  have topRead : a1.mem.readSize .q ((operand h.load).addr a1 (after h.load)) = h.top a := by
    rw [addr_absolute loadFree (s := a1) (t := a) rfl rfl]
    exact keep_word _ _ _ _ stack.1
  have second : run (h.load :: h.pushes) a1 = run h.pushes a2 := by
    rw [load_step load pc1 live, topRead]
  have topReg : a2.regs.get .rsp = h.top a := by
    change (a1.regs.set .rsp (h.top a)).get .rsp = _
    exact X86.Regs.get_set_same ..
  have others2 : ∀ r, r ≠ GPR.rsp → a2.regs.get r = a.regs.get r :=
    fun r ne => X86.Regs.get_set_ne _ _ _ _ (Ne.symm ne)
  have scratchAt : ∀ q ∈ h.pushes, ∀ e, source q = .mem e →
      e.addr a2 (after q) = h.scratch a := by
    intro q hq e eq
    have same : operand q = e := by
      have dec := (pushes q hq).1
      rw [eq] at dec
      simp only [operand, dec]
    obtain ⟨seg, off⟩ := sources q hq (by rw [eq]; rfl)
    rw [same] at seg off
    have free := (pushes q hq).2
    rw [eq] at free
    have indep : ∀ (f : Ea), absolute f = true → ∀ (s : _root_.X86.Cpu) (nr : X86.Val),
        f.offset s nr = f.offset {} nr := by
      intro f ok s nr
      simp only [absolute, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
      simp only [_root_.X86.Ea.offset, ok.1, ok.2]
    rw [Handler.scratch, _root_.X86.Ea.addr_eq_segBase_add, _root_.X86.Ea.addr_eq_segBase_add,
      indep e free, indep _ scratchFree a, off, seg]
    rfl
  let xs := h.pushes.map fun q => (q, source q)
  have slices : xs.map Prod.fst = h.pushes := by simp [xs, Function.comp_def]
  have pc2 : a2.rip.toNat = h.load.pc + h.load.bytes.length := after_nat fit2
  obtain ⟨saved, path, out⟩ := UserSegment.pushes (h.top a) h.words xs [] 0
    (by simp [xs, Handler.words])
    (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact pushes q hq)
    (by rw [slices]; exact straightPush) a2 live pc2
    (by rw [topReg]; exact (BitVec.sub_zero _).symm)
    (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      cases eq : source q with
      | reg r high => trivial
      | imm v => trivial
      | mem e =>
        intro i lt
        change Save.Separate (e.addr a2 (after q)) (h.top a + slot i)
        rw [scratchAt q hq e eq]
        exact stack.2 i lt)
  rw [slices, List.append_nil] at path
  refine ⟨saved, by rw [first, second, path]; rfl, ?_⟩
  intro c count body
  let values := xs.map (pushValue a2)
  have size : values.length = h.words := by simp [values, xs, Handler.words]
  have held : ∀ i (lt : i < values.length),
      saved.mem.readSize .q (h.top a + slot i) = values[i] := by
    intro i lt
    rw [out.mem]
    have offsets : (UserSegment.words 0 values).map Prod.fst = (List.range h.words).map slot := by
      rw [UserSegment.words, List.map_map, List.range_eq_range', ← size,
        ← List.zipIdx_map_snd 0 values, List.map_map]
      rfl
    refine Save.readWord (h.top a) a2.mem (UserSegment.words 0 values) (offsets ▸ apart) (slot i, values[i]) ?_
    refine List.mem_map.mpr ⟨(values[i], i), List.mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩
    exact List.getElem?_eq_getElem lt
  have valueAt : ∀ i (lt : i < h.words) (o : Operand), (h.pushes.map source)[i]? = some o →
      ∃ q ∈ h.pushes, source q = o ∧
        saved.mem.readSize .q (h.top a + slot i) = a2.readOperand .q (after q) o := by
    intro i lt o eq
    have lt' : i < h.pushes.length := lt
    rw [List.getElem?_map, List.getElem?_eq_getElem lt', Option.map_some, Option.some.injEq] at eq
    refine ⟨h.pushes[i], List.getElem_mem lt', eq, ?_⟩
    rw [held i (size.symm ▸ lt)]
    simp only [values, xs, List.map_map, List.getElem_map, Function.comp_apply, pushValue, eq]
    rfl
  -- exit
  obtain ⟨_, fitTest, atBranch, fitBranch, straightExit⟩ := straightRestore
  rw [← atBranch] at fitBranch straightExit
  have step1 : ∃ t, run h.restore c = run (h.branch :: h.pops ++
      [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]) t ∧
      t.regs = c.regs ∧ t.mem = c.mem ∧ t.gsBase = c.gsBase ∧ t.fsBase = c.fsBase ∧
      t.stopped = false ∧ t.rip = after h.test ∧ t.flags.zf = false := by
    refine ⟨_, run_one test body.pc body.live, ?_⟩
    simp only [_root_.X86.step, body.live, (opAt_decode test).2, Bool.false_eq_true, ↓reduceIte,
      next_eq body.pc, _root_.X86.wellFormed2, _root_.X86.Operand.isMem, Bool.and_false,
      Bool.not_false, Bool.not_true, _root_.X86.Cpu.readOperand, _root_.X86.Cpu.getReg]
    refine ⟨rfl, rfl, rfl, rfl, body.live, rfl, ?_⟩
    simp only [_root_.X86.Flags.logic, _root_.X86.Flags.fromResult, _root_.X86.Cpu.setFlags,
      _root_.X86.Cpu.setRip]
    have idem : ∀ v : X86.Val, X86.Value.trunc .b (X86.Value.trunc .b v) = X86.Value.trunc .b v :=
      fun v => by simp only [X86.Value.trunc, BitVec.and_assoc, BitVec.and_self]
    simp only [BitVec.and_self, idem]
    exact beq_false_of_ne fun e => body.success ((idem (c.regs.get .rax)).symm.trans e)
  obtain ⟨t, run1, regs1, mem1, gs1, fs1, live1, rip1, zf⟩ := step1
  have pcBranch : t.rip.toNat = h.branch.pc := by rw [rip1, after_nat fitTest, atBranch]
  obtain ⟨d, branchOp⟩ : ∃ d, opAt h.branch = some (.jcc .e d) := by
    split at branch
    · exact ⟨_, by assumption⟩
    · contradiction
  let u : _root_.X86.Cpu := { t with rip := after h.branch }
  have run2 : run (h.branch :: h.pops ++
      [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]) t =
      run (h.pops ++
        [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]) u := by
    rw [List.cons_append, run_one branchOp pcBranch live1]
    congr 1
    simp only [_root_.X86.step, live1, (opAt_decode branchOp).2, Bool.false_eq_true, ↓reduceIte,
      next_eq pcBranch, _root_.X86.Cc.eval, zf]
    rfl
  let ys := h.pops.map fun q => (q, target q)
  have popSlices : ys.map Prod.fst = h.pops := by simp [ys, Function.comp_def]
  have popRegs : ys.map Prod.snd = h.pops.map target := by simp [ys, Function.comp_def]
  have pc3 : u.rip.toNat = h.branch.pc + h.branch.bytes.length := after_nat fitBranch
  have split : ∀ (ps tail : List Binary.Slice) (pc : Nat), Straight pc (ps ++ tail) →
      Straight pc ps ∧ Straight (stop pc ps) tail := by
    intro ps tail
    induction ps with
    | nil => exact fun _ s => ⟨trivial, s⟩
    | cons q ps ih =>
      intro pc s
      exact ⟨⟨s.1, s.2.1, (ih _ s.2.2).1⟩, (ih _ s.2.2).2⟩
  obtain ⟨straightPops, straightTail⟩ := split _ _ _ straightExit
  obtain ⟨m, run3, popped⟩ := UserSegment.pops ys
    [h.frame, h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]
    (by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      exact pops q hq)
    (popRegs ▸ nodup) (popRegs ▸ noStack) (by rw [popSlices]; exact straightPops) u live1 pc3
  rw [popSlices] at run3
  rw [popSlices] at popped
  rw [popRegs] at popped
  let rs := h.pops.map target
  have count_ : rs.length = h.pops.length := by simp [rs]
  have umem : u.mem = c.mem := mem1
  have ursp : u.regs.get .rsp = h.top a - BitVec.ofNat 64 (8 * h.words) := by
    change t.regs.get .rsp = _
    rw [regs1]
    exact body.rsp
  have restLt : h.rest < h.words := by unfold Handler.rest; omega
  have mrsp : m.regs.get .rsp = h.top a + slot h.rest := by
    rw [popped.rsp, ursp, count_, frame_addr _ short, Handler.rest]
    congr 2
    omega
  have loaded : ∀ j (hj : j < rs.length),
      m.regs.get rs[j] = c.mem.readSize .q (h.top a + slot (h.words - 1 - j)) := by
    intro j hj
    rw [popped.loaded j hj, umem, ursp, frame_addr _ (by omega)]
  obtain ⟨atFrame, fitFrame, atTramp, fitTramp, atPush, fitPush, atArg, fitArg, atPop, fitPop,
    atStack, fitStack, _⟩ := straightTail
  have pcm : m.rip.toNat = h.frame.pc := popped.rip.trans atFrame.symm
  rw [← atFrame] at fitFrame atTramp fitTramp atPush
  rw [← atFrame] at fitPush atArg fitArg atPop
  rw [← atFrame] at fitPop atStack fitStack
  rw [← atTramp] at fitTramp atPush fitPush atArg
  rw [← atTramp] at fitArg atPop fitPop atStack
  rw [← atTramp] at fitStack
  rw [← atPush] at fitPush atArg fitArg atPop
  rw [← atPush] at fitPop atStack fitStack
  rw [← atArg] at fitArg atPop fitPop atStack
  rw [← atArg] at fitStack
  rw [← atPop] at fitPop atStack fitStack
  rw [← atStack] at fitStack
  -- keep the kernel frame pointer, switch stacks
  let f1 : _root_.X86.Cpu := { m with
    regs := m.regs.set .rdi (m.regs.get .rsp), rip := after h.frame }
  have run4 : run (h.frame :: [h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack]) m =
      run [h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack] f1 := by
    rw [run_one frame pcm popped.live]
    congr 1
    simp only [_root_.X86.step, popped.live, (opAt_decode frame).2, Bool.false_eq_true,
      ↓reduceIte, next_eq pcm, _root_.X86.wellFormed2, _root_.X86.Operand.isMem, Bool.and_false,
      Bool.not_false, Bool.not_true]
    change ({ m with regs := m.regs.set .rdi (m.readOperand .q (after h.frame)
      (.reg .rsp false)), rip := after h.frame } : _root_.X86.Cpu) = f1
    rw [read_reg]
  have pcf1 : f1.rip.toNat = h.trampoline.pc := (after_nat fitFrame).trans atTramp.symm
  have mmem : m.mem = c.mem := popped.mem.trans umem
  let T := c.mem.readSize .q ((operand h.trampoline).addr c (after h.trampoline))
  have tramp : f1.mem.readSize .q ((operand h.trampoline).addr f1 (after h.trampoline)) = T := by
    rw [show f1.mem = c.mem from mmem, addr_absolute trampFree (s := f1) (t := c)
      (popped.gs.trans gs1) (popped.fs.trans fs1)]
  let f2 : _root_.X86.Cpu := { f1 with
    regs := f1.regs.set .rsp T, rip := after h.trampoline }
  have run5 : run [h.trampoline, h.pushStack, h.pushArg, h.popArg, h.popStack] f1 =
      run [h.pushStack, h.pushArg, h.popArg, h.popStack] f2 := by
    rw [load_step trampoline pcf1 popped.live, tramp]
  have pcf2 : f2.rip.toNat = h.pushStack.pc := (after_nat fitTramp).trans atPush.symm
  have rdi2 : f2.regs.get .rdi = h.top a + slot h.rest := by
    change ((m.regs.set .rdi (m.regs.get .rsp)).set .rsp T).get .rdi = _
    rw [X86.Regs.get_set_ne _ _ _ _ (by decide), X86.Regs.get_set_same, mrsp]
  have based : ∀ (e : Ea), e.base = some .rdi → e.index = none → e.seg = none →
      e.ripRel = false → ∀ (s : _root_.X86.Cpu) (nr : X86.Val),
      e.addr s nr = s.regs.get .rdi + e.disp := by
    intro e eb ei es er s nr
    rw [_root_.X86.Ea.addr_eq_segBase_add, es, _root_.X86.Cpu.segBase_none]
    simp only [_root_.X86.Ea.offset, er, eb, ei, Bool.false_eq_true, ↓reduceIte]
    exact (BitVec.zero_add _).trans (congrArg (· + e.disp) (BitVec.add_zero _))
  have userLt : h.userStack < h.words := Nat.lt_trans low restLt
  have userAddr : (h.top a + slot h.rest) + (operand h.pushStack).disp =
      h.top a + slot h.userStack := by
    have parts : 8 * (h.rest + 1) = 8 * (h.userStack + 1) + 8 * (h.rest - h.userStack) := by
      omega
    rw [disp1, slot, slot, BitVec.add_assoc, parts, BitVec.ofNat_add, BitVec.neg_add,
      BitVec.sub_add_cancel]
  let v := c.mem.readSize .q (h.top a + slot h.userStack)
  let f3 : _root_.X86.Cpu := { f2 with
    regs := f2.regs.set .rsp (T - 8), mem := c.mem.writeSize .q (T - 8) v, rip := after h.pushStack }
  have run6 : run [h.pushStack, h.pushArg, h.popArg, h.popStack] f2 =
      run [h.pushArg, h.popArg, h.popStack] f3 := by
    rw [push_step pushStack pcf2 popped.live]
    have sp : f2.regs.get .rsp = T := X86.Regs.get_set_same f1.regs .rsp T
    rw [sp, based _ base1 index1 seg1 rel1, rdi2, userAddr, show f2.mem = c.mem from mmem]
  have pcf3 : f3.rip.toNat = h.pushArg.pc := (after_nat fitPush).trans atArg.symm
  have rdi3 : f3.regs.get .rdi = h.top a + slot h.rest :=
    (X86.Regs.get_set_ne _ _ _ _ (by decide)).trans rdi2
  let w := c.mem.readSize .q (h.top a + slot h.rest)
  have clear : Save.Separate (h.top a + slot h.rest) (T - 8) :=
    ⟨body.apart.2, body.apart.1⟩
  let f4 : _root_.X86.Cpu := { f3 with
    regs := f3.regs.set .rsp (T - 8 - 8), mem := f3.mem.writeSize .q (T - 8 - 8) w
    rip := after h.pushArg }
  have run7 : run [h.pushArg, h.popArg, h.popStack] f3 = run [h.popArg, h.popStack] f4 := by
    rw [push_step pushArg pcf3 popped.live]
    have sp : f3.regs.get .rsp = T - 8 := X86.Regs.get_set_same f2.regs .rsp (T - 8)
    have read : f3.mem.readSize .q (h.top a + slot h.rest) = w := keep_word _ _ _ _ clear
    have addr : f3.regs.get .rdi + (operand h.pushArg).disp = h.top a + slot h.rest := by
      rw [rdi3, disp2]
      exact BitVec.add_zero _
    rw [sp, based _ base2 index2 seg2 rel2, addr, read]
  have pcf4 : f4.rip.toNat = h.popArg.pc := (after_nat fitArg).trans atPop.symm
  let f5 : _root_.X86.Cpu := { f4 with
    regs := (f4.regs.set .rsp (T - 8)).set .rdi w, rip := after h.popArg }
  have run8 : run [h.popArg, h.popStack] f4 = run [h.popStack] f5 := by
    rw [pop_step popArg pcf4 popped.live]
    have sp : f4.regs.get .rsp = T - 8 - 8 :=
      X86.Regs.get_set_same f3.regs .rsp (T - 8 - 8)
    have read : f4.mem.readSize .q (T - 8 - 8) = w := UserSegment.read_written ..
    rw [sp, read, BitVec.sub_add_cancel]
  have pcf5 : f5.rip.toNat = h.popStack.pc := (after_nat fitPop).trans atStack.symm
  have sp5 : f5.regs.get .rsp = T - 8 := by
    change ((f4.regs.set .rsp (T - 8)).set .rdi w).get .rsp = _
    rw [X86.Regs.get_set_ne _ _ _ _ (by decide), X86.Regs.get_set_same]
  have read5 : f5.mem.readSize .q (T - 8) = v := by
    change ((c.mem.writeSize .q (T - 8) v).writeSize .q (T - 8 - 8) w).readSize .q (T - 8) = v
    rw [keep_word _ _ _ _ (below T), UserSegment.read_written]
  let z : _root_.X86.Cpu := { f5 with
    regs := (f5.regs.set .rsp (T - 8 + 8)).set .rsp v, rip := after h.popStack }
  have run9 : run [h.popStack] f5 = some z := by
    rw [pop_step popStack pcf5 popped.live, sp5, read5]
    rfl
  refine ⟨z, ?_, ?_⟩
  · rw [run1, run2, run3, run4, run5, run6, run7, run8, run9]
  -- every register
  have resultGe : h.rest < h.result := by
    have := List.idxOf_lt_length_of_mem hasResult
    rw [show (h.pops.map target).length = h.pops.length from count_] at this
    unfold Handler.result Handler.rest
    omega
  have kernel : ∀ i < h.words, i ≠ h.result → ∀ o, (h.pushes.map source)[i]? = some o →
      ∃ q ∈ h.pushes, source q = o ∧
        c.mem.readSize .q (h.top a + slot i) = a2.readOperand .q (after q) o := by
    intro i lt ne o eq
    rw [body.kept i lt ne]
    exact valueAt i lt o eq
  have user : v = a.regs.get .rsp := by
    obtain ⟨q, hq, eq, got⟩ := kernel h.userStack userLt (by omega) _ userSource
    refine got.trans ?_
    change a2.mem.readSize .q ((operand (h.pushes[h.userStack]?.getD h.store)).addr a2 (after q)) = _
    rw [scratchAt q hq _ eq]
    exact UserSegment.read_written ..
  have arg : w = a.regs.get .rdi := by
    obtain ⟨q, _, _, got⟩ := kernel h.rest restLt (by omega) _ argSource
    rw [show w = _ from got, read_reg]
    exact others2 _ (by decide)
  intro r
  by_cases isStack : r = .rsp
  · subst r
    rw [ite_eq_right (by decide), ← user]
    exact X86.Regs.get_set_same (f5.regs.set .rsp (T - 8 + 8)) .rsp v
  have zr : z.regs.get r = f5.regs.get r := by
    change ((f5.regs.set .rsp (T - 8 + 8)).set .rsp v).get r = _
    rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack), X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack)]
  by_cases isArg : r = .rdi
  · subst r
    rw [zr, ite_eq_right (by decide), ← arg]
    exact X86.Regs.get_set_same (f4.regs.set .rsp (T - 8)) .rdi w
  have member : r ∈ rs := by
    rcases cover r (mem_registers r) with h' | h' | h'
    · exact absurd h' isStack
    · exact absurd h' isArg
    · exact h'
  have keep : z.regs.get r = m.regs.get r := by
    rw [zr]
    change ((f4.regs.set .rsp (T - 8)).set .rdi w).get r = _
    rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm isArg), X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack)]
    change ((((m.regs.set .rdi (m.regs.get .rsp)).set .rsp T).set .rsp (T - 8)).set .rsp
      (T - 8 - 8)).get r = _
    rw [X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack),
      X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack),
      X86.Regs.get_set_ne _ _ _ _ (Ne.symm isStack), X86.Regs.get_set_ne _ _ _ _ (Ne.symm isArg)]
  have hj : rs.idxOf r < rs.length := List.idxOf_lt_length_of_mem member
  have at_ : rs[rs.idxOf r] = r := List.getElem_idxOf hj
  have value := loaded _ hj
  rw [at_] at value
  rw [keep, value]
  by_cases isResult : r = .rax
  · subst r
    rw [ite_eq_left rfl]
    exact body.value
  rw [ite_eq_right isResult]
  have jlt : rs.idxOf r < h.pops.length := count_ ▸ hj
  have distinct : h.words - 1 - rs.idxOf r ≠ h.result := by
    intro eq
    have other := List.idxOf_lt_length_of_mem hasResult
    rw [show (h.pops.map target).length = h.pops.length from count_] at other
    unfold Handler.result at eq
    have same : rs.idxOf r = rs.idxOf .rax := by
      change _ = (h.pops.map target).idxOf .rax
      omega
    have back : rs[rs.idxOf .rax]'(List.idxOf_lt_length_of_mem hasResult) = .rax :=
      List.getElem_idxOf _
    simp only [← same, at_] at back
    exact isResult back
  have pair := paired _ jlt (by
    rw [show (h.pops.map target)[rs.idxOf r]? = some r from
      (List.getElem?_eq_getElem hj).trans (congrArg some at_)]
    exact fun eq => isResult (Option.some.inj eq))
  rw [show (h.pops.map target)[rs.idxOf r]? = some r from
    (List.getElem?_eq_getElem hj).trans (congrArg some at_), Option.map_some] at pair
  obtain ⟨q, _, _, got⟩ := kernel _ (by omega) distinct _ pair
  rw [got, read_reg]
  exact others2 _ isStack

namespace Handler

/-- The GS-base exchange, which changes no register in this frame. -/
def swapgs : List UInt8 := [0x0f, 0x01, 0xf8]

/-- Every handler byte outside the body: both sequences and the two gaps
next to the landing instruction and SYSRET. -/
def cuts (h : Handler) (l : Layout) : List Binary.Slice :=
  ⟨l.entry + 4, swapgs⟩ ::
    ⟨stop h.test.pc h.restore, swapgs ++ List.replicate 7 0x90⟩ :: (h.save ++ h.restore)

def Placed (h : Handler) (l : Layout) : Prop :=
  h.store.pc = l.entry + 7 ∧ stop h.test.pc h.restore + 10 = l.leave ∧
  ∀ q ∈ h.cuts l, TranslatedBlock.Maps l.space.kernel (fun _ => none)
    (BitVec.ofNat 64 q.pc).toNat (l.phys q.pc) q.bytes.length

def Text (h : Handler) (l : Layout) (ram : PhysicalMemory) : Prop :=
  ∀ q ∈ h.cuts l, Image.fetch ram (l.phys q.pc) q.bytes.length = q.bytes

open Solver.Binary.Artifact in
theorem loaded {h : Handler} {l : Layout} {f : File} {pi : Image.Image} {r : Solver.Binary.Artifact.Mapping}
    (phys : Image.parse f.bytes true = some pi) (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (bytes : ∀ q ∈ h.cuts l, r.base ≤ l.phys q.pc ∧
      l.phys q.pc + q.bytes.length ≤ r.base + r.len ∧
      f.slice (r.off + (l.phys q.pc - r.base)) q.bytes.length = q.bytes) :
    ∀ before, h.Text l (Image.load pi before) := by
  intro before q hq
  obtain ⟨low, high, slice⟩ := bytes q hq
  exact (fetch_slice pv pm (Image.load_loaded (Image.parse_check phys) before) low high).trans slice

/-- Kernel state just after the entry's GS exchange. Data memory and the
GS base are arbitrary; registers are those left by the trap. -/
def start (h : Handler) (b : Arch.X86.State) (data : X86.Mem) (gs : X86.Val) : _root_.X86.Cpu :=
  { (Arch.X86.syscall b).isa with
    rip := BitVec.ofNat 64 h.store.pc, mem := data, gsBase := gs, ms := none }

end Handler

/-- The register file at SYSRET is the output of the decoded exit, run on a
state which meets the body's frame obligation for the copied byte count. The
body state is existential and tied to no kernel execution; see
`Handled.iff_ready`. -/
def Handled (x : Context p c) (b : Arch.X86.State) (h : Handler) : Prop :=
  ∃ data gs saved body z, h.Stack (h.start b data gs) ∧
    UserSegment.run h.save (h.start b data gs) = some saved ∧
    h.Body (h.start b data gs) saved body (BitVec.ofNat 64 (x.copied b).done) ∧
    UserSegment.run h.restore body = some z ∧ x.regs = z.regs

theorem Handled.ready {x : Context p c} {b : Arch.X86.State} {h : Handler}
    (ok : h.Checked) (handled : Handled x b h) : Ready x b := by
  obtain ⟨data, gs, saved, body, z, stack, entry, frame, leave, regs⟩ := handled
  have small : h.store.pc < 2^64 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, straight, _⟩ := ok
    have := straight.2.1
    omega
  obtain ⟨saved', entry', after'⟩ := h.restores ok (h.start b data gs) rfl
    (by
      change (BitVec.ofNat 64 h.store.pc).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]) stack
  cases entry.symm.trans entry'
  obtain ⟨z', leave', restored⟩ := after' body _ frame
  cases leave.symm.trans leave'
  refine ⟨fun r ne => ?_, ?_⟩
  · rw [regs, restored r, ite_eq_right ne]
    rfl
  · rw [regs, restored, ite_eq_left rfl]

/-- Once one body state meeting the frame obligation exists, `Handled` says
no more than `Ready`. It must not be counted as evidence about the handler
body, which is not executed. -/
theorem Handled.iff_ready {x : Context p c} {b : Arch.X86.State} {h : Handler}
    (ok : h.Checked) {data : _root_.X86.Mem} {gs : _root_.X86.Val}
    {saved body : _root_.X86.Cpu} (stack : h.Stack (h.start b data gs))
    (entry : UserSegment.run h.save (h.start b data gs) = some saved)
    (frame : h.Body (h.start b data gs) saved body (BitVec.ofNat 64 (x.copied b).done)) :
    Handled x b h ↔ Ready x b := by
  refine ⟨Handled.ready ok, fun ready => ?_⟩
  have small : h.store.pc < 2^64 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, straight, _⟩ := ok
    have := straight.2.1
    omega
  obtain ⟨saved', entry', after'⟩ := h.restores ok (h.start b data gs) rfl
    (by
      change (BitVec.ofNat 64 h.store.pc).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]) stack
  cases entry.symm.trans entry'
  obtain ⟨z, leave, restored⟩ := after' body _ frame
  have same : ∀ r, x.regs.get r = z.regs.get r := by
    intro r
    rw [restored r]
    by_cases result : r = .rax
    · subst r
      rw [ite_eq_left rfl]
      exact ready.2
    · rw [ite_eq_right result]
      exact ready.1 r result
  refine ⟨data, gs, saved, body, z, stack, entry, frame, leave, ?_⟩
  generalize x.regs = u at same
  generalize z.regs = v at same
  cases u
  cases v
  rw [X86.Regs.mk.injEq]
  exact ⟨same .rax, same .rcx, same .rdx, same .rbx, same .rsp, same .rbp, same .rsi,
    same .rdi, same .r8, same .r9, same .r10, same .r11, same .r12, same .r13, same .r14,
    same .r15⟩

end Solver.EndToEnd.FullWrite
