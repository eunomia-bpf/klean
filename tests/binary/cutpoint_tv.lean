import Solver.Certificate.HeapInvariant
import Solver.Certificate.CutpointTV

/-! Index-based LLVM reduction against a pointer walk. The companion test
checks both definitions against fresh compiler output and installs the
whole function from the linked file. -/
open Klean.Llvm Solver.Certificate.LinkedValue Solver.Certificate.Translation
open Solver.Certificate.Translation.Symbolic Solver.Certificate.CutpointTV
namespace Reduction
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def indexLoop : Fn where
  name := "sum"
  params := [("0", .ptr), ("1", .i 64)]
  ret := .i 64
  blocks := [
    ⟨"entry", [⟨some "3", .icmp .eq 64 (.reg "1") (.int 64 0)⟩], .cbr (.reg "3") "4" "6"⟩,
    ⟨"4", [⟨some "5", .phi (.i 64) [(.int 64 0, "entry"), (.reg "11", "6")]⟩],
      .ret (some (.reg "5"))⟩,
    ⟨"6", [
      ⟨some "7", .phi (.i 64) [(.reg "12", "6"), (.int 64 0, "entry")]⟩,
      ⟨some "8", .phi (.i 64) [(.reg "11", "6"), (.int 64 0, "entry")]⟩,
      ⟨some "9", .gep (.i 64) (.reg "0") [⟨.i 64, .reg "7"⟩]⟩,
      ⟨some "10", .load (.i 64) (.reg "9") 0⟩,
      ⟨some "11", .binop .add {} 64 (.reg "10") (.reg "8")⟩,
      ⟨some "12", .binop .add { nuw := true } 64 (.reg "7") (.int 64 1)⟩,
      ⟨some "13", .icmp .eq 64 (.reg "12") (.reg "1")⟩], .cbr (.reg "13") "4" "6"⟩]

def code : Chunks :=
  [[49,192], [72,133,246], [116,21], [102,15,31,132,0,0,0,0,0],
   [72,3,7], [72,131,199,8], [72,255,206], [117,244], [195]]

def graph : Solver.Binary.Graph := [
  (0x401000, .user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
  (0x401002, .user ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩),
  (0x401005, .user ⟨.jcc .e 21, 2⟩),
  (0x401007, .user ⟨.nop (some (.mem { base := some .rax, index := some .rax })), 9⟩),
  (0x401010, .user ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi }), 3⟩),
  (0x401013, .user ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩),
  (0x401017, .user ⟨.un .dec .q (.reg .rsi), 3⟩),
  (0x40101a, .user ⟨.jcc .ne 0xfffffffffffffff4, 2⟩),
  (0x40101c, .user ⟨.ret, 1⟩)]

theorem decoded : Solver.Binary.lift (Solver.Binary.layout 0x401000 code) = some graph := by
  decide +kernel

def old (r : Rt) (n : String) := ((r.get n).bind Scalar.concrete).getD 0
def remaining (a : X86.Cpu) := (a.regs.get .rsi).toNat

/-- At a backedge, rdi = base + 8*i, rsi = len - i, rax = sum.
The guard discharges the unsigned no-wrap flag on the index increment. -/
def plan : Plan where
  pc := 0x401010
  header := indexLoop.blocks[2]!
  latch := "6"
  countdown := some remaining
  guard a r := decide (0 < remaining a) && decide (old r "12" + remaining a < 2^64)
  regs a r :=
    let i := old r "12"
    [("13", .word (old r "13")), ("12", .word i), ("11", .word (a.regs.get .rax).toNat),
     ("10", .word (old r "10")), ("9", .word (old r "9")), ("8", .word (old r "8")),
     ("7", .word (old r "7")), ("3", .word (old r "3")),
     ("0", .word (Load.external (a.regs.get .rdi - BitVec.ofNat 64 i * 8))),
     ("1", .word (i + remaining a))]

theorem establish : Entry indexLoop 0x401000 graph plan := by
  intro a
  tv_reduce
  all_goals cutpoint_arith

theorem preserve : Back indexLoop graph plan := by
  intro a r
  tv_reduce
  all_goals cutpoint_arith

theorem linked {file} (link : Installed file indexLoop 0x401000 code) :
    Universal file indexLoop 0x401000 code false (some remaining) :=
  validate (p := plan) link decoded establish preserve

/-- All byte arrays, base addresses and machine-word lengths, including zero.
The countdown excludes a divergent prefix. The return includes the fetched
RET and the complete shared-load SSA execution. -/
def AllArrays (file : Solver.Binary.Artifact.File) : Prop :=
    ∃ img, Solver.Machine.Image.parse file.bytes false = some img ∧
    ∀ (arr : X86.Mem) (len base : X86.Val) (cpu : X86.Cpu),
    let a := { start cpu 0x401000 with
      mem := arr, regs := (cpu.regs.set .rdi base).set .rsi len }
    X86.canonical (Modular.dst a) = true →
    ∃ x, Effect.enter indexLoop [Load.external base, len.toNat] { mem := Mem.empty } = some x ∧
      ∀ before, ∃ b y nb ns, Path (Solver.Machine.Image.load img before) a x b y nb ns ∧
        Post a 64 b y ∧ Refines (Solver.Machine.Image.load img before) a x 64

theorem reduction {file} (link : Installed file indexLoop 0x401000 code) : AllArrays file := by
  obtain ⟨_, img, parsed, run⟩ := linked link
  refine ⟨img, parsed, fun arr len base cpu => ?_⟩
  intro a canon
  obtain ⟨x, enter, all⟩ := run a rfl rfl canon
  have args : Solver.Certificate.CutpointTV.inputs false indexLoop a = [Load.external base, len.toNat] := by
    change [Load.external (BitVec.ofNat 64 base.toNat), maskU 64 len.toNat] = _
    simp [maskU, wordMod]
  rw [args] at enter
  refine ⟨x, enter, fun before => ?_⟩
  obtain ⟨b, y, nb, ns, path, result⟩ := all before (len.toNat + 1)
  refine ⟨b, y, nb, ns, path, result.resolve_right fun h => ?_⟩
  have bad : remaining b + (len.toNat + 1) = len.toNat := h.2.2.2 remaining rfl
  omega

#print axioms reduction
end Reduction

namespace HList
open Solver.Certificate Solver.Core
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def scan : Block :=
  ⟨"3", [
    ⟨some "4", .phi (.i 64) [(.reg "1", "entry"), (.reg "10", "3")]⟩,
    ⟨some "5", .phi .ptr [(.reg "0", "entry"), (.reg "6", "3")]⟩,
    ⟨some "6", .load .ptr (.reg "5") 0⟩,
    ⟨some "7", .icmp .eq .ptr (.reg "6") .null⟩,
    ⟨some "8", .icmp .eq 64 (.reg "4") (.int 64 0)⟩,
    ⟨some "9", .select (.reg "7") (.i 1) (.int 64 1) (.reg "8")⟩,
    ⟨some "10", .binop .add {} 64 (.reg "4") (.int 64 (-1))⟩],
    .cbr (.reg "9") "11" "3"⟩

def fn_seq_hlist_start : Fn :=
  { name := "seq_hlist_start", params := [("0", .ptr), ("1", .i 64)], ret := .ptr
    blocks := [⟨"entry", [], .br "3"⟩, scan, ⟨"11", [], .ret (some (.reg "6"))⟩] }

/-- Shared and local memory agree on every next field in the representation. -/
def Backing (h : Heap) (m : Mem) (bytes : X86.Mem) :=
  ∀ p q r, h.load 1 p = some (q, r) →
    p < 2^64 ∧ p % 8 = 0 ∧
    (∃ raw, m.loadLE (blockOf p) (ofsOf p) 8 = some raw ∧
      m.hasPoison (blockOf p) (ofsOf p) 8 = false ∧ maskU 64 raw = q) ∧
    maskU 64 (bytes.readN (BitVec.ofNat 64 p) 8).toNat = q

abbrev Returns (bytes : X86.Mem) (v : Nat) (x : Effect.Control) :=
  ∀ u, SSA.control u = x → MustReach (Load.src bytes).edge
    (fun t => ∃ w, SSA.control t = .halted (.word w) ∧ maskU 64 w = v) u

private theorem follow {bytes v x n}
    (ok : read bytes "3" "3" (Returns bytes v) n x) : Returns bytes v x := by
  obtain ⟨y, _, rest, _, run⟩ := read_sound ok
  intro u start
  obtain ⟨t, done, path⟩ := run u start
  have final := rest t done
  clear done start run
  generalize List.replicate _ Label.tau = tr at path
  induction path with
  | refl => exact final
  | step edge _ ih =>
    refine .next ⟨_, _, edge⟩ ?_
    rintro _ ⟨_, other⟩
    cases Load.deterministic bytes _ _ _ _ _ edge other
    exact ih final

def prev (p i : Nat) (old : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) (m : Mem) : Rt :=
  match old with
  | none => (entryState fn_seq_hlist_start [p, i] { mem := m }).arrive "entry"
  | some (a,b,c,d,e,f,g) =>
    { mem := m, args := [a,b], pred := "3", regs :=
      [("10", .word i), ("9", .word c), ("8", .word d), ("7", .word e),
       ("6", .word p), ("5", .word f), ("4", .word g), ("0", .word a), ("1", .word b)] }

def dec (i : Nat) := maskU 64 (18446744073709551615 + (BitVec.ofNat 64 i).toNat)

def saved (p i q : Nat) (old : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  let a := (old.map Prod.fst).getD p
  let b := (old.map (fun t => t.2.1)).getD i
  let z := if q == 0 then 1 else 0
  let l := if maskU 64 i == 0 then 1 else 0
  some (a,b,if maskU 1 z != 0 then 1 else l,l,z,p,i)

def atScan (s : Rt) := Effect.Control.running ⟨fn_seq_hlist_start, scan, s⟩

def stop (q i : Nat) :=
  let z := if q == 0 then 1 else 0
  let l := if maskU 64 i == 0 then 1 else 0
  maskU 1 (if maskU 1 z != 0 then 1 else l) != 0

private theorem one {p i q v old} {bytes : X86.Mem}
    (load : maskU 64 (bytes.readN (BitVec.ofNat 64 p) 8).toNat = q)
    (exit : stop q i = true → maskU 64 q = v)
    (more : stop q i = false →
      Returns bytes v (atScan (prev q (dec i) (saved p i q old) Mem.empty))) :
    Returns bytes v (atScan (prev p i old Mem.empty)) := by
  apply follow (n := 9)
  subst q
  have done : stop (maskU 64 (bytes.readN (BitVec.ofNat 64 p) 8).toNat) i = true →
      Returns bytes v (.halted (.word (maskU 64 (bytes.readN (BitVec.ofNat 64 p) 8).toNat))) :=
    fun h _ eq => .done ⟨_, eq, exit h⟩
  cases old <;>
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      (fun h => ⟨rfl, trivial, done h⟩), fun h => ⟨rfl, more h⟩⟩

private theorem loop {h : Heap} {m bytes p n i v old}
    (mem : Backing h m bytes) (rep : ListRep 1 h p (n+1))
    (run : runFn fn_seq_hlist_start (n+2) (prev p i old m) "3" = some (.word v)) :
    Returns bytes (maskU 64 v) (atScan (prev p i old Mem.empty)) := by
  induction n generalizing p i old <;> cases rep with
  | @cons _ q r _ _ load _ tail =>
    obtain ⟨_, _, ⟨raw, fetch, clean, val⟩, shared⟩ := mem _ _ _ load
    have step (fuel : Nat) :
        runFn fn_seq_hlist_start (fuel+1) (prev p i old m) "3" =
        runFn fn_seq_hlist_start fuel (prev q (dec i) (saved p i q old) m)
          (if stop q i then "11" else "3") := by
      let s := prev p i old m
      let t := { s.set "4" (.word i) with phiRegs := some s.regs }
      let u := t.set "5" (.word p)
      have a : applyInstr (prev p i old m) (some "4") (.phi (.i 64) [(.reg "1", "entry"), (.reg "10", "3")]) =
          some t := by cases old <;> rfl
      have b : applyInstr t (some "5") (.phi .ptr [(.reg "0", "entry"), (.reg "6", "3")]) =
          some u := by cases old <;> rfl
      have c : applyInstr u (some "6") (.load .ptr (.reg "5") 0) =
          some (u.set "6" (.word q)) := by
        change (s.mem.loadLE (blockOf p) (ofsOf p) 8).bind (fun x =>
          some (u.set "6" (if s.mem.hasPoison (blockOf p) (ofsOf p) 8
            then .poison else .word (maskU 64 x)))) = _
        rw [show s.mem = m by cases old <;> rfl, fetch]
        simp only [Option.bind_some, clean, Bool.false_eq_true, ite_false, val]
      have found : fn_seq_hlist_start.blocks.find? (fun b => b.label == "3") = some scan := rfl
      rw [runFn, found, show dec i = maskU 64 ((BitVec.ofNat 64 i).toNat + 18446744073709551615)
        from congrArg (maskU 64) (Nat.add_comm ..)]
      simp only [Option.bind_eq_bind, Option.bind_some, scan, runBlock, List.foldl, a, b, c]
      cases old <;> rfl
    rw [step] at run
    apply one shared
    · intro last
      rw [ite_eq_left last] at run
      have eq : some (Scalar.word q) = some (.word v) := by cases old <;> exact run
      cases eq
      rfl
    · intro again
      rw [ite_eq_right (by simp [again])] at run
      first
      | solve_by_elim
      | cases tail
        exact False.elim (Bool.noConfusion (show true = false from again))

/-- The local LLVM run and the fetched return select the same suffix.
The length excludes the sentinel. No fitting assumption on n or relation
between the index and n is required. -/
def Traversal (file : Solver.Binary.Artifact.File) (pc : Nat) :=
  ∀ (n : Nat) (h : Heap) (m : Mem) (a : X86.Cpu),
  let p := (a.regs.get .rdi).toNat
  let i := (a.regs.get .rsi).toNat
  a.stopped = false → a.rip.toNat = pc → X86.canonical (Modular.dst a) = true →
  ListRep 1 h p (n+1) → Backing h m a.mem →
  ∃ img x, Solver.Machine.Image.parse file.bytes false = some img ∧
    Effect.enter fn_seq_hlist_start [p, i] { mem := Mem.empty } = some x ∧
    ∀ before, ∃ b y nb ns,
      Path (Solver.Machine.Image.load img before) a x b y nb ns ∧ Post a 64 b y ∧
      Refines (Solver.Machine.Image.load img before) a x 64 ∧
      runEntry fn_seq_hlist_start (n+3) [p, i] { mem := m } = some (b.regs.get .rax).toNat ∧
      ListRep 1 h (b.regs.get .rax).toNat (n - maskU 64 i)

theorem seq_hlist_start_binary {file pc code}
    (sim : Universal file fn_seq_hlist_start pc code true none)
    (traverse : ∀ {h p n}, ListRep 1 h p (n+1) → ∀ i m bytes, Backing h m bytes →
      ∃ v, runEntry fn_seq_hlist_start (n+3) [p, i] { mem := m } = some v ∧
        ListRep 1 h v (n - maskU 64 i)) :
    Traversal file pc := by
  intro n h m a p i live rip canon rep mem
  obtain ⟨v, run, suffix⟩ := traverse rep i m _ mem
  have fits : maskU 64 v = v := by
    generalize n - maskU 64 i = k at suffix
    cases suffix with
    | nil => rfl
    | cons _ load => exact Nat.mod_eq_of_lt (mem _ _ _ load).1
  have args : Solver.Certificate.CutpointTV.inputs true fn_seq_hlist_start a = [p, i] := by
    change [maskU 64 p, maskU 64 i] = _
    simp only [p, i, maskU, BitVec.toNat_mod_cancel]
  have total : ∀ x, Effect.enter fn_seq_hlist_start
      (Solver.Certificate.CutpointTV.inputs true fn_seq_hlist_start a) { mem := Mem.empty } =
        some x → Returns a.mem v x := by
    rw [args]
    intro x enter
    have step : runFn fn_seq_hlist_start (n+2) (prev p i none m) "3" = some (.word v) := by
      change (runFn fn_seq_hlist_start (n+2) (prev p i none m) "3").bind Scalar.concrete =
        some v at run
      cases hrun : runFn fn_seq_hlist_start (n+2) (prev p i none m) "3" with
      | none => rw [hrun] at run; contradiction
      | some w =>
        rw [hrun] at run
        cases w with
        | poison => contradiction
        | word w => exact congrArg (Option.some ∘ Scalar.word) (Option.some.inj run)
    have next := loop mem rep step
    rw [fits] at next
    cases enter
    intro u start
    have edge : (Load.src a.mem).step u .tau (SSA.set u (atScan (prev p i none Mem.empty))) :=
      .tau _ _ _ start rfl
    refine .next ⟨_, _, edge⟩ ?_
    rintro t ⟨_, other⟩
    cases Load.deterministic a.mem _ _ _ _ _ edge other
    exact next _ (by simp [SSA.control, SSA.set, Effect.setControl])
  obtain ⟨img, x, parsed, enter, all⟩ := sim.transfer (P := (· = v)) live rip canon total
  rw [args] at enter
  refine ⟨img, x, parsed, enter, fun before => ?_⟩
  obtain ⟨b, y, nb, ns, path, post, ref, value⟩ := all before
  change maskU 64 (b.regs.get .rax).toNat = v at value
  simp only [maskU, BitVec.toNat_mod_cancel] at value
  exact ⟨b, y, nb, ns, path, post, ref, value.symm ▸ run, value.symm ▸ suffix⟩

#print axioms seq_hlist_start_binary
end HList
