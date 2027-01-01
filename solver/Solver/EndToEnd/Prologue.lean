import Solver.EndToEnd.LinkedBlock
import Solver.Binary.Decode

/-! Sequential execution from a function entry through the first direct
call. The frame is computed before replay. All instruction fetches and
data accesses share the same memory, including reads of earlier saves. -/
namespace Solver.EndToEnd.Prologue
open Solver.Core Solver.Isa.Jit X86
open LinkedBlock (Block State cpu code install entry mirror cpu_install code_install)
open Solver.Isa.Jit.Expansion.X64 (fetch fetch_append)

inductive Action where
  | plain (a : LinkedBlock.Action)
  | push (src : Operand)
  | reserve (bytes : Val)
  | call (disp : Val)

def Action.op : Action → Op
  | .plain a => a.op
  | .push src => .push .q src
  | .reserve n => .bin .sub .q (.reg .rsp) (.imm n)
  | .call d => .call (.rel d)

def Action.cost : Action → Nat
  | .plain _ => 0
  | .reserve n => n.toNat
  | .push _ | .call _ => 8

def Action.branch : Action → Option Val
  | .call d => some d
  | _ => none

def plainOK : LinkedBlock.Action → Bool
  | .landing => true
  | .mov _ d _ | .alu _ _ d _ | .lea _ d _ => decide (d ≠ .rsp)
  | _ => false

def Action.valid (a : Action) (next : Val) : Bool :=
  match a with
  | .plain b => !b.op.lockIllegal && plainOK b
  | .push _ => !a.op.lockIllegal
  | .reserve n => n.toNat < 2^31
  | .call d => canonical (next + d)

def decode (bs : Bytes) : Option Action := do
  if bs == [0xf3, 0x0f, 0x1e, 0xfa] then return .plain .landing
  let some (.user i) := Solver.Binary.decode (bs.map UInt8.ofBitVec) | none
  match i.op with
  | .mov z (.reg d false) src => return .plain (.mov z d src)
  | .bin .sub .q (.reg .rsp false) (.imm n) => return .reserve n
  | .bin k z (.reg d false) src => return .plain (.alu z k d src)
  | .lea z d ea => return .plain (.lea z d ea)
  | .push .q src => return .push src
  | .call (.rel d) => return .call d
  | _ => none

structure Summary where
  depth : Nat
  target : Val
  resume : Val
  deriving DecidableEq

def scan (pc : Val) : Block → Option Summary
  | [] => none
  | x :: xs => do
    let a ← decode x
    let next := pc + BitVec.ofNat 64 x.length
    guard (a.valid next)
    match a.branch with
    | some d =>
      guard xs.isEmpty
      return ⟨a.cost, next + d, next⟩
    | none =>
      let r ← scan next xs
      return { r with depth := r.depth + a.cost }

def sp (c : Cpu) := (c.regs.get .rsp).toNat

def Outside (lo hi : Nat) (x : Val) := x.toNat < lo ∨ hi ≤ x.toNat

def Frame (lo hi : Nat) (c t : Cpu) : Prop :=
  ∀ x, Outside lo hi x → t.mem.read x = c.mem.read x

private theorem write_frame (m : Mem) (v a x : Val) (n : Nat)
    (bound : a.toNat + n < 2^64) (sep : Outside a.toNat (a.toNat + n) x) :
    (m.writeN a v n).read x = m.read x := by
  unfold Outside at sep
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    have inc : (a + 1).toNat = a.toNat + 1 :=
      BitVec.toNat_add_of_lt (by change a.toNat + 1 < 2^64; omega)
    have ne : x ≠ a := by rintro rfl; omega
    rw [Mem.writeN, ih, Mem.read_write_ne _ _ _ _ ne] <;> omega

private theorem push_effect (c : Cpu) (v pc : Val) (room : 8 ≤ sp c) :
    let t := (c.push .q v).setRip pc
    sp t + 8 = sp c ∧ Frame (sp t) (sp c) c t ∧
    t.readMem .q (t.regs.get .rsp) = v := by
  have sub : (c.regs.get .rsp - 8).toNat + 8 = sp c := by
    rw [BitVec.toNat_sub_of_le (show (8 : Val) ≤ c.regs.get .rsp from BitVec.le_def.mpr room)]
    exact Nat.sub_add_cancel room
  refine ⟨sub, ?_, ?_⟩
  · intro x sep
    apply write_frame
    · change (c.regs.get .rsp - 8).toNat + 8 < 2^64
      rw [sub]
      exact BitVec.isLt _
    · change Outside _ ((c.regs.get .rsp - 8).toNat + 8) x
      rw [sub]
      exact sep
  · exact Solver.Machine.Arch.X86.readBack ..

private theorem plain_sp (a : LinkedBlock.Action) (n : Nat) (c : Cpu)
    (live : c.stopped = false) (legal : a.op.lockIllegal = false) (ok : plainOK a = true) :
    sp (a.run n c) = sp c := by
  simp only [LinkedBlock.Action.run, X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases a with
  | landing => rfl
  | exit | jump => contradiction
  | alu z k d src =>
    have ne : d ≠ .rsp := by simpa [plainOK] using ok
    cases k <;> first | rfl | exact congrArg BitVec.toNat (Regs.get_set_ne _ _ _ _ ne)
  | mov z d src | lea z d src =>
    have ne : d ≠ .rsp := by simpa [plainOK] using ok
    exact congrArg BitVec.toNat (Regs.get_set_ne _ _ _ _ ne)

def Action.run (a : Action) (n : Nat) (c : Cpu) := X86.step ⟨a.op, n⟩ c

theorem Action.effect (a : Action) (n : Nat) (c : Cpu) (live : c.stopped = false)
    (ok : a.valid (c.rip + BitVec.ofNat 64 n) = true) (room : a.cost ≤ sp c) :
    let t := a.run n c
    let next := c.rip + BitVec.ofNat 64 n
    sp t + a.cost = sp c ∧ Frame (sp t) (sp c) c t ∧ t.stopped = false ∧
    match a.branch with
    | none => t.rip = next
    | some d => t.rip = next + d ∧ t.readMem .q (t.regs.get .rsp) = next := by
  cases a with
  | plain b =>
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true'] at ok
    have h : b.terminal = false := by cases b <;> simp_all [plainOK, LinkedBlock.Action.terminal]
    obtain ⟨mem, f⟩ := b.frame n c live ok.1
    exact ⟨plain_sp b n c live ok.1 ok.2, fun x _ => congrArg (fun m : Mem => m.read x) mem,
      (f h).2, (f h).1⟩
  | push src =>
    have legal : (Op.push .q src).lockIllegal = false := by simpa [valid, op] using ok
    simp only [run, op, X86.step, live, legal, Bool.false_eq_true, ite_false, branch]
    have h := push_effect c (c.readOperand .q (c.rip + BitVec.ofNat 64 n) src)
      (c.rip + BitVec.ofNat 64 n) room
    exact ⟨h.1, h.2.1, live, rfl⟩
  | call d =>
    change canonical (c.rip + BitVec.ofNat 64 n + d) = true at ok
    simp only [run, op, X86.step, live, branch, ok]
    have h := push_effect c (c.rip + BitVec.ofNat 64 n) (c.rip + BitVec.ofNat 64 n + d) room
    exact ⟨h.1, h.2.1, live, rfl, h.2.2⟩
  | reserve v =>
    simp only [run, op, X86.step, live, branch]
    refine ⟨?_, fun _ _ => rfl, live, rfl⟩
    change ((c.setReg .q .rsp (Flags.subResult .q (c.getReg .q .rsp)
      (Value.trunc .q v))).regs.get .rsp).toNat + v.toNat = sp c
    simp only [Cpu.setReg, Cpu.getReg, Flags.subResult, Value.trunc_q, Value.writeView,
      Bool.false_eq_true, ite_false, Regs.get_set_same]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr room)]
    exact Nat.sub_add_cancel room

structure Goal where
  lo : Nat
  hi : Nat
  target : Val
  resume : Val

def Separate (g : Goal) (pc : Val) (n : Nat) : Prop :=
  ∀ j, j < n → Outside g.lo g.hi (pc + BitVec.ofNat 64 j)

def Finished (g : Goal) (c : Cpu) : Prop :=
  sp c = g.lo ∧ c.rip = g.target ∧ c.readMem .q (c.regs.get .rsp) = g.resume

def Ready (g : Goal) (c : Cpu) (xs : Block) : Prop :=
  c.stopped = false ∧ sp c ≤ g.hi ∧
  if xs = [] then Finished g c else
    (∃ n, scan c.rip xs = some ⟨n, g.target, g.resume⟩ ∧ sp c = g.lo + n) ∧
    Separate g c.rip xs.flatten.length ∧ fetch c.mem c.rip xs.flatten.length = xs.flatten

private theorem scanned {pc : Val} {x : Bytes} {xs : Block} {r : Summary}
    (h : scan pc (x :: xs) = some r) :
    ∃ a, decode x = some a ∧
    let next := pc + BitVec.ofNat 64 x.length
    a.valid next = true ∧
    match a.branch with
    | some d => xs = [] ∧ r = ⟨a.cost, next + d, next⟩
    | none => ∃ k, scan next xs = some k ∧ r = { k with depth := k.depth + a.cost } := by
  cases hd : decode x with
  | none => simp [scan, hd] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    by_cases ok : a.valid (pc + BitVec.ofNat 64 x.length) = true
    · refine ⟨ok, ?_⟩
      cases hb : a.branch with
      | some d =>
        cases xs <;> simp [guard, scan, hd, ok, hb] at h <;> try contradiction
        exact ⟨rfl, h.symm⟩
      | none =>
        cases hs : scan (pc + BitVec.ofNat 64 x.length) xs with
        | none => simp [guard, scan, hd, ok, hb, hs] at h
        | some k =>
          simp [guard, scan, hd, ok, hb, hs] at h
          exact ⟨k, rfl, h.symm⟩
    · simp [guard, scan, hd, ok] at h; contradiction

theorem advance {g : Goal} {c : Cpu} {x : Bytes} {xs : Block}
    (ok : Ready g c (x :: xs)) :
    ∃ a, decode x = some a ∧ fetch c.mem c.rip x.length = x ∧
      Ready g (a.run x.length c) xs ∧ Frame g.lo g.hi c (a.run x.length c) := by
  simp only [Ready, List.cons_ne_nil, ite_false, List.flatten_cons, List.length_append,
    fetch_append] at ok
  obtain ⟨live, upper, ⟨n, sc, depth⟩, sep, bytes⟩ := ok
  obtain ⟨front, back⟩ := List.append_inj bytes (by simp [fetch])
  obtain ⟨a, hd, valid, result⟩ := scanned sc
  have room : a.cost ≤ n := by
    cases h : a.branch <;> rw [h] at result
    · obtain ⟨k, _, eq⟩ := result
      have := congrArg Summary.depth eq
      simp only at this
      omega
    · exact Nat.le_of_eq (congrArg Summary.depth result.2).symm
  let t := a.run x.length c
  obtain ⟨move, frame, running, pc⟩ := a.effect x.length c live valid (by omega)
  change sp t + a.cost = sp c at move
  have keep : Frame g.lo g.hi c t := by
    intro addr safe
    apply frame
    change Outside (sp t) (sp c) addr
    unfold Outside at *
    omega
  refine ⟨a, hd, front, ⟨running, show sp t ≤ g.hi by omega, ?_⟩, keep⟩
  cases h : a.branch <;> rw [h] at pc result
  · obtain ⟨k, path, eq⟩ := result
    have ne : xs ≠ [] := by rintro rfl; simp [scan] at path
    rw [ite_eq_right ne]
    have rest : Separate g (c.rip + BitVec.ofNat 64 x.length) xs.flatten.length := by
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact sep _ (by omega)
    simp only [Summary.mk.injEq] at eq
    refine ⟨⟨k.depth, ?_, show sp t = g.lo + k.depth by omega⟩, by rw [pc]; exact rest, ?_⟩
    · rw [pc, eq.2.1, eq.2.2]; exact path
    · rw [pc]
      refine Eq.trans ?_ back
      apply List.map_congr_left
      exact fun j hj => keep _ (rest j (List.mem_range.mp hj))
  · obtain ⟨rfl, eq⟩ := result
    simp only [Summary.mk.injEq] at eq
    rw [ite_eq_left rfl]
    exact ⟨show sp t = g.lo by omega, pc.1.trans eq.2.1.symm, pc.2.trans eq.2.2.symm⟩

variable {p : Platform}

/-- Decode failure permits arbitrary successors. On the concrete side
only the proposed length is available to fetch. -/
def machine (p : Platform) (i : CpuId) (concrete : Bool) :
    MachineSemantics (LinkedBlock.platform p) where
  step s l t := l = .tau ∧ match code s i with
    | [] => False
    | x :: xs =>
      let c := cpu s i
      match decode (if concrete then fetch c.mem c.rip x.length else x) with
      | none => True
      | some a => t = install s i (a.run x.length c) xs

def Good (g : Goal) (s : State p) (i : CpuId) :=
  Ready g (cpu s i) (code s i) ∧ s.memory = mirror (cpu s i).mem

def Preserves (g : Goal) (i : CpuId) (s t : State p) :=
  Frame g.lo g.hi (cpu s i) (cpu t i) ∧
  ∀ x : UInt64, Outside g.lo g.hi x.toBitVec → t.memory x = s.memory x

theorem progress {g : Goal} {s : State p} {i : CpuId} (ok : Good g s i) (more : code s i ≠ []) :
    ∃ t, (∀ l u, (machine p i true).step s l u ↔ l = .tau ∧ u = t) ∧
      (machine p i false).step s .tau t ∧ Good g t i ∧ Preserves g i s t ∧
      code t i = (code s i).tail := by
  obtain ⟨ready, ram⟩ := ok
  cases h : code s i with
  | nil => contradiction
  | cons x xs =>
    rw [h] at ready
    obtain ⟨a, d, front, next, frame⟩ := advance ready
    refine ⟨install s i (a.run x.length (cpu s i)) xs, ?_, ?_, ?_, ?_, ?_⟩
    · simp [machine, h, front, d]
    · simp [machine, h, d]
    · simp only [Good, code_install, cpu_install]
      exact ⟨next, rfl⟩
    · simp only [Preserves, cpu_install]
      exact ⟨frame, fun x safe => by rw [ram]; exact congrArg UInt8.ofBitVec (frame _ safe)⟩
    · simp

def simulation (p : Platform) (i : CpuId) (g : Goal) :
    ForwardSim (machine p i true) (machine p i false) some where
  rel s t := Good g s i ∧ s = t
  sim := by
    rintro s l t _ ⟨ok, rfl⟩ step
    have ne : code s i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨u, det, lifted, next, _⟩ := progress ok ne
    obtain ⟨rfl, rfl⟩ := (det l t).mp step
    exact ⟨_, Steps.single lifted, next, rfl⟩

def contract (p : Platform) (i : CpuId) (g : Goal) : Contract (LinkedBlock.platform p) where
  pre s := Good g s i
  post s := Good g s i
  rely _ _ := True
  guarantee := Preserves g i
  traceSafe _ := True

theorem verified {s : State p} {i : CpuId} {g : Goal} (ok : Good g s i) :
    ContractSatisfied (machine p i true) s (contract p i g) := by
  have inv : ∀ u, Reachable (machine p i true) s u → Good g u i := by
    refine Reachable.invariant_induction (Inv := fun u => Good g u i) ok ?_
    intro u l t good step
    have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨_, det, _, next, _⟩ := progress good ne
    exact (det l t |>.mp step).2.symm ▸ next
  refine ⟨ok, ?_, inv, fun _ _ _ => trivial⟩
  intro u l t reach step
  have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
  obtain ⟨_, det, _, _, frame, _⟩ := progress (inv u reach) ne
  obtain ⟨_, rfl⟩ := (det l t).mp step
  exact frame

theorem complete {s : State p} {i : CpuId} {g : Goal} (ok : Good g s i) :
    ∃ t, Steps (machine p i true) s (List.replicate (code s i).length .tau) t ∧
      code t i = [] ∧ Finished g (cpu t i) ∧ Preserves g i s t := by
  generalize h : code s i = xs
  induction xs generalizing s with
  | nil =>
    have ready := ok.1
    simp only [Ready, h, ite_true] at ready
    exact ⟨s, .refl _, h, ready.2.2, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨u, det, _, next, f, eq⟩ := progress ok (by simp [h])
    obtain ⟨t, path, done, finish, rest⟩ := ih next (by rw [eq, h]; rfl)
    rw [List.length_cons, List.replicate_succ]
    exact ⟨t, .step ((det _ _).mpr ⟨rfl, rfl⟩) path, done, finish,
      fun a ha => (rest.1 a ha).trans (f.1 a ha), fun a ha => (rest.2 a ha).trans (f.2 a ha)⟩

def Summary.goal (r : Summary) (top : Nat) : Goal :=
  ⟨top - r.depth, top, r.target, r.resume⟩

def Fits (pc len : Nat) (r : Summary) (top : Nat) : Prop :=
  r.depth ≤ top ∧ top < 2^64 ∧ (top ≤ pc ∨ pc + len ≤ top - r.depth)

instance (pc len : Nat) (r : Summary) (top : Nat) : Decidable (Fits pc len r top) := by
  unfold Fits
  infer_instance

def Closed (pc : Nat) (xs : Block) (r : Summary) : Prop :=
  (∃ top, Fits pc xs.flatten.length r top) ∧
  ∀ (p : Platform) (s : State p) (i : CpuId),
    let top := sp (cpu s i)
    let g := r.goal top
    let start := entry s i pc xs
    let trace := List.replicate xs.length Label.tau
    Fits pc xs.flatten.length r top →
    ContractSatisfied (machine p i true) start (contract p i g) ∧
    ∃ t, Steps (machine p i true) start trace t ∧
      Steps (machine p i false) start trace t ∧ code t i = [] ∧
      Finished g (cpu t i) ∧ Preserves g i start t

def accept (pc : Nat) (xs : Block) (r : Summary) : Bool :=
  decide (pc + xs.flatten.length ≤ 2^64) &&
  decide (Fits pc xs.flatten.length r (if r.depth ≤ pc then pc else pc + xs.flatten.length + r.depth)) &&
  decide (scan (BitVec.ofNat 64 pc) xs = some r)

theorem closed {pc : Nat} {xs : Block} {r : Summary} (ok : accept pc xs r = true) :
    Closed pc xs r := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨bound, witness⟩, checked⟩ := ok
  have ne : xs ≠ [] := by rintro rfl; simp [scan] at checked
  refine ⟨⟨_, witness⟩, ?_⟩
  intro p s i top g start trace fit
  have good : Good g start i := by
    simp only [start, Good, entry, code_install, cpu_install, Ready, ite_eq_right ne]
    refine ⟨⟨rfl, Nat.le_refl top, ⟨r.depth, checked, (Nat.sub_add_cancel fit.1).symm⟩,
      ?_, LinkedBlock.fetched _ _ _ bound⟩, rfl⟩
    intro j hj
    change Outside (top - r.depth) top (BitVec.ofNat 64 pc + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    unfold Outside
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have := fit.2.2
    omega
  obtain ⟨t, path, done, final, frame⟩ := complete good
  rw [show code start i = xs from code_install ..] at path
  have same : ∀ tr, mapTrace some tr = tr := by
    intro tr
    induction tr <;> simp_all only [mapTrace]
  obtain ⟨u, graph, _, rfl⟩ := (simulation p i g).sound_steps path
    (s₂ := start) ⟨good, rfl⟩
  rw [same] at graph
  exact ⟨verified good, t, path, graph, done, final, frame⟩

open Solver.Machine.Image in
def Receipt (pc : Nat) (raw : List UInt8) (xs : Block) (r : Summary) : Prop :=
  xs.flatten = raw.map UInt8.toBitVec ∧ Closed pc xs r ∧
  ∀ file img, parse file false = some img →
    window img (fun _ => true) pc raw.length = some raw →
    ∀ before, ∀ (p : Platform) (s : State p) (i : CpuId),
      X64.fetch (cpu (entry s i pc xs) i) raw.length = (Solver.Machine.Image.fetch
        (load img before) pc raw.length).map UInt8.toBitVec

open Solver.Machine.Image in
theorem replay {pc : Nat} {raw : List UInt8} {xs : Block} {r : Summary}
    (ok : accept pc xs r = true) (bytes : xs.flatten = raw.map UInt8.toBitVec) :
    Receipt pc raw xs r := by
  refine ⟨bytes, closed ok, ?_⟩
  intro file img parsed w before p s i
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have eq := LinkedBlock.fetched (cpu s i).mem pc xs.flatten bound
  rw [bytes, List.length_map] at eq
  rw [((load_loaded (parse_check parsed) before).sealed _).fetch_eq w]
  simp only [entry, cpu_install, bytes]
  exact eq

end Solver.EndToEnd.Prologue
