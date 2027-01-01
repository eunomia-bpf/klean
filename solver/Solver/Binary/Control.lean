import Solver.Binary.Direction
import Solver.EndToEnd.LinkedBlock

/-! Intraprocedural control flow over a complete linked range. All instructions
are checked, including both successors of a branch and code after calls.
Direct transfers may leave the range. Returns and system entries have separate
architectural destinations. No execution of an external target is assumed. -/
namespace Solver.Binary.Control
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

inductive Route where
  | fall
  | direct (disp : Val)
  | branch (disp : Val)
  | restart
  | ret
  | stop

def Route.result (r : Route) (c : Cpu) (nr dst : Val) : Prop :=
  match r with
  | .stop => False
  | .fall => dst = nr
  | .direct d => dst = nr + d
  | .branch d => dst = nr ∨ dst = nr + d
  | .restart => dst = nr ∨ dst = c.rip
  | .ret => dst = c.readMem .q (c.regs.get .rsp)

private theorem halted (c : Cpu) (e : MsErr) : (c.halt e).stopped = true := by
  cases h : c.ms <;> simp [Cpu.halt, Cpu.stopped, h]


def Sound (op : X86.Op) (r : Route) : Prop :=
  ∀ (n : Nat) (c : Cpu), c.stopped = false → op.lockIllegal = false →
    let t := X86.step ⟨op, n⟩ c
    t.stopped = true ∨ r.result c (c.rip + BitVec.ofNat 64 n) t.rip

private theorem linear (op : X86.Op)
    (run : ∀ n c, c.stopped = false → op.lockIllegal = false →
      (X86.step ⟨op, n⟩ c).rip = c.rip + BitVec.ofNat 64 n) : Sound op .fall :=
  fun n c l k => .inr (run n c l k)

local macro "retire_pc" : tactic => `(tactic| (
  intro n c live legal
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Route.result, Cpu.setRipChecked]
  ))

local macro "fall_or_stop" : tactic => `(tactic| (
  repeat' first | exact .inr rfl | exact .inl (halted ..) | split))

set_option maxHeartbeats 1500000 in
def route (op : X86.Op) : Option { r : Route // Sound op r } :=
  match op with
  | .hlt | .ud2 => some ⟨.stop, by retire_pc; exact .inl (halted ..)⟩
  | .hintop .. | .leave => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .cext k => some ⟨.fall, linear _ (by retire_pc; cases k <;> rfl)⟩
  | .mxcsr .. => some ⟨.fall, by retire_pc; simp only [mxcsrMove]; fall_or_stop⟩
  | .rot .. => some ⟨.fall, linear _ (by retire_pc; split <;> split <;> rfl)⟩
  | .bswap z .. => some ⟨.fall, by retire_pc; cases z <;> fall_or_stop⟩
  | .dshift .. => some ⟨.fall, by retire_pc; fall_or_stop⟩
  | .muldiv k .. => some ⟨.fall, by retire_pc; cases k <;> fall_or_stop⟩
  | .bit k _ dst off => some ⟨.fall, by
    cases dst <;> cases off <;> retire_pc <;> cases k <;> fall_or_stop⟩
  | .bitcnt k .. => some ⟨.fall, by
    retire_pc; split; exact .inl (halted ..)
    cases k <;> first | exact .inr rfl | simp only [bitScanStep]; split <;> exact .inr rfl⟩
  | .cmpxchg .. | .xadd .. | .xchg .. => some ⟨.fall, by retire_pc; fall_or_stop⟩
  | .lea .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .movx .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .nop .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .endbr64 => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .push .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .pop .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .flagop .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .setcc .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .cmov .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩
  | .strop .. => some ⟨.fall, linear _ (by retire_pc; rfl)⟩

  | .un k .. => some ⟨.fall, linear _ (by retire_pc; cases k <;> rfl)⟩
  | .shift .. => some ⟨.fall, linear _ (by retire_pc; split <;> split <;> rfl)⟩
  | .mov .. => some ⟨.fall, by retire_pc; split; exact .inl (halted ..); exact .inr rfl⟩
  | .bin k .. => some ⟨.fall, by
    retire_pc; split; exact .inl (halted ..); cases k <;> exact .inr rfl⟩
  | .imulr .. => some ⟨.fall, by retire_pc; split; exact .inl (halted ..); exact .inr rfl⟩
  | .repstrop .. => some ⟨.restart, by
    retire_pc; split; exact .inl (halted ..)
    split; exact .inr (.inl rfl)
    right; simp only [Cpu.setRip_rip]; split <;> simp⟩
  | .jmp (.rel d) => some ⟨.direct d, by retire_pc; split; exact .inr rfl; exact .inl (halted ..)⟩
  | .call (.rel d) => some ⟨.direct d, by retire_pc; split; exact .inr rfl; exact .inl (halted ..)⟩
  | .jcc _ d => some ⟨.branch d, by
    retire_pc; split
    · split; exact .inr (.inr rfl); exact .inl (halted ..)
    · exact .inr (.inl rfl)⟩
  | .ret => some ⟨.ret, by retire_pc; split; exact .inr rfl; exact .inl (halted ..)⟩
  | op => (Direction.vector op).map fun h =>
    ⟨.fall, fun n c live legal => (h.down n c live legal).2⟩

structure Range where
  start : Nat
  stop : Nat
  graph : Graph

def Range.cut (f : Range) (v : Val) := f.graph.any (fun x => x.1 == v.toNat)

def Range.outside (f : Range) (v : Val) :=
  decide (v.toNat < f.start ∨ f.stop ≤ v.toNat)

def Range.target (f : Range) (v : Val) :=
  canonical v && (f.outside v || f.cut v)

def edges (f : Range) (pc nr : Val) : Route → Bool
  | .fall => f.cut nr
  | .restart => f.cut pc && f.cut nr
  | .direct d => f.target (nr + d)
  | .branch d => f.cut nr && f.target (nr + d)
  | .ret | .stop => true

def checkNode (f : Range) (addr : Nat) : GraphInsn → Bool
  | .trap => true
  | .floating _ n => f.cut (BitVec.ofNat 64 addr + BitVec.ofNat 64 n)
  | .user u =>
    let pc := BitVec.ofNat 64 addr
    !u.op.lockIllegal && (route u.op).any fun r =>
      edges f pc (pc + BitVec.ofNat 64 u.len) r.val

def check (f : Range) : Bool :=
  f.graph.all fun x => checkNode f x.1 x.2

/-- A retiring user instruction either reaches a decoded boundary, leaves
by a statically checked direct displacement, or takes its return from RSP.
SYSCALL saves the exact continuation, independently of handler behavior. -/
def Successor (f : Range) (a b : State) : GraphInsn → Prop
  | .floating op n =>
    let nr := a.isa.rip + BitVec.ofNat 64 n
    b.isa.flags.df = a.isa.flags.df ∧
    (b.isa.stopped = true ∨ (b.isa.rip = nr ∧ f.cut b.isa.rip = true)) ∧
    ∀ addr, ¬Floating.writes op nr a.isa addr → b.isa.mem.read addr = a.isa.mem.read addr
  | .trap => b.isa.rip = a.read .lstar ∧ b.isa.regs.get .rcx = a.isa.rip + 2
  | .user u =>
    ∃ r, (route u.op).map Subtype.val = some r ∧
      (b.isa.stopped = true ∨
        r.result a.isa (a.isa.rip + BitVec.ofNat 64 u.len) b.isa.rip ∧
        (f.cut b.isa.rip = true ∨ f.outside b.isa.rip = true ∨ r = .ret))

private theorem destination {f : Range} {c : Cpu} {nr v : Val} {r : Route}
    (ok : edges f c.rip nr r = true) (h : r.result c nr v) :
    f.cut v = true ∨ f.outside v = true ∨ r = .ret := by
  cases r <;> simp only [edges, Route.result, Range.target, Bool.and_eq_true,
    Bool.or_eq_true] at ok h
  · exact .inl (h.symm ▸ ok)
  · subst v; exact ok.2.elim (.inr ∘ .inl) .inl
  · rcases h with rfl | rfl
    · exact .inl ok.1
    · exact ok.2.2.elim (.inr ∘ .inl) .inl
  · rcases h with rfl | rfl
    · exact .inl ok.2
    · exact .inl ok.1
  · exact .inr (.inr rfl)

theorem successor {f : Range} (ok : check f = true) (i : CpuId) (a : State)
    (op : GraphInsn) (atPC : (a.isa.rip.toNat, op) ∈ f.graph) (live : ready op a) :
    Successor f a (effect op i a).2 op := by
  have h := List.all_eq_true.mp ok _ atPC
  cases op with
  | trap => exact ⟨rfl, rfl⟩
  | floating op n =>
    change f.cut (BitVec.ofNat 64 a.isa.rip.toNat + BitVec.ofNat 64 n) = true at h
    rw [BitVec.ofNat_toNat] at h
    obtain ⟨df, next⟩ := Floating.advance op n (a.cr .cr0) a.isa
    refine ⟨df, next.imp_right (fun eq => ⟨eq, ?_⟩), Floating.frame op n (a.cr .cr0) a.isa⟩
    rw [eq]; exact h
  | user u =>
    change checkNode f a.isa.rip.toNat (.user u) = true at h
    simp only [checkNode, BitVec.ofNat_toNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨legal, he⟩ := h
    cases eq : route u.op with
    | none => simp [eq] at he
    | some r =>
      rw [eq] at he
      refine ⟨r.val, by simp [eq], ?_⟩
      rcases r.property u.len a.isa live.1 legal with stop | result
      · exact .inl stop
      · exact .inr ⟨result, destination he result⟩

variable {p : Platform}

def contract (p : Platform) (f : Range) : Contract (platform p) where
  pre _ := check f = true
  post s := ∀ i (op : GraphInsn), let a : State := (s.cpus i).arch
    (a.isa.rip.toNat, op) ∈ f.graph → ready op a →
    ∃ t, (machine p (fromGraph f.graph)).step s (effect op i a).1 t
  rely _ _ := True
  guarantee s t := ∃ i op, let a : State := (s.cpus i).arch
    (a.isa.rip.toNat, op) ∈ f.graph ∧ Successor f a (t.cpus i).arch op
  traceSafe _ := True

theorem graph_verified {f : Range} (ok : check f = true) (s : MachineState (platform p)) :
    ContractSatisfied (machine p (fromGraph f.graph)) s (contract p f) := by
  refine ⟨ok, ?_, ?_, fun _ _ _ => trivial⟩
  · rintro u l t _ ⟨i, op, hit, live, _, rfl⟩
    refine ⟨i, op, hit, ?_⟩
    simp only [replaceCpu, ↓reduceIte]
    exact successor ok i _ op hit live
  · intro u _ i op a hit live
    exact ⟨_, i, op, hit, live, rfl, rfl⟩

open Solver.Machine.Image
open Solver.EndToEnd
open Solver.Isa.Jit.Expansion

private theorem mirror_fetch (m : Mem) (pc n : Nat) :
    (fetch (LinkedBlock.mirror m) pc n).map UInt8.toBitVec =
      X64.fetch m (BitVec.ofNat 64 pc) n := by
  induction n generalizing pc with
  | zero => simp [fetch, X64.fetch]
  | succ n ih =>
    rw [fetch, List.map_cons, ih, Nat.add_comm n 1, X64.fetch_append]
    simp [X64.fetch, LinkedBlock.mirror, List.range_one, BitVec.ofNat_add]
    rfl

private theorem layout_cons (pc : Nat) (bs : List UInt8) (xs : List (List UInt8)) :
    layout pc (bs :: xs) = ⟨pc, bs⟩ :: layout (pc + bs.length) xs := by
  let place (acc : Nat × List Slice) (b : List UInt8) :=
    (acc.1 + b.length, Slice.mk acc.1 b :: acc.2)
  have acc (ys : List (List UInt8)) (a : Nat) (l : List Slice) :
      (ys.foldl place (a, l)).2.reverse = l.reverse ++ layout a ys := by
    induction ys generalizing a l with
    | nil => simp [layout]
    | cons y ys ih =>
      change (ys.foldl place (a + y.length, ⟨a, y⟩ :: l)).2.reverse =
        l.reverse ++ (ys.foldl place (a + y.length, [⟨a, y⟩])).2.reverse
      rw [ih, ih (a + y.length) [⟨a, y⟩]]
      simp
  exact acc xs (pc + bs.length) [⟨pc, bs⟩]

theorem bound_chunks {m : PhysicalMemory} {pc : Nat} {xs : List (List UInt8)}
    (h : fetch m pc xs.flatten.length = xs.flatten) : Bound (layout pc xs) m := by
  have append (a b p : Nat) :
      fetch m p (a + b) = fetch m p a ++ fetch m (p + a) b := by
    induction a generalizing p with
    | zero => simp [fetch]
    | succ a ih =>
      rw [Nat.succ_add, fetch, fetch, ih, show p + 1 + a = p + a.succ by omega]
      rfl
  have len (a p : Nat) : (fetch m p a).length = a := by
    induction a generalizing p <;> simp_all [fetch]
  induction xs generalizing pc with
  | nil => simp [Bound, layout]
  | cons bs xs ih =>
    rw [List.flatten_cons, List.length_append, append] at h
    obtain ⟨front, back⟩ := List.append_inj h (len ..)
    rw [layout_cons]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact front
    · exact ih back x rest

/-- A concrete initial text store for every accepted range. -/
theorem installed (m : Mem) (pc : Nat) (xs : List (List UInt8))
    (bound : pc + xs.flatten.length ≤ 2^64) :
    Bound (layout pc xs) (LinkedBlock.mirror
      (LinkedBlock.overlay m pc (xs.flatten.map UInt8.toBitVec))) := by
  apply bound_chunks
  have eq := LinkedBlock.fetched m pc (xs.flatten.map UInt8.toBitVec) (by rw [List.length_map]; exact bound)
  rw [List.length_map, ← mirror_fetch] at eq
  simpa [List.map_map, Function.comp_def] using congrArg (List.map UInt8.ofBitVec) eq

abbrev Body := List (List UInt8)

def accept (pc size : Nat) (xs : Body) : Bool :=
  size != 0 && xs.flatten.length == size && decide (pc + size ≤ 2^64) &&
    (lift (layout pc xs)).any fun g =>
      (g.head?.map Prod.fst == some pc) && check ⟨pc, pc + size, g⟩

def Closed (pc size : Nat) (xs : Body) : Prop :=
  let code := layout pc xs
  size ≠ 0 ∧ xs.flatten.length = size ∧
  (∀ m, Bound code (LinkedBlock.mirror
    (LinkedBlock.overlay m pc (xs.flatten.map UInt8.toBitVec)))) ∧
  ∃ g, lift code = some g ∧ g.head?.map Prod.fst = some pc ∧
    ∀ (p : Platform) (s : MachineState (platform p)), Bound code s.memory →
      ContractSatisfied (machine p (fromBytes code)) s (contract p ⟨pc, pc + size, g⟩) ∧
      ∀ u, Reachable (machine p (fromBytes code)) s u →
        ∀ i (op : GraphInsn), let a : State := (u.cpus i).arch
          (a.isa.rip.toNat, op) ∈ g → ready op a →
          ∃ t, (machine p (fromBytes code)).step u (effect op i a).1 t

theorem closed {pc size : Nat} {xs : Body} (ok : accept pc size xs = true) :
    Closed pc size xs := by
  simp only [accept, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ne, len⟩, bound⟩, hit⟩ := ok
  cases h : lift (layout pc xs) with
  | none => simp [h] at hit
  | some g =>
    simp only [h, Option.any, Bool.and_eq_true, beq_iff_eq] at hit
    refine ⟨ne, len, fun m => installed m pc xs (by rw [len]; exact bound),
      g, h, hit.1, ?_⟩
    intro p s init
    have cert := verified h init (graph_verified hit.2 s)
    refine ⟨cert, ?_⟩
    intro u reach i op a atPC live
    have inv : ∀ v, Reachable (machine p (fromBytes (layout pc xs))) s v →
        Bound (layout pc xs) v.memory := by
      refine Reachable.invariant_induction init ?_
      intro x l y hx step
      rw [text_preserved step]
      exact hx
    obtain ⟨t, step⟩ := cert.reachPost u reach i op atPC live
    exact ⟨t, (step_iff h (inv u reach)).mpr step⟩

/-- The same contract holds on every executable mapping of the exact bytes. -/
theorem loaded {pc size : Nat} {xs : Body} (cert : Closed pc size xs)
    {file : ByteArray} {img : Image} (parsed : parse file false = some img)
    (agree : ∀ x ∈ layout pc xs, window img (fun addr => (find img addr).any (·.exec))
      x.pc x.bytes.length = some x.bytes)
    (before : PhysicalMemory) (s : MachineState (platform p)) (mem : s.memory = load img before) :
    ∃ g, lift (layout pc xs) = some g ∧ ContractSatisfied (machine p (fromBytes (layout pc xs)))
      s (contract p ⟨pc, pc + size, g⟩) := by
  obtain ⟨_, _, _, g, h, _, run⟩ := cert
  exact ⟨g, h, (run p s (mem.symm ▸ bound_elf parsed before agree)).1⟩

end Solver.Binary.Control
