import Solver.Binary.BlockLift

/-! Direction-flag discipline on the sequential byte machine. A backwards
string transfer may set DF temporarily. It must stay at a decoded repeat
or clear instruction until DF is clear again, including on the zero-count
path. No callee or interrupt behavior is assumed. -/
namespace Solver.Binary.Direction
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

private theorem halted (c : Cpu) (e : MsErr) :
    (c.halt e).flags.df = c.flags.df ∧ (c.halt e).stopped = true := by
  cases h : c.ms <;> simp [Cpu.halt, Cpu.stopped, h]

/-- This also supplies the control-flow fact for instructions which can
stop on alignment, floating-point exceptions or unsupported flush modes. -/
def Linear (op : X86.Op) : Prop :=
  ∀ (n : Nat) (c : Cpu), c.stopped = false → op.lockIllegal = false →
    let t := X86.step ⟨op, n⟩ c
    t.flags.df = c.flags.df ∧ (t.stopped = true ∨ t.rip = c.rip + BitVec.ofNat 64 n)

private theorem simd (c : Cpu) (fl : BitVec 32) (k : Cpu → Cpu) (pc : Val)
    (ok : ∀ s, (k s).flags.df = s.flags.df ∧ (k s).rip = pc) :
    (c.withSimd fl k).flags.df = c.flags.df ∧
    ((c.withSimd fl k).stopped = true ∨ (c.withSimd fl k).rip = pc) := by
  unfold Cpu.withSimd
  split
  · exact ⟨(halted ..).1, .inl (halted ..).2⟩
  split
  · exact ⟨(halted ..).1, .inl (halted ..).2⟩
  · exact ⟨(ok _).1, .inr (ok _).2⟩

local macro "execute_op" : tactic => `(tactic| (
  intro n c live legal
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]))

local macro "linear_op" : tactic => `(tactic| (
  execute_op
  repeat' first
    | exact ⟨rfl, .inr rfl⟩
    | exact ⟨(halted ..).1, .inl (halted ..).2⟩
    | apply simd; intro; exact ⟨rfl, rfl⟩
    | split))

set_option maxHeartbeats 2000000 in
def vector (op : X86.Op) : Option (PLift (Linear op)) :=
  match op with
  | .vmov .. => some ⟨by linear_op⟩
  | .vload .. => some ⟨by linear_op⟩
  | .vstore .. => some ⟨by linear_op⟩
  | .vmovg .. => some ⟨by linear_op⟩
  | .vmovq .. => some ⟨by linear_op⟩
  | .vmovs .. => some ⟨by linear_op⟩
  | .vmovsld .. => some ⟨by linear_op⟩
  | .vmovsst .. => some ⟨by linear_op⟩
  | .vmovgld .. => some ⟨by linear_op⟩
  | .vmovgst .. => some ⟨by linear_op⟩
  | .vbin .. => some ⟨by linear_op⟩
  | .vbinm .. => some ⟨by linear_op⟩
  | .vcomis .. => some ⟨by linear_op⟩
  | .vcomism .. => some ⟨by linear_op⟩
  | .vminmax .. => some ⟨by linear_op⟩
  | .vminmaxm .. => some ⟨by linear_op⟩
  | .vcvtss2sd .. => some ⟨by linear_op⟩
  | .vcvtss2sdm .. => some ⟨by linear_op⟩
  | .vcvtsd2ss .. => some ⟨by linear_op⟩
  | .vcvtsd2ssm .. => some ⟨by linear_op⟩
  | .vcvtsi2 .. => some ⟨by linear_op⟩
  | .vcvtsi2m .. => some ⟨by linear_op⟩
  | .vcvtt2si .. => some ⟨by linear_op⟩
  | .vcvtt2sim .. => some ⟨by linear_op⟩
  | .vcvt2si .. => some ⟨by linear_op⟩
  | .vcvt2sim .. => some ⟨by linear_op⟩
  | .varith .. => some ⟨by linear_op⟩
  | .varithm .. => some ⟨by linear_op⟩
  | .vparith .. => some ⟨by linear_op⟩
  | .vparithm .. => some ⟨by linear_op⟩
  | .vsqrt .. => some ⟨by linear_op⟩
  | .vsqrtm .. => some ⟨by linear_op⟩
  | _ => none

private theorem write_df (c : Cpu) (sz : Size) (pc : Val) (o : Operand) (v : Val) :
    (c.writeOperand sz pc o v).flags.df = c.flags.df := by
  cases o <;> first | rfl | exact (halted ..).1

private def Keeps (op : X86.Op) : Prop :=
  ∀ (n : Nat) (c : Cpu), c.stopped = false → op.lockIllegal = false →
    (X86.step ⟨op, n⟩ c).flags.df = c.flags.df

local macro "keep_df" : tactic => `(tactic| (
  execute_op
  repeat' first
    | rfl
    | exact (halted ..).1
    | rw [Cpu.setRip, write_df]
    | split))

set_option maxHeartbeats 2000000 in
private def preserves (op : X86.Op) : Option (PLift (Keeps op)) :=
  match op with
  | .hintop .. | .leave | .ud2 => some ⟨by keep_df⟩
  | .cext k => some ⟨by cases k <;> keep_df⟩
  | .mxcsr .. => some ⟨by execute_op; simp only [mxcsrMove]; repeat' first | rfl | exact (halted ..).1 | split⟩
  | .bswap z .. => some ⟨by cases z <;> keep_df⟩
  | .rot .. | .dshift .. | .cmpxchg .. | .xadd .. => some ⟨by keep_df⟩
  | .muldiv k z _ => some ⟨by cases k <;> keep_df <;> cases z <;> rfl⟩
  | .bit k _ dst off => some ⟨by cases dst <;> cases off <;> cases k <;> keep_df⟩
  | .bitcnt k .. => some ⟨by
    execute_op; split; exact (halted ..).1
    cases k <;> first | rfl | simp only [bitScanStep]; split <;> rfl⟩
  | .xchg .. => some ⟨by execute_op; split; exact (halted ..).1
                         split; exact (halted ..).1
                         rw [Cpu.setRip, write_df, write_df]⟩
  | .lea .. => some ⟨by keep_df⟩
  | .movx .. => some ⟨by keep_df⟩
  | .nop .. => some ⟨by keep_df⟩
  | .endbr64 => some ⟨by keep_df⟩
  | .push .. => some ⟨by keep_df⟩
  | .pop .. => some ⟨by keep_df⟩
  | .setcc .. => some ⟨by keep_df⟩
  | .cmov .. => some ⟨by keep_df⟩
  | .strop k .. => some ⟨by cases k <;> keep_df⟩
  | .repstrop _ k .. => some ⟨by cases k <;> keep_df⟩
  | .un k .. => some ⟨by cases k <;> keep_df⟩
  | .shift .. => some ⟨by keep_df⟩
  | .mov .. => some ⟨by keep_df⟩
  | .bin k .. => some ⟨by cases k <;> keep_df⟩
  | .imulr .. => some ⟨by keep_df⟩
  | .jmp t => some ⟨by cases t <;> execute_op <;> unfold Cpu.setRipChecked <;>
      split <;> first | rfl | exact (halted ..).1⟩
  | .call t => some ⟨by cases t <;> keep_df⟩
  | .jcc .. => some ⟨by
      execute_op; unfold Cpu.setRipChecked
      split; split; rfl; exact (halted ..).1
      rfl⟩
  | .ret => some ⟨by keep_df⟩
  | .hlt => some ⟨by keep_df⟩
  | op => (vector op).map fun h => ⟨fun n c live ok => (h.down n c live ok).1⟩

private def only (g : Graph) (pc : Val) (test : GraphInsn → Bool) : Bool :=
  g.any (fun x => x.1 == pc.toNat) && g.all (fun x => x.1 != pc.toNat || test x.2)

private theorem tested {g : Graph} {pc : Val} {op : GraphInsn} {test : GraphInsn → Bool}
    (ok : only g pc test = true) (hit : (pc.toNat, op) ∈ g) : test op = true := by
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ hit

private def clears : GraphInsn → Bool
  | .user ⟨.flagop .cld, _⟩ => true
  | _ => false

def restoreAt (g : Graph) (pc : Val) : GraphInsn → Bool
  | .user ⟨.repstrop .rep .movs _, n⟩ | .user ⟨.repstrop .rep .stos _, n⟩ =>
    only g (pc + BitVec.ofNat 64 n) clears
  | op => clears op

/-- The flag can be set only at a decoded CLD or a repeat immediately
followed by CLD. Requiring a hit rules out falling off the end with DF set. -/
def Safe (g : Graph) (a : State) : Prop :=
  a.isa.flags.df = true → only g a.isa.rip (restoreAt g a.isa.rip) = true

private theorem clear_safe {g : Graph} {pc : Val}
    (ok : only g pc clears = true) : only g pc (restoreAt g pc) = true := by
  obtain ⟨hit, all⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨hit, List.all_eq_true.mpr ?_⟩
  intro x hx
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all x hx) with h | h
  · exact Bool.or_eq_true_iff.mpr (.inl h)
  · generalize x.2 = op at h ⊢
    unfold clears at h
    split at h
    · exact Bool.or_eq_true_iff.mpr (.inr rfl)
    · contradiction

private def node (g : Graph) (pc : Nat) : GraphInsn → Bool
  | .trap => true
  | .floating .. => true
  | .user ⟨.flagop .std, n⟩ =>
    let next := BitVec.ofNat 64 pc + BitVec.ofNat 64 n
    only g next (restoreAt g next)
  | .user ⟨.flagop .cld, _⟩ => true
  | .user u => !u.op.lockIllegal && (preserves u.op).isSome

def check (g : Graph) : Bool := g.all fun x => node g x.1 x.2

private theorem forward {g : Graph} {a : State} (i : CpuId) (op : GraphInsn)
    (ok : node g a.isa.rip.toNat op = true) (live : ready op a)
    (df : a.isa.flags.df = false) : Safe g (effect op i a).2 := by
  unfold node at ok
  split at ok
  · have zero : (syscall a).isa.flags.df = false := by
      have flag : (flags a)[10] = false := by
        let f := a.isa.flags
        let b := fun (v : Bool) (j : Nat) => if v then (1 : Val) <<< j else 0
        change ((a.systemFlags &&& 0x3F7300) ||| 2 ||| b f.cf 0 ||| b f.pf 2 |||
          b f.af 4 ||| b f.zf 6 ||| b f.sf 7 ||| b f.df 10 ||| b f.of 11)[10] = false
        simp [b, f, df, apply_ite (fun x : Val => x[10])]
      simp only [syscall, restore, Cpu.setFlags, BitVec.getElem_and, flag, Bool.false_and]
    exact fun h => Bool.noConfusion (zero.symm.trans h)
  · rename_i op n
    have zero := (Floating.advance op n (a.cr .cr0) a.isa).1.trans df
    exact fun h => Bool.noConfusion (zero.symm.trans h)
  · simp only [BitVec.ofNat_toNat] at ok
    simp only [Safe, effect, retire, X86.step, live.1, Bool.false_eq_true, ite_false]
    exact fun _ => ok
  · simp only [Safe, effect, retire, X86.step, live.1, Bool.false_eq_true, ite_false]
    exact fun h => Bool.noConfusion h
  · rename_i u _ _
    obtain ⟨legal, cert⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pr, _⟩ := Option.isSome_iff_exists.mp cert
    have zero := (pr.down u.len a.isa live.1 (Bool.not_eq_true' _ |>.mp legal)).trans df
    exact fun h => Bool.noConfusion (zero.symm.trans h)

theorem advance {g : Graph} {a : State} (i : CpuId) (op : GraphInsn)
    (ok : check g = true) (hit : (a.isa.rip.toNat, op) ∈ g)
    (live : ready op a) (inv : Safe g a) : Safe g (effect op i a).2 := by
  cases df : a.isa.flags.df with
  | false => exact forward i op (List.all_eq_true.mp ok _ hit) live df
  | true =>
    have test := tested (inv df) hit
    unfold restoreAt at test
    split at test
    · simp only [Safe, effect, retire, X86.step, live.1, Bool.false_eq_true, ite_false]
      intro _
      simp [show repApplies .rep .movs = true from rfl, RepPrefix.terminates]
      split
      · exact clear_safe test
      · exact inv df
    · simp only [Safe, effect, retire, X86.step, live.1, Bool.false_eq_true, ite_false]
      intro _
      simp [show repApplies .rep .stos = true from rfl, RepPrefix.terminates]
      split
      · exact clear_safe test
      · exact inv df
    · unfold clears at test
      split at test
      · simp only [Safe, effect, retire, X86.step, live.1, Bool.false_eq_true, ite_false]
        exact fun h => Bool.noConfusion h
      · contradiction

/-- A call, indirect transfer, return, system entry or any destination
outside the graph cannot be reached with the direction flag set. -/
theorem boundary {g : Graph} {a : State} (inv : Safe g a)
    (outside : ∀ op, (a.isa.rip.toNat, op) ∈ g → restoreAt g a.isa.rip op = false) :
    a.isa.flags.df = false := by
  cases h : a.isa.flags.df with
  | false => rfl
  | true =>
    obtain ⟨⟨pc, op⟩, hit, eq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (inv h)).1
    change (pc == a.isa.rip.toNat) = true at eq
    rw [beq_iff_eq.mp eq] at hit
    exact Bool.noConfusion ((outside op hit).symm.trans (tested (inv h) hit))

variable {p : Platform}

def contract (p : Platform) (g : Graph) (i : CpuId) : Contract (platform p) where
  pre s := (s.cpus i).arch.isa.flags.df = false
  post s := Safe g (s.cpus i).arch
  rely _ _ := True
  guarantee s t := Safe g (s.cpus i).arch → Safe g (t.cpus i).arch
  traceSafe _ := True

theorem verified {g : Graph} (ok : check g = true) (i : CpuId)
    (s : MachineState (platform p)) (init : (s.cpus i).arch.isa.flags.df = false) :
    ContractSatisfied (machine p (fromGraph g)) s (contract p g i) := by
  have step : ∀ u l t, Safe g (u.cpus i).arch → (machine p (fromGraph g)).step u l t →
      Safe g (t.cpus i).arch := by
    rintro u l t h ⟨j, op, hit, live, _, rfl⟩
    by_cases he : i = j
    · subst j
      simp only [replaceCpu, ↓reduceIte]
      exact advance i op ok hit live h
    · simpa only [replaceCpu, he, ↓reduceIte] using h
  exact ⟨init, fun u l t _ run h => step u l t h run,
    Reachable.invariant_induction (fun h => Bool.noConfusion (init.symm.trans h)) step,
    fun _ _ _ => trivial⟩

abbrev Body := List (List UInt8)

def accept (pc size : Nat) (xs : Body) : Bool :=
  size != 0 && xs.flatten.length == size && decide (pc + size ≤ 2^64) &&
    (lift (layout pc xs)).any fun g => g.head?.map Prod.fst == some pc && check g

/-- All CPUs are quantified independently. Only the CPU under observation
needs to enter with DF clear. Any ready node in the range can actually
step from the fetched bytes, even when other CPUs have already stepped. -/
def Closed (pc size : Nat) (xs : Body) : Prop :=
  let code := layout pc xs
  size ≠ 0 ∧ xs.flatten.length = size ∧ pc + size ≤ 2^64 ∧
  ∃ g, lift code = some g ∧ g.head?.map Prod.fst = some pc ∧
    ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      (s.cpus i).arch.isa.flags.df = false →
      ContractSatisfied (machine p (fromGraph g)) s (contract p g i) ∧
      (Bound code s.memory →
        ContractSatisfied (machine p (fromBytes code)) s (contract p g i) ∧
        ∀ u, Reachable (machine p (fromBytes code)) s u →
          ∀ op, let a : State := (u.cpus i).arch
            (a.isa.rip.toNat, op) ∈ g → ready op a →
            ∃ t, (machine p (fromBytes code)).step u (effect op i a).1 t)

theorem closed {pc size : Nat} {xs : Body} (ok : accept pc size xs = true) :
    Closed pc size xs := by
  simp only [accept, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ne, len⟩, bound⟩, hit⟩ := ok
  cases h : lift (layout pc xs) with
  | none => simp [h] at hit
  | some g =>
    simp only [h, Option.any, Bool.and_eq_true, beq_iff_eq] at hit
    refine ⟨ne, len, bound, g, h, hit.1, ?_⟩
    intro p s i init
    have cert := verified hit.2 i s init
    refine ⟨cert, fun text => ⟨Solver.Binary.verified h text cert, ?_⟩⟩
    intro u reach op a atPC live
    have inv : ∀ v, Reachable (machine p (fromBytes (layout pc xs))) s v →
        Bound (layout pc xs) v.memory := by
      refine Reachable.invariant_induction text ?_
      intro x l y hx step
      rw [text_preserved step]
      exact hx
    exact ⟨_, (step_iff h (inv u reach)).mpr ⟨i, op, atPC, live, rfl, rfl⟩⟩

end Solver.Binary.Direction
