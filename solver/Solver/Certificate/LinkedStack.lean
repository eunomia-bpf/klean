import Solver.Certificate.LinkedFlow
import Solver.Binary.MemLoop

/-! Stack offsets are relative to the entry RSP modulo 2^64. A continuation
records both its slot and the word written there by CALL. The instruction
port fetches bytes at the actual RIP, including after every inner RET. -/
namespace Solver.Certificate.LinkedStack
open Solver.Core Solver.Machine.Image X86

abbrev Slots := List (Val × Val)
abbrev Ctx := Val × Slots
abbrev Key := Nat × Ctx
abbrev Graph := List (Key × List UInt8)

def initial : Ctx := (0, [])

inductive Action where
  | simple (d : GPR) (i : LinkedFlow.Scalar)
  | adjust (sub : Bool) (amount : Val)
  | store (z : Size) (disp : Val) (src : Operand)
  | push (src : Operand)
  | pop (d : GPR)
  | call (k : Val)
  | jump (k : Val)
  | branch (c : Cc) (k : Val)
  | ret
  | syscall

def Action.op : Action → Op
  | .simple d i => i.op d
  | .adjust sub v => .bin (if sub then .sub else .add) .q (.reg .rsp) (.imm v)
  | .store z k x => .mov z (.mem {base := some .rsp, disp := k}) x
  | .push x => .push .q x
  | .pop d => .pop .q (.reg d)
  | .call k => .call (.rel k)
  | .jump k => .jmp (.rel k)
  | .branch c k => .jcc c k
  | .ret => .ret
  | .syscall => .nop none -- never issued, the cut is before system entry

def classify (op : Op) : Option Action := do
  match op with
  | .bin .sub .q (.reg .rsp false) (.imm v) => return .adjust true v
  | .bin .add .q (.reg .rsp false) (.imm v) => return .adjust false v
  | .mov z (.mem ea) x => return .store z ea.disp x
  | _ =>
    match ← LinkedFlow.classify op with
    | .plain d i => return .simple d i
    | .branch c k => return .branch c k
    | .jump k => return .jump k
    | .call k => return .call k
    | .push x => return .push x
    | .pop d => return .pop d
    | .ret => return .ret

def decode (bs : List UInt8) : Option Action := do
  if bs == [0x0f, 0x05] then return .syscall
  let some (.user u) := Solver.Binary.decode bs | none
  let i ← classify u.op
  guard (decide (i.op = u.op))
  return i

def below (peak : Nat) (off : Val) : Bool :=
  decide (0 < (-off).toNat ∧ (-off).toNat ≤ peak)

def writable (peak : Nat) (slots : Slots) (z : Size) (off : Val) : Bool :=
  (Mem.span z off).all fun x =>
    below peak x && slots.all fun s => decide (x ∉ Mem.span .q s.1)

def intact (base : Val) (m : Mem) (slots : Slots) : Prop :=
  ∀ s ∈ slots, m.readSize .q (base + s.1) = s.2

def preserves (base : Val) (peak : Nat) (m m' : Mem) : Prop :=
  ∀ x, below peak x = false → m'.read (base + x) = m.read (base + x)

theorem spill {z : Size} {off : Val} {peak : Nat} {slots : Slots} {base : Val}
    {m : Mem} (v : Val) (ok : writable peak slots z off = true) (h : intact base m slots) :
    let m' := m.writeSize z (base + off) v
    preserves base peak m m' ∧ intact base m' slots := by
  have misses (x : Val) (outside : x ∉ Mem.span z off) :
      (m.writeSize z (base + off) v).read (base + x) = m.read (base + x) := by
    let p : Solver.Binary.Transfer.Plan := ⟨.fill, z, false, base + off, 0, v⟩
    apply Solver.Binary.Transfer.frame 1 p m
    simp only [Solver.Binary.Transfer.writes, List.append_nil, p, Mem.span]
    intro hit
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hit
    rw [BitVec.add_assoc] at eq
    exact outside (List.mem_map.mpr ⟨j, hj, (BitVec.add_right_inj _).mp eq⟩)
  constructor
  · intro x hx
    apply misses
    intro hit
    exact Bool.noConfusion (hx.symm.trans (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok x hit)).1)
  · intro s hs
    rw [← h s hs]
    apply Mem.readN_congr
    intro j hj
    rw [BitVec.add_assoc]
    apply misses
    intro hit
    have safe := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hit)).2
    exact of_decide_eq_true (List.all_eq_true.mp safe s hs)
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

def update (c : Ctx) (nr : Val) : Action → Option Ctx
  | .adjust sub v => some (if sub then c.1 - v else c.1 + v, c.2)
  | .push _ => some (c.1 - 8, c.2)
  | .pop _ => some (c.1 + 8, c.2)
  | .call _ => some (c.1 - 8, (c.1 - 8, nr) :: c.2)
  | .ret => if c.2.isEmpty then none else some (c.1 + 8, c.2.tail)
  | _ => some c

def targets (c : Ctx) (nr : Val) (i : Action) : List Key :=
  match update c nr i with
  | none => []
  | some d =>
    match i with
    | .call k | .jump k => [((nr + k).toNat, d)]
    | .branch _ k => [((nr + k).toNat, d), (nr.toNat, d)]
    | .ret => c.2.head?.toList.map fun s => (s.2.toNat, d)
    | .syscall => []
    | _ => [(nr.toNat, d)]

def allowed (peak : Nat) (trap : Bool) (c : Ctx) (nr : Val) : Action → Bool
  | .simple d i => i.valid && decide (d ≠ .rsp)
  | .adjust .. => true
  | .store z k x => !x.isMem && writable peak c.2 z (c.1 + k)
  | .push _ => writable peak c.2 .q (c.1 - 8)
  | .pop d => decide (d ≠ .rsp)
  | .call k => canonical (nr + k) && canonical nr && writable peak c.2 .q (c.1 - 8)
  | .jump k | .branch _ k => canonical (nr + k)
  | .ret => match c.2 with
    | [] => c.1 == 0
    | (off, v) :: _ => c.1 == off && canonical v
  | .syscall => trap

def linked (g : Graph) (c : Ctx) (nr : Val) (i : Action) : Bool :=
  (targets c nr i).all fun key => (g.lookup key).isSome

/-- A balanced index for kernel replay. Search sorts the proposal by PC.
Even an unsorted proposal can only cause a miss. Equal PCs may occur
on both sides of a split with different active continuations. -/
inductive Index where
  | leaf (rows : Graph)
  | fork (pc : Nat) (left right : Index)

def Index.build : Nat → Graph → Index
  | 0, g => .leaf g
  | n+1, g =>
    let mid := g.length / 2
    if mid == 0 then .leaf g else
    .fork (g[mid]?.map (·.1.1) |>.getD 0) (build n (g.take mid)) (build n (g.drop mid))

def Index.has (key : Key) : Index → Bool
  | .leaf g => (g.lookup key).isSome
  | .fork pc a b =>
    (key.1 ≤ pc && a.has key) || (pc ≤ key.1 && b.has key)

theorem Index.hit (key : Key) (n : Nat) (g : Graph)
    (ok : (build n g).has key = true) : (g.lookup key).isSome = true := by
  induction n generalizing g with
  | zero => exact ok
  | succ n ih =>
    rw [build] at ok
    split at ok
    · exact ok
    simp only [has, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with h | h
    · have found := ih _ h.2
      simp at found ⊢
      obtain ⟨bs, mem⟩ := found
      exact ⟨bs, List.mem_of_mem_take mem⟩
    · have found := ih _ h.2
      simp at found ⊢
      obtain ⟨bs, mem⟩ := found
      exact ⟨bs, List.mem_of_mem_drop mem⟩

def indexed (g : Graph) (c : Ctx) (nr : Val) (i : Action) : Bool :=
  let table := Index.build (g.length.log2 + 1) g
  (targets c nr i).all fun key => table.has key

theorem indexed_sound {g : Graph} {c : Ctx} {nr : Val} {i : Action}
    (ok : indexed g c nr i = true) : linked g c nr i = true :=
  List.all_eq_true.mpr fun k h => Index.hit k _ g (List.all_eq_true.mp ok k h)

def Action.cut : Action → Bool
  | .syscall => true
  | _ => false

def checkRow (g : Graph) (peak : Nat) (trap : Bool) (key : Key) (bs : List UInt8) : Bool :=
  let nr := BitVec.ofNat 64 key.1 + BitVec.ofNat 64 bs.length
  decide (key.1 + bs.length ≤ 2^64) && (decode bs).any fun i =>
    (i.cut == (bs == [0x0f, 0x05])) && !i.op.lockIllegal && allowed peak trap key.2 nr i && indexed g key.2 nr i

def check (g : Graph) (peak : Nat) (trap : Bool) (entry : Nat) : Bool :=
  (g.lookup (entry, initial)).isSome && g.all fun (k, bs) => checkRow g peak trap k bs

def ready (g : Graph) (base : Val) (a : Cpu) : Option Ctx → Prop
  | none => True
  | some c => a.stopped = false ∧ (g.lookup (a.rip.toNat, c)).isSome = true ∧
      a.regs.get .rsp = base + c.1 ∧ intact base a.mem c.2

private theorem pushed {g : Graph} {peak : Nat} {base nr : Val} {a : Cpu} {c : Ctx}
    (v : Val) (live : a.stopped = false) (sp : a.regs.get .rsp = base + c.1)
    (keep : intact base a.mem c.2) (ok : writable peak c.2 .q (c.1 - 8) = true)
    (dest : (g.lookup (nr.toNat, c.1 - 8, c.2)).isSome = true) :
    let b := (a.push .q v).setRip nr
    preserves base peak a.mem b.mem ∧ ready g base b (some (c.1 - 8, c.2)) := by
  have safe := spill v ok keep
  have eq : a.regs.get .rsp - 8 = base + (c.1 - 8) := by
    rw [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  refine ⟨?_, live, dest, ?_, ?_⟩ <;>
    simp only [Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Value.writeView_q,
      Regs.get_set_same, Bool.false_eq_true, ite_false, show BitVec.ofNat 64 8 = 8 from rfl, eq] <;>
    first | exact safe.1 | exact safe.2

set_option maxHeartbeats 1500000 in
theorem advance {src g : Graph} {peak : Nat} {base : Val} {trap : Bool} {c : Ctx}
    (a : Cpu) (i : Action) (n : Nat) (h : ready src base a (some c))
    (run : i ≠ .syscall) (legal : i.op.lockIllegal = false)
    (ok : allowed peak trap c (a.rip + BitVec.ofNat 64 n) i = true)
    (edges : linked g c (a.rip + BitVec.ofNat 64 n) i = true) :
    let b := X86.step ⟨i.op, n⟩ a
    preserves base peak a.mem b.mem ∧ ready g base b (update c (a.rip + BitVec.ofNat 64 n) i) := by
  obtain ⟨live, _, sp, keep⟩ := h
  have refl : preserves base peak a.mem a.mem := fun _ _ => rfl
  cases i with
  | syscall => contradiction
  | simple d i =>
    obtain ⟨valid, ne⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨mem, rip, alive, rsp⟩ := LinkedFlow.scalar_frame d i n a live legal valid
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op, update, ready, mem, rip, rsp (of_decide_eq_true ne)]
    exact ⟨refl, alive, edges, sp, keep⟩
  | adjust sub v =>
    cases sub <;>
      simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges <;>
      simp only [Action.op, Bool.false_eq_true, ↓reduceIte, X86.step, live, update] <;>
      refine ⟨refl, live, edges, ?_, keep⟩ <;>
      simp [Cpu.setRip, Cpu.writeOperand, Cpu.setReg, Cpu.readOperand, Cpu.getReg,
        wellFormed2, Operand.isMem, Flags.addResult, Flags.subResult, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  | store z k x =>
    obtain ⟨src, permit⟩ := Bool.and_eq_true_iff.mp ok
    have form : wellFormed2 (.mem {base := some .rsp, disp := k}) x = true := src
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op] at legal
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Action.op, form,
      Bool.not_true, Cpu.writeOperand, update]
    have ea : Ea.addr {base := some .rsp, disp := k} a (a.rip + BitVec.ofNat 64 n) =
        base + (c.1 + k) := by
      change a.regs.get .rsp + 0#64 + k = _
      rw [BitVec.add_zero, sp, BitVec.add_assoc]
    rw [ea]
    have safe := spill (a.readOperand z (a.rip + BitVec.ofNat 64 n) x) permit keep
    exact ⟨safe.1, live, edges, sp, safe.2⟩
  | push x =>
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op] at legal
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Action.op, update]
    exact pushed _ live sp keep ok edges
  | pop d =>
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op, X86.step, live, Bool.false_eq_true, ite_false, update]
    refine ⟨refl, live, edges, ?_, keep⟩
    have ne : d ≠ .rsp := of_decide_eq_true ok
    simp [Cpu.popValue, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.get_set_ne _ _ _ _ ne, sp, Size.bytes, BitVec.add_assoc]
  | branch cond k =>
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at edges
    simp only [allowed] at ok
    simp only [X86.step, legal, live, Bool.false_eq_true, ite_false]
    simp only [Action.op,
      Cpu.setRipChecked, ok, ↓reduceIte, update]
    split
    · exact ⟨refl, live, edges.1, sp, keep⟩
    · exact ⟨refl, live, edges.2, sp, keep⟩
  | jump k =>
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [allowed] at ok
    simp only [Action.op, X86.step, live, Cpu.setRipChecked, ok, ↓reduceIte, update]
    exact ⟨refl, live, edges, sp, keep⟩
  | call k =>
    simp only [allowed, Bool.and_eq_true] at ok
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op] at legal
    simp only [Action.op, X86.step, legal, live, ok.1.1, ↓reduceIte, update]
    have safe := spill (a.rip + BitVec.ofNat 64 n) ok.2 keep
    have eq : a.regs.get .rsp - 8 = base + (c.1 - 8) := by
      rw [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    refine ⟨?_, live, edges, ?_, ?_⟩ <;>
      simp only [Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Value.writeView_q,
        Regs.get_set_same, Bool.false_eq_true, ite_false, show BitVec.ofNat 64 8 = 8 from rfl, eq]
    · exact safe.1
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact Solver.Machine.Arch.X86.readBack _ _ _
      · exact safe.2 _ h
  | ret =>
    cases slots : c.2 with
    | nil =>
      simp [slots, update, ready, Action.op, X86.step, live, Cpu.setReg, Cpu.halt]
      split <;> first | exact refl | split <;> exact refl
    | cons s tail =>
      obtain ⟨off, v⟩ := s
      simp only [allowed, slots, Bool.and_eq_true, beq_iff_eq] at ok
      simp [linked, targets, update, slots] at edges
      rw [slots] at keep
      have read : a.readMem .q (a.regs.get .rsp) = v := by
        rw [sp, ok.1]
        exact keep (off, v) (by simp)
      simp only [Action.op] at legal
      simp only [Action.op, X86.step, legal, live, read, ok.2, ↓reduceIte, update, slots,
        List.isEmpty_cons, Bool.false_eq_true, List.tail_cons]
      refine ⟨refl, live, by simpa using edges, ?_, fun s hs => keep s (List.mem_cons_of_mem _ hs)⟩
      simp [Cpu.setReg, sp, BitVec.add_assoc]

def platform : Platform := { LinkedLeaf.platform with ControlState := Option Ctx }
abbrev State := MachineState platform
def cpu (s : State) : Cpu := (s.cpus 0).arch
def context (s : State) : Option Ctx := (s.cpus 0).control

def retire (s : State) (b : Cpu) (d : Option Ctx) : State :=
  { s with cpus := fun j => if j = 0 then { s.cpus 0 with arch := b, control := d }
                           else s.cpus j }

def issue (g : Graph) (s : State) : Option State := do
  let c ← context s
  let a := cpu s
  guard (!a.stopped)
  let bs ← g.lookup (a.rip.toNat, c)
  let bytes := fetch s.memory a.rip.toNat bs.length
  if bytes == [0x0f, 0x05] then none else
    let i ← decode bytes
    return retire s (X86.step ⟨i.op, bs.length⟩ a) (update c (a.rip + BitVec.ofNat 64 bs.length) i)

def machine (g : Graph) : MachineSemantics platform :=
  ⟨fun s l t => l = .tau ∧ issue g s = some t⟩

def code (g : Graph) : LinkedFlow.Code := g.map fun ((pc, _), bs) => ((pc, false), bs)

def invariant (g : Graph) (base : Val) (s : State) : Prop :=
  LinkedFlow.Bound (code g) s.memory ∧ ready g base (cpu s) (context s)

def finished (trap : Bool) (s : State) : Prop :=
  context s = none ∨ (trap = true ∧ fetch s.memory (cpu s).rip.toNat 2 = [0x0f, 0x05])

def guarantee (base : Val) (peak : Nat) (s t : State) : Prop :=
  s.memory = t.memory ∧ preserves base peak (cpu s).mem (cpu t).mem

/-- The machine follows a decoded edge, including the whole continuation
stack at its destination. Only an outer return can discard the context. -/
def Follows (g : Graph) (s t : State) : Prop :=
  ∃ c bs i, context s = some c ∧ (((cpu s).rip.toNat, c), bs) ∈ g ∧
    decode bs = some i ∧ i ≠ .syscall ∧
    ∀ d, context t = some d →
      ((cpu t).rip.toNat, d) ∈ targets c ((cpu s).rip + BitVec.ofNat 64 bs.length) i

theorem progressAlong {g : Graph} {peak entry : Nat} {trap : Bool} {base : Val} {s : State}
    (ok : check g peak trap entry = true) (inv : invariant g base s) :
    (finished trap s ∧ issue g s = none) ∨
    ∃ t, issue g s = some t ∧ guarantee base peak s t ∧ invariant g base t ∧ Follows g s t := by
  obtain ⟨bound, live⟩ := inv
  cases ctx : context s with
  | none => exact .inl ⟨.inl ctx, by simp [issue, ctx]⟩
  | some c =>
    rw [ctx] at live
    obtain ⟨bs, found⟩ := Option.isSome_iff_exists.mp live.2.1
    have row : (((cpu s).rip.toNat, c), bs) ∈ g := by
      obtain ⟨xs, ys, rfl, _⟩ := List.lookup_eq_some_iff.mp found
      simp
    have bytes : fetch s.memory (cpu s).rip.toNat bs.length = bs :=
      bound _ (List.mem_map.mpr ⟨_, row, rfl⟩)
    have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ row
    simp only [checkRow, Bool.and_eq_true, BitVec.ofNat_toNat, BitVec.setWidth_eq] at checked
    obtain ⟨i, dec, good⟩ := (Option.any_eq_true _ _).mp checked.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at good
    obtain ⟨⟨⟨kind, legal⟩, permit⟩, edges⟩ := good
    by_cases cut : bs = [0x0f, 0x05]
    · subst bs
      have eq : i = .syscall := Option.some.inj (dec.symm.trans (by rfl))
      subst i
      change fetch s.memory (cpu s).rip.toNat 2 = [0x0f, 0x05] at bytes
      exact .inl ⟨.inr ⟨permit, bytes⟩, by simp [issue, ctx, live.1, guard, found, bytes]⟩
    have run : i ≠ .syscall := by
      intro eq
      subst i
      simp [Action.cut, cut] at kind
    obtain ⟨same, after⟩ := advance (cpu s) i bs.length live run
      legal permit (indexed_sound edges)
    let t := retire s (X86.step ⟨i.op, bs.length⟩ (cpu s))
      (update c ((cpu s).rip + BitVec.ofNat 64 bs.length) i)
    refine .inr ⟨t, ?_, ⟨rfl, ?_⟩, ⟨bound, ?_⟩, c, bs, i, ctx, row, dec, run, ?_⟩
    · simp [issue, ctx, live.1, guard, found, bytes, cut, dec, t]
    · simpa [t, retire, cpu] using same
    · simpa [t, retire, cpu, context] using after
    · intro d hd
      -- Instantiate the successor obligation with exactly the decoded
      -- targets. No property of the bytes at the next PC is used here.
      let nr := (cpu s).rip + BitVec.ofNat 64 bs.length
      let dst : Graph := (targets c nr i).map fun key => (key, [])
      have has (k : Key) : (dst.lookup k).isSome = true ↔ k ∈ targets c nr i := by
        simp [dst]
        constructor
        · rintro ⟨_, _, _, _, h, rfl, _⟩
          exact h
        · exact fun h => ⟨[], k.1, k.2.1, k.2.2, h, rfl, rfl⟩
      have hits : linked dst c nr i = true :=
        List.all_eq_true.mpr fun k hk => (has k).mpr hk
      have next : ready dst base (cpu t) (context t) := by
        simpa [t, retire, cpu, context] using
          (advance (cpu s) i bs.length live run legal permit hits).2
      rw [hd] at next
      exact (has _).mp next.2.1

theorem progress {g : Graph} {peak entry : Nat} {trap : Bool} {base : Val} {s : State}
    (ok : check g peak trap entry = true) (inv : invariant g base s) :
    (finished trap s ∧ issue g s = none) ∨
    ∃ t, issue g s = some t ∧ guarantee base peak s t ∧ invariant g base t := by
  rcases progressAlong ok inv with stop | ⟨t, step, safe, next, _⟩
  · exact .inl stop
  · exact .inr ⟨t, step, safe, next⟩

def summary (g : Graph) (peak : Nat) (trap : Bool) : Solver.CallGraph.Summary platform Nat where
  rely _ _ := True
  contract entry init :=
    let base := (cpu init).regs.get .rsp
    { pre := fun s => invariant g base s ∧ context s = some initial ∧ (cpu s).rip.toNat = entry
      post := fun s => invariant g base s ∧ s.memory = init.memory ∧
        preserves base peak (cpu init).mem (cpu s).mem ∧
        (finished trap s ∨ ∃ t, issue g s = some t)
      rely := fun _ _ => True
      guarantee := guarantee base peak
      traceSafe := fun _ => True }

theorem sound {g : Graph} {peak entry : Nat} {trap : Bool}
    (ok : check g peak trap entry = true) : (summary g peak trap).Valid (machine g) := by
  intro x init pre _
  let base := (cpu init).regs.get .rsp
  have one : ∀ s l t, invariant g base s → (machine g).step s l t →
      guarantee base peak s t ∧ invariant g base t := by
    rintro s l t inv ⟨_, step⟩
    rcases progress ok inv with ⟨_, stop⟩ | ⟨u, edge, safe⟩
    · simp [stop] at step
    · cases Option.some.inj (edge.symm.trans step)
      exact safe
  have ind := Reachable.invariant_induction (M := machine g) (init := init)
    (Inv := fun s => invariant g base s ∧ s.memory = init.memory ∧
      preserves base peak (cpu init).mem (cpu s).mem)
    ⟨pre.1, rfl, fun _ _ => rfl⟩ (by
      rintro s l t ⟨inv, text, data⟩ edge
      obtain ⟨⟨codeEq, mem⟩, next⟩ := one s l t inv edge
      exact ⟨next, codeEq.symm.trans text, fun q h => (mem q h).trans (data q h)⟩)
  refine ⟨pre, fun s l t path edge => (one s l t (ind s path).1 edge).1,
    ?_, fun _ _ _ => trivial⟩
  intro s path
  obtain ⟨inv, text, data⟩ := ind s path
  refine ⟨inv, text, data, ?_⟩
  rcases progress ok inv with ⟨done, _⟩ | ⟨t, edge, _⟩
  · exact .inl done
  · exact .inr ⟨t, edge⟩

open Solver.Machine.Relocation

def Verified (addr bias : Nat) (g : Graph) (peak : Nat) (trap : Bool) : Prop :=
  (∀ s : State, context s = some initial → (cpu s).stopped = false →
    (cpu s).rip.toNat = addr + bias → LinkedFlow.Bound (code g) s.memory →
    ContractSatisfied (machine g) s ((summary g peak trap).contract (addr + bias) s)) ∧
  ∀ file l, LinkedImage.layout file bias = some l →
    LinkedImage.valid l (fun _ => 0) = true → LinkedFlow.Projects l (code g) →
    ∀ (values : Nat → BitVec 64) (s : State), context s = some initial →
      (cpu s).stopped = false → (cpu s).rip.toNat = addr + bias →
      let t := { s with memory := load (patch l.img (l.fixes values)) s.memory }
      ContractSatisfied (machine g) t ((summary g peak trap).contract (addr + bias) t)

theorem verified {addr bias peak : Nat} {g : Graph} {trap : Bool}
    (ok : check g peak trap (addr + bias) = true) : Verified addr bias g peak trap := by
  have run : ∀ s : State, context s = some initial → (cpu s).stopped = false →
      (cpu s).rip.toNat = addr + bias → LinkedFlow.Bound (code g) s.memory →
      ContractSatisfied (machine g) s ((summary g peak trap).contract (addr + bias) s) := by
    intro s start live rip bytes
    apply sound ok (addr + bias) s _ trivial
    refine ⟨⟨bytes, ?_⟩, start, rip⟩
    rw [start]
    exact ⟨live, by simpa only [rip] using (Bool.and_eq_true_iff.mp ok).1,
      by simp [initial], by simp [initial, intact]⟩
  exact ⟨run, fun _ _ _ valid span values s start live rip =>
    run { s with memory := load (patch _ _) s.memory } start live rip
      (LinkedFlow.bound values valid span _)⟩

/-- Reject recursive call sites and inconsistent loop heights during
search. Acceptance depends on the replay of every proposed successor. -/
def discover (l : LinkedImage.Layout) (width : Nat → Nat) (start extent budget : Nat) :
    Option (Nat × Bool × Graph) := do
  let mut todo : List Key := [(start, initial)]
  let mut g : Graph := []
  let mut seen : Std.HashMap (Nat × Slots) Val := ∅
  let mut peak := 0
  let mut trap := false
  for _ in [:2 * budget + 2] do
    let (pc, c) :: rest := todo | break
    todo := rest
    if let some off := seen[(pc, c.2)]? then
      guard (off == c.1)
      continue
    seen := seen.insert (pc, c.2) c.1
    let n := width pc
    guard (0 < n && n ≤ 15)
    let bs ← LinkedImage.project l pc n
    let i ← decode bs
    let nr := BitVec.ofNat 64 (pc+n)
    let localPC := start ≤ pc && pc < start+extent
    guard (!localPC || pc+n ≤ start+extent)
    let depth := (-c.1).toNat
    peak := max peak depth
    match i with
    | .call _ =>
      guard (!c.2.any fun s => s.2 == nr)
      peak := max peak (depth + 8)
    | .push _ => peak := max peak (depth + 8)
    | .store _ k _ => peak := max peak (-(c.1+k)).toNat
    | .syscall => trap := true
    | _ => pure ()
    guard (peak < 2^63 && allowed peak trap c nr i)
    g := ((pc, c), bs) :: g
    todo := targets c nr i ++ todo
  g := g.mergeSort fun a b => a.1.1 ≤ b.1.1
  guard (todo.isEmpty && peak < 2^63 && check g peak trap start)
  return (peak, trap, g)

abbrev Row := Nat × Nat × List (Nat × Nat) × List Nat

def graphOf (rows : List Row) : Graph :=
  rows.map fun (pc, off, slots, bs) =>
    ((pc, BitVec.ofNat 64 off, slots.map fun (k, v) => (BitVec.ofNat 64 k, BitVec.ofNat 64 v)),
      bs.map UInt8.ofNat)

def rowsOf (g : Graph) : List Row :=
  g.map fun ((pc, off, slots), bs) =>
    (pc, off.toNat, slots.map fun (k, v) => (k.toNat, v.toNat), bs.map UInt8.toNat)

end Solver.Certificate.LinkedStack
