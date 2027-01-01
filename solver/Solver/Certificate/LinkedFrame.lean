import Solver.Certificate.LinkedStack

/-! Recover the entry values of the six nonvolatile integer registers at
every instruction, through a near return or the first direct call. The
graph gives one stack layout per PC. A join must agree on the location
of every save, even on paths that do not use the register again. -/
namespace Solver.Certificate.LinkedFrame
open Solver.Core Solver.Machine.Image X86
open LinkedStack (Action decode preserves intact writable spill)

local instance : LawfulBEq GPR where
  eq_of_beq := by intro a b; cases a <;> cases b <;> decide +revert
  rfl := by intro a; cases a <;> rfl

def nonvolatile (r : GPR) : Bool :=
  decide (r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15])

abbrev Saves := List (GPR × Val)
abbrev Frame := Val × Saves
abbrev Graph := List (Nat × Frame × List UInt8)

def initial : Frame := (0, [])

def slots (s : Saves) (value : GPR → Val) : LinkedStack.Slots :=
  s.map fun (r, k) => (k, value r)

def recover (entry : Regs) (s : Saves) (a : Cpu) : Prop :=
  intact (entry.get .rsp) a.mem (slots s entry.get) ∧
  ∀ r, nonvolatile r = true → r ∉ s.map Prod.fst → a.regs.get r = entry.get r

def canWrite (peak : Nat) (s : Saves) (z : Size) (off : Val) : Bool :=
  writable peak (slots s (fun _ => 0)) z off

private theorem permitted {peak : Nat} {s : Saves} {z : Size} {off : Val}
    (ok : canWrite peak s z off = true) (entry : Regs) :
    writable peak (slots s entry.get) z off = true := by
  simpa [canWrite, writable, slots, List.all_map, Function.comp_def] using ok

def save (f : Frame) (r : GPR) : Frame :=
  (f.1 - 8, if nonvolatile r then (r, f.1 - 8) :: f.2 else f.2)

def restore (f : Frame) (r : GPR) : Frame :=
  (f.1 + 8, if nonvolatile r then f.2.tail else f.2)

def next (f : Frame) : Action → Frame
  | .push (.reg r false) => save f r
  | .pop r => restore f r
  | .adjust sub v => (if sub then f.1 - v else f.1 + v, f.2)
  | _ => f

def allowed (peak : Nat) (f : Frame) (nr : Val) : Action → Bool
  | .simple d i => i.valid && decide (d ≠ .rsp) &&
      (!nonvolatile d || decide (d ∈ f.2.map Prod.fst))
  | .adjust .. => true
  | .store z k x => !x.isMem && canWrite peak f.2 z (f.1 + k)
  | .push (.reg r false) => decide (r ∉ f.2.map Prod.fst) && canWrite peak f.2 .q (f.1 - 8)
  | .push _ => false
  | .pop r => decide (r ≠ .rsp) && (!nonvolatile r || decide (f.2.head? = some (r, f.1)))
  | .call k => canonical (nr + k) && canonical nr && canWrite peak f.2 .q (f.1 - 8)
  | .branch _ k | .jump k => canonical (nr + k)
  | .ret => decide (f = initial)
  | .syscall => false

def successors (nr : Val) : Action → List Nat
  | .call _ | .ret => []
  | .branch _ k => [(nr + k).toNat, nr.toNat]
  | .jump k => [(nr + k).toNat]
  | _ => [nr.toNat]

def atPC (g : Graph) (pc : Nat) (f : Frame) : Bool :=
  (g.lookup pc).any fun p => decide (p.1 = f)

def edges (g : Graph) (f : Frame) (nr : Val) (i : Action) : Bool :=
  (successors nr i).all fun pc => atPC g pc (next f i)

def checkRow (g : Graph) (peak pc : Nat) (f : Frame) (bs : List UInt8) : Bool :=
  let nr := BitVec.ofNat 64 pc + BitVec.ofNat 64 bs.length
  decide (pc + bs.length < 2^64) && (decode bs).any fun i =>
    !i.op.lockIllegal && allowed peak f nr i && edges g f nr i

def check (g : Graph) (peak entry : Nat) : Bool :=
  atPC g entry initial && g.all fun (pc, f, bs) => checkRow g peak pc f bs

def ready (g : Graph) (entry : Regs) (a : Cpu) (f : Frame) : Prop :=
  a.stopped = false ∧ atPC g a.rip.toNat f = true ∧
  a.regs.get .rsp = entry.get .rsp + f.1 ∧ recover entry f.2 a

def exit (entry : Regs) (b : Cpu) (f : Frame) (nr : Val) : Action → Prop
  | .call k => b.stopped = false ∧ b.rip = nr + k ∧
      b.regs.get .rsp = entry.get .rsp + (f.1 - 8) ∧
      b.readMem .q (b.regs.get .rsp) = nr ∧ recover entry f.2 b
  | .ret => (∀ r, nonvolatile r = true → b.regs.get r = entry.get r) ∧
      let target := b.readMem .q (entry.get .rsp)
      if canonical target then
        b.stopped = false ∧ b.rip = target ∧ b.regs.get .rsp = entry.get .rsp + 8
      else b.stopped = true ∧ b.regs.get .rsp = entry.get .rsp
  | _ => False

private theorem other {r : GPR} (h : nonvolatile r = true) : GPR.rsp ≠ r := by
  rintro rfl
  contradiction

private theorem pushWord {entry : Regs} {a : Cpu} {f : Frame} {peak : Nat}
    (nr v : Val) (sp : a.regs.get .rsp = entry.get .rsp + f.1)
    (keep : recover entry f.2 a) (ok : canWrite peak f.2 .q (f.1 - 8) = true) :
    let b := (a.push .q v).setRip nr
    preserves (entry.get .rsp) peak a.mem b.mem ∧
    b.regs.get .rsp = entry.get .rsp + (f.1 - 8) ∧
    b.readMem .q (b.regs.get .rsp) = v ∧ recover entry f.2 b := by
  have safe := spill v (permitted ok entry) keep.1
  have eq : a.regs.get .rsp - 8 = entry.get .rsp + (f.1 - 8) := by
    rw [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  simp only [Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Cpu.readMem,
    Value.writeView_q, Regs.get_set_same, Bool.false_eq_true, ite_false,
    show BitVec.ofNat 64 8 = 8 from rfl, eq, Solver.Machine.Arch.X86.readBack]
  exact ⟨safe.1, trivial, trivial, safe.2, fun r h m =>
    (Regs.get_set_ne _ _ _ _ (other h)).trans (keep.2 r h m)⟩

private theorem pushReg {entry : Regs} {a : Cpu} {f : Frame} {peak : Nat}
    (nr : Val) (r : GPR) (sp : a.regs.get .rsp = entry.get .rsp + f.1)
    (keep : recover entry f.2 a) (fresh : r ∉ f.2.map Prod.fst)
    (ok : canWrite peak f.2 .q (f.1 - 8) = true) :
    let b := (a.push .q (a.regs.get r)).setRip nr
    preserves (entry.get .rsp) peak a.mem b.mem ∧
    b.regs.get .rsp = entry.get .rsp + (save f r).1 ∧ recover entry (save f r).2 b := by
  obtain ⟨safe, rsp, word, rest⟩ := pushWord nr (a.regs.get r) sp keep ok
  refine ⟨safe, rsp, ?_⟩
  simp only [save]
  split
  · rename_i h
    rw [rsp, keep.2 r h fresh] at word
    rw [keep.2 r h fresh] at rest ⊢
    refine ⟨?_, fun q hq m => rest.2 q hq (fun hit => m (List.mem_cons_of_mem _ hit))⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hit
    · exact word
    · exact rest.1 _ hit
  · exact rest

private theorem popReg {entry : Regs} {a : Cpu} {f : Frame}
    (nr : Val) (r : GPR) (sp : a.regs.get .rsp = entry.get .rsp + f.1)
    (keep : recover entry f.2 a)
    (ok : nonvolatile r = true → f.2.head? = some (r, f.1)) :
    let b := ((a.popValue .q).2.setReg .q r (a.popValue .q).1).setRip nr
    recover entry (restore f r).2 b := by
  simp only [restore, Cpu.popValue, Cpu.setReg, Cpu.setRip, Value.writeView_q,
    Bool.false_eq_true, ite_false]
  split
  · rename_i h
    obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp (ok h)
    rw [eq] at keep ⊢
    refine ⟨fun s hs => keep.1 s (List.mem_cons_of_mem _ hs), ?_⟩
    intro q hq m
    by_cases same : r = q
    · subst q
      rw [Regs.get_set_same, sp]
      exact keep.1 (f.1, entry.get r) (by simp [slots])
    rw [Regs.get_set_ne _ _ _ _ same, Regs.get_set_ne _ _ _ _ (other hq)]
    exact keep.2 q hq (by simpa [Ne.symm same] using m)
  · rename_i h
    refine ⟨keep.1, fun q hq m => ?_⟩
    have ne : r ≠ q := by rintro rfl; contradiction
    rw [Regs.get_set_ne _ _ _ _ ne, Regs.get_set_ne _ _ _ _ (other hq)]
    exact keep.2 q hq m

set_option maxHeartbeats 1800000 in
theorem advance {g : Graph} {peak : Nat} {entry : Regs} {f : Frame}
    (a : Cpu) (i : Action) (n : Nat) (h : ready g entry a f)
    (legal : i.op.lockIllegal = false)
    (ok : allowed peak f (a.rip + BitVec.ofNat 64 n) i = true)
    (links : edges g f (a.rip + BitVec.ofNat 64 n) i = true) :
    let nr := a.rip + BitVec.ofNat 64 n
    let b := X86.step ⟨i.op, n⟩ a
    preserves (entry.get .rsp) peak a.mem b.mem ∧
    if (successors nr i).isEmpty then exit entry b f nr i else ready g entry b (next f i) := by
  obtain ⟨live, _, sp, keep⟩ := h
  have refl : preserves (entry.get .rsp) peak a.mem a.mem := fun _ _ => rfl
  cases i <;>
    simp only [edges, successors, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at links <;>
    simp only [successors, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
  case syscall => contradiction
  case simple d i =>
    simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
    obtain ⟨mem, rip, alive, regs⟩ := LinkedFlow.scalar_frame d i n a live legal ok.1.1
    simp only [Action.op, ready, mem, rip, alive, regs .rsp ok.1.2, recover]
    refine ⟨refl, trivial, links, sp, keep.1, fun r hr m => ?_⟩
    have diff : d ≠ r := by
      rintro rfl
      exact m (ok.2.resolve_left (by simp [hr]))
    exact (regs r diff).trans (keep.2 r hr m)
  case adjust sub v =>
    cases sub <;>
      simp only [Action.op, Bool.false_eq_true, ↓reduceIte, X86.step, live, next] <;>
      refine ⟨refl, live, links, ?_, keep.1, fun r h m => ?_⟩
    all_goals first
      | exact (Regs.get_set_ne _ _ _ _ (other h)).trans (keep.2 r h m)
      | simp [Cpu.setRip, Cpu.writeOperand, Cpu.setReg, Cpu.readOperand, Cpu.getReg,
          wellFormed2, Operand.isMem, Flags.addResult, Flags.subResult, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  case store z k x =>
    obtain ⟨src, permit⟩ := Bool.and_eq_true_iff.mp ok
    have form : wellFormed2 (.mem {base := some .rsp, disp := k}) x = true := src
    simp only [Action.op] at legal
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Action.op, form,
      Bool.not_true, Cpu.writeOperand]
    have ea : Ea.addr {base := some .rsp, disp := k} a (a.rip + BitVec.ofNat 64 n) =
        entry.get .rsp + (f.1 + k) := by
      change a.regs.get .rsp + 0#64 + k = _
      rw [BitVec.add_zero, sp, BitVec.add_assoc]
    rw [ea]
    have safe := spill (a.readOperand z (a.rip + BitVec.ofNat 64 n) x) (permitted permit entry) keep.1
    exact ⟨safe.1, live, links, sp, safe.2, keep.2⟩
  case push x =>
    match x with
    | .reg r false =>
      obtain ⟨fresh, permit⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Action.op, X86.step, live, Bool.false_eq_true, ite_false, Cpu.readOperand,
        Cpu.getReg, Value.trunc_q]
      obtain ⟨safe, rsp, regs⟩ := pushReg (a.rip + BitVec.ofNat 64 n) r sp keep
        (of_decide_eq_true fresh) permit
      exact ⟨safe, live, links, rsp, regs⟩
    | .reg _ true | .imm _ | .mem _ => contradiction
  case pop d =>
    simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
    simp only [Action.op, X86.step, live, Bool.false_eq_true, ite_false, Cpu.writeOperand]
    refine ⟨refl, live, links, ?_, popReg _ d sp keep (fun h => ok.2.resolve_left (by simp [h]))⟩
    simp [Cpu.popValue, Cpu.setReg, Cpu.setRip, Regs.get_set_ne _ _ _ _ ok.1,
      next, restore, sp, Size.bytes, BitVec.add_assoc]
  case branch cond k =>
    simp only [allowed] at ok
    simp only [X86.step, legal, live, Bool.false_eq_true, ite_false]
    simp only [Action.op, Cpu.setRipChecked, ok, ↓reduceIte]
    split
    · exact ⟨refl, live, links.1, sp, keep⟩
    · exact ⟨refl, live, links.2, sp, keep⟩
  case jump k =>
    simp only [allowed] at ok
    simp only [Action.op, X86.step, live, Cpu.setRipChecked, ok, ↓reduceIte]
    exact ⟨refl, live, links, sp, keep⟩
  case call k =>
    simp only [allowed, Bool.and_eq_true] at ok
    simp only [Action.op, X86.step, live, ok.1.1, ↓reduceIte, exit]
    let nr := a.rip + BitVec.ofNat 64 n
    have saved := pushWord (nr+k) nr sp keep ok.2
    exact ⟨saved.1, live, rfl, saved.2⟩
  case ret =>
    have eq : f = initial := of_decide_eq_true ok
    subst f
    simp [initial] at sp
    have regs : ∀ r, nonvolatile r = true → a.regs.get r = entry.get r :=
      fun r hr => keep.2 r hr (by simp [initial])
    simp only [Action.op] at legal
    simp only [Action.op, X86.step, live, legal, Bool.false_eq_true, ite_false, sp, exit]
    split
    · rename_i canon
      refine ⟨refl, fun r hr => (Regs.get_set_ne _ _ _ _ (other hr)).trans (regs r hr), ?_⟩
      simp only [Cpu.readMem] at canon
      simp [Cpu.setReg, Cpu.readMem, canon, Cpu.stopped, show a.ms.isSome = false from live]
    · rename_i fail
      have ms : a.ms = none := by simpa [Cpu.stopped] using live
      simp only [Cpu.readMem] at fail
      simp [Cpu.halt, ms, Cpu.readMem, Cpu.stopped, fail, sp, refl]
      exact regs

open LinkedLeaf (platform State cpu done retire)

def code (g : Graph) : LinkedFlow.Code := g.map fun (pc, _, bs) => ((pc, false), bs)

/-- Only instruction lengths come from the graph. Saves, offsets and
successor addresses are proof annotations, never execution inputs. -/
def issue (g : Graph) (s : State) : Option State := do
  let a := cpu s
  guard (!done s && !a.stopped)
  let (_, bs) ← g.lookup a.rip.toNat
  let i ← decode (fetch s.memory a.rip.toNat bs.length)
  guard (!i.cut)
  let nr := a.rip + BitVec.ofNat 64 bs.length
  return retire s (X86.step ⟨i.op, bs.length⟩ a) (successors nr i).isEmpty

def machine (g : Graph) : MachineSemantics platform :=
  ⟨fun s l t => l = .tau ∧ issue g s = some t⟩

def invariant (g : Graph) (entry : Regs) (s : State) : Prop :=
  LinkedFlow.Bound (code g) s.memory ∧
  if done s then
    ∃ pc f bs i, g.lookup pc = some (f, bs) ∧ decode bs = some i ∧
      exit entry (cpu s) f (BitVec.ofNat 64 pc + BitVec.ofNat 64 bs.length) i
  else ∃ f, ready g entry (cpu s) f

def guarantee (entry : Regs) (peak : Nat) (s t : State) : Prop :=
  s.memory = t.memory ∧ preserves (entry.get .rsp) peak (cpu s).mem (cpu t).mem

theorem progress {g : Graph} {entry : Regs} {peak start : Nat} {s : State}
    (ok : check g peak start = true) (inv : invariant g entry s) (run : done s = false) :
    ∃ t, issue g s = some t ∧ guarantee entry peak s t ∧ invariant g entry t := by
  obtain ⟨bound, inv⟩ := inv
  simp only [run, Bool.false_eq_true, ite_false] at inv
  obtain ⟨f, live⟩ := inv
  obtain ⟨⟨frame, bs⟩, found, eq⟩ := (Option.any_eq_true _ _).mp live.2.1
  have same : frame = f := of_decide_eq_true eq
  subst frame
  have row : ((cpu s).rip.toNat, f, bs) ∈ g := by
    obtain ⟨xs, ys, rfl, _⟩ := List.lookup_eq_some_iff.mp found
    simp
  have bytes : fetch s.memory (cpu s).rip.toNat bs.length = bs :=
    bound _ (List.mem_map.mpr ⟨_, row, rfl⟩)
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ row
  simp only [checkRow, Bool.and_eq_true, BitVec.ofNat_toNat, BitVec.setWidth_eq] at checked
  obtain ⟨i, dec, good⟩ := (Option.any_eq_true _ _).mp checked.2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at good
  obtain ⟨⟨legal, permit⟩, links⟩ := good
  have cut : i.cut = false := by cases i <;> first | rfl | contradiction
  obtain ⟨safe, post⟩ := advance (cpu s) i bs.length live legal permit links
  let nr := (cpu s).rip + BitVec.ofNat 64 bs.length
  let b := X86.step ⟨i.op, bs.length⟩ (cpu s)
  refine ⟨retire s b (successors nr i).isEmpty, ?_, ⟨rfl, ?_⟩, bound, ?_⟩
  · simp [issue, run, live.1, guard, found, bytes, dec, cut, b, nr]
  · simpa [cpu, retire, b] using safe
  · simp only [done, retire, cpu, ↓reduceIte]
    split at post
    · rename_i ended
      simp only [nr, cpu] at ended ⊢
      simp only [ended, ↓reduceIte]
      refine ⟨(cpu s).rip.toNat, f, bs, i, found, dec, ?_⟩
      simpa [b, cpu] using post
    · rename_i more
      simp only [nr, cpu] at more ⊢
      simp only [more]
      exact ⟨_, post⟩

def summary (g : Graph) (peak : Nat) : Solver.CallGraph.Summary platform Nat where
  rely _ _ := True
  contract start init :=
    let entry := (cpu init).regs
    { pre := fun s => invariant g entry s ∧ done s = false ∧ (cpu s).rip.toNat = start
      post := fun s => invariant g entry s ∧ s.memory = init.memory ∧
        preserves (entry.get .rsp) peak (cpu init).mem (cpu s).mem ∧
        (done s = true ∨ ∃ t, issue g s = some t)
      rely := fun _ _ => True
      guarantee := guarantee entry peak
      traceSafe := fun _ => True }

theorem sound {g : Graph} {peak start : Nat} (ok : check g peak start = true) :
    (summary g peak).Valid (machine g) := by
  intro x init pre _
  let entry := (cpu init).regs
  have one : ∀ s l t, invariant g entry s → (machine g).step s l t →
      guarantee entry peak s t ∧ invariant g entry t := by
    rintro s l t inv ⟨_, step⟩
    cases last : done s with
    | true => simp [issue, last, guard, failure] at step
    | false =>
      obtain ⟨u, edge, safe⟩ := progress ok inv last
      cases Option.some.inj (edge.symm.trans step)
      exact safe
  have ind := Reachable.invariant_induction (M := machine g) (init := init)
    (Inv := fun s => invariant g entry s ∧ s.memory = init.memory ∧
      preserves (entry.get .rsp) peak (cpu init).mem (cpu s).mem)
    ⟨pre.1, rfl, fun _ _ => rfl⟩ (by
      rintro s l t ⟨inv, text, data⟩ edge
      obtain ⟨⟨codeEq, mem⟩, next⟩ := one s l t inv edge
      exact ⟨next, codeEq.symm.trans text, fun q h => (mem q h).trans (data q h)⟩)
  refine ⟨pre, fun s l t path edge => (one s l t (ind s path).1 edge).1,
    ?_, fun _ _ _ => trivial⟩
  intro s path
  obtain ⟨inv, text, data⟩ := ind s path
  refine ⟨inv, text, data, ?_⟩
  cases last : done s with
  | true => exact .inl rfl
  | false =>
    obtain ⟨t, edge, _⟩ := progress ok inv last
    exact .inr ⟨t, edge⟩

open Solver.Machine.Relocation

def Verified (addr bias : Nat) (g : Graph) (peak : Nat) : Prop :=
  ∀ file l, LinkedImage.layout file bias = some l →
    LinkedImage.valid l (fun _ => 0) = true → LinkedFlow.Projects l (code g) →
    ∀ (values : Nat → BitVec 64) (s : State), done s = false →
      (cpu s).stopped = false → (cpu s).rip.toNat = addr + bias →
      let t := { s with memory := load (patch l.img (l.fixes values)) s.memory }
      ContractSatisfied (machine g) t ((summary g peak).contract (addr + bias) t)

theorem verified {addr bias peak : Nat} {g : Graph}
    (ok : check g peak (addr + bias) = true) : Verified addr bias g peak := by
  intro _ l _ valid span values s start live rip
  apply sound ok (addr + bias) _ _ trivial
  refine ⟨⟨LinkedFlow.bound values valid span _, ?_⟩, start, rip⟩
  rw [ite_eq_right (by change ¬done s = true; simp [start])]
  refine ⟨initial, live, ?_, ?_, ?_⟩
  · change atPC g (cpu s).rip.toNat initial = true
    rw [rip]
    exact (Bool.and_eq_true_iff.mp ok).1
  · simp [initial]
  · simp [initial, recover, slots, intact]

/-- The search stops at a direct call even if the callee has a separate
through-return proof. Both successors of a conditional stay in scope. -/
def discover (l : LinkedImage.Layout) (width : Nat → Nat) (start extent budget : Nat) :
    Option (Nat × Graph) := do
  let mut todo := [(start, initial)]
  let mut g : Graph := []
  let mut peak := 0
  for _ in [:2 * budget + 2] do
    let (pc, f) :: rest := todo | break
    todo := rest
    if let some (old, _) := g.lookup pc then
      guard (old = f)
      continue
    let n := width pc
    guard (0 < n && n ≤ 15)
    guard (!(start ≤ pc && pc < start+extent) || pc+n ≤ start+extent)
    let bs ← LinkedImage.project l pc n
    let i ← decode bs
    let nr := BitVec.ofNat 64 (pc+n)
    peak := max peak (-f.1).toNat
    match i with
    | .call _ | .push _ => peak := max peak ((-f.1).toNat + 8)
    | .store _ k _ => peak := max peak (-(f.1+k)).toNat
    | _ => pure ()
    guard (peak < 2^63 && allowed peak f nr i)
    g := (pc, f, bs) :: g
    todo := ((successors nr i).map fun p => (p, next f i)) ++ todo
  g := g.mergeSort fun a b => a.1 ≤ b.1
  guard (todo.isEmpty && check g peak start)
  return (peak, g)

abbrev Row := Nat × Nat × List (Nat × Nat) × List Nat

def graphOf (rows : List Row) : Graph :=
  rows.map fun (pc, off, saves, bs) =>
    (pc, (BitVec.ofNat 64 off, saves.map fun (r, k) =>
      (GPR.ofIndex (Fin.ofNat 16 r), BitVec.ofNat 64 k)), bs.map UInt8.ofNat)

def rowsOf (g : Graph) : List Row :=
  g.map fun (pc, (off, saves), bs) =>
    (pc, off.toNat, saves.map fun (r, k) => (r.index.val, k.toNat), bs.map UInt8.toNat)

end Solver.Certificate.LinkedFrame
