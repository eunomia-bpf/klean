import Solver.Core.MustReach
import Solver.Certificate.Translation

/-! Cutpoints in a linked, sequential, read-only loop. The two sides share
data bytes. A local certificate may inspect a finite straight-line segment,
but a cycle can close only by re-establishing the relation. -/
namespace Solver.Certificate.CutpointTV
open Klean.Llvm Solver.Core Solver.Certificate.LinkedValue
open Solver.Certificate.Translation Solver.Certificate.Translation.Symbolic
open Solver.Machine.Image
open Solver.Binary (Graph Bound)
open Klean.Llvm.Effect (Control)

inductive EdgeKind where
  | entry | backedge | exit | stutterSSA | stutterBin
  deriving DecidableEq

structure FrameMap where
  cfa : X86.Val
  spills : List (String × X86.Val) := []
  saved : List X86.GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

abbrev LoopFootprint := X86.Val → Prop

def Stable (p : X86.Val) (writes : LoopFootprint) := ¬ writes p

theorem stable_read {m m' : X86.Mem} {writes : LoopFootprint} {p}
    (frame : ∀ q, ¬ writes q → m'.read q = m.read q) (h : Stable p writes) :
    m'.read p = m.read p := frame p h

inductive RelAtom where
  | reg (name : String) (reg : X86.GPR)
  | affine (index : String) (base stride : X86.Val) (ptr : X86.GPR)
  | frame (layout : FrameMap)
  | stable (address : X86.Val) (writes : LoopFootprint)

def RelAtom.holds (start a : X86.Cpu) (r : Rt) : RelAtom → Prop
  | .reg n g => r.get n = some (.word (a.regs.get g).toNat)
  | .affine n base stride g => ∃ i, r.get n = some (.word i) ∧
      a.regs.get g = base + stride * BitVec.ofNat 64 i
  | .frame f => a.regs.get .rsp + 8 = f.cfa ∧
      (∀ g ∈ f.saved, a.regs.get g = start.regs.get g) ∧
      ∀ s ∈ f.spills, r.get s.1 = some (.word (a.readMem .q (f.cfa + s.2)).toNat)
  | .stable p w => Stable p w ∧ a.mem.read p = start.mem.read p

abbrev RelInv := X86.Cpu → Control → Prop

/-- The progress condition excludes infinite stuttering at a cut. -/
def Progress (old new nb ns : Nat) : EdgeKind → Prop
  | .stutterSSA => ns = 0 ∧ 0 < nb ∧ new < old
  | .stutterBin => nb = 0 ∧ 0 < ns ∧ new < old
  | _ => 0 < nb ∧ 0 < ns

/-- Both traces consist of silent steps. The normal-load handler in
Translation reads the very memory preserved by the binary segment. -/
def Path (text : PhysicalMemory) (a : X86.Cpu) (x : Control) (b : X86.Cpu) (y : Control)
    (nb ns : Nat) : Prop :=
  b.mem = a.mem ∧
  (∃ ws : List Nat, ws.length = nb ∧ Modular.Segment text a b ws) ∧
  ∀ u, SSA.control u = x → ∃ v, SSA.control v = y ∧
    Steps (Load.src a.mem) u (List.replicate ns .tau) v

theorem Path.trans {text a x b y c z nb ns mb ms}
    (p : Path text a x b y nb ns) (q : Path text b y c z mb ms) :
    Path text a x c z (nb + mb) (ns + ms) := by
  obtain ⟨h, ⟨ws, rfl, left⟩, src⟩ := p
  obtain ⟨k, ⟨vs, rfl, right⟩, tgt⟩ := q
  refine ⟨k.trans h, ⟨_, List.length_append, left.trans right⟩, fun u hu => ?_⟩
  obtain ⟨v, hv, l⟩ := src u hu
  obtain ⟨w, hw, r⟩ := tgt v hv
  rw [h] at r
  exact ⟨w, hw, by rw [← List.replicate_append_replicate]; exact l.trans r⟩

def Decreases (measure : Option (X86.Cpu → Nat)) (a b : X86.Cpu) : Prop :=
  match measure with
  | none => True
  | some r => r b + 1 = r a

def Round (measure : Option (X86.Cpu → Nat)) (text : PhysicalMemory) (inv post : RelInv) (rank : X86.Cpu → Control → Nat)
    (a : X86.Cpu) (x : Control) :=
  ∃ b y nb ns kind, Path text a x b y nb ns ∧
    Progress (rank a x) (rank b y) nb ns kind ∧
    if kind = .exit then post b y else inv b y ∧ Decreases measure a b

/-- Each invocation yields a joint return or a prefix through arbitrarily
many cuts. The segment counts are independent of the instruction lengths. -/
theorem sound {measure text} {inv post : RelInv} {rank a x}
    (entry : inv a x)
    (preserve : ∀ c u, inv c u → Round measure text inv post rank c u) (n : Nat) :
    ∃ b y nb ns, Path text a x b y nb ns ∧
      (post b y ∨ (inv b y ∧ n ≤ nb + ns ∧
        ((∀ c u, rank c u = 0) → n ≤ nb ∧ n ≤ ns) ∧
        ∀ r, measure = some r → r b + n = r a)) := by
  induction n generalizing a x with
  | zero =>
    exact ⟨a, x, 0, 0, ⟨rfl, ⟨[], rfl, .refl _ _⟩,
      fun u h => ⟨u, h, .refl _⟩⟩, .inr ⟨entry, Nat.zero_le _, by simp, by simp⟩⟩
  | succ n ih =>
    obtain ⟨b, y, nb, ns, kind, path, progress, last⟩ := preserve a x entry
    split at last
    · exact ⟨_, _, _, _, path, .inl last⟩
    obtain ⟨c, z, mb, ms, tail, done⟩ := ih last.1
    refine ⟨_, _, _, _, path.trans tail, done.imp_right fun h => ⟨h.1, ?_⟩⟩
    obtain ⟨bound, sync, count⟩ := h.2
    refine ⟨?_, ?_, ?_⟩
    · cases kind <;> simp [Progress] at progress <;> omega
    · intro zero
      have := sync zero
      cases kind <;> simp [Progress, zero] at progress <;> omega
    · rintro r rfl
      have d : r b + 1 = r a := last.2
      rw [← d, ← count r rfl, Nat.add_assoc]

/-- Direct correspondence for the sequential profile. Only the ABI frame
and returned value are visible at a return. -/
def frame (a b : X86.Cpu) : Prop :=
  b.regs.get .rsp = a.regs.get .rsp ∧ b.regs.get .rbx = a.regs.get .rbx ∧
  b.regs.get .rbp = a.regs.get .rbp ∧ b.regs.get .r12 = a.regs.get .r12 ∧
  b.regs.get .r13 = a.regs.get .r13 ∧ b.regs.get .r14 = a.regs.get .r14 ∧
  b.regs.get .r15 = a.regs.get .r15

def retCpu (a : X86.Cpu) :=
  { a.setReg .q .rsp (Modular.sp a + 8) with rip := Modular.dst a }

def transferOp : X86.Op → Bool
  | .jcc .. | .jmp .. => true
  | _ => false

/-- A rotated loop can first fall through the cut on its way in.
Only close it after visiting the cut or jumping back to it. -/
def walk (g : Graph) (header : Nat) (k : Bool → X86.Cpu → Prop) : Nat → Bool → X86.Cpu → Prop
  | 0, _, _ => False
  | fuel+1, seen, a =>
    match g.find? (fun b => b.1 == a.rip.toNat) with
    | some (atPc, .user i) =>
      let go := fun (b : X86.Cpu) =>
        if b.rip.toNat == header && transferOp i.op && (seen || decide (header ≤ atPc)) then k false b
        else walk g header k fuel (seen || atPc == header) b
      match i.op with
      | .ret => k true a
      | .jcc cc d =>
        let nr := BitVec.ofNat 64 atPc + BitVec.ofNat 64 i.len
        fork (cc.eval a.flags)
          (X86.canonical (nr + d) = true ∧ go (a.setRip (nr + d)))
          (go (a.setRip nr))
      | .jmp (.rel d) =>
        let dst := BitVec.ofNat 64 atPc + BitVec.ofNat 64 i.len + d
        X86.canonical dst = true ∧ go (a.setRip dst)
      | _ =>
        let c := machineStep i a
        let pc := BitVec.ofNat 64 atPc + BitVec.ofNat 64 i.len
        c.stopped = false ∧ c.mem = a.mem ∧ Modular.sp c = Modular.sp a ∧ c.rip = pc ∧
          go { c with rip := pc, ms := none, mem := a.mem }
    | _ => False

theorem walk_sound {g code text header k fuel seen} {a : X86.Cpu}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code text)
    (live : a.stopped = false) (canon : X86.canonical (Modular.dst a) = true)
    (ok : walk g header k fuel seen a)
    (stack : ∀ b, k true b → Modular.sp b = Modular.sp a) :
    ∃ (done : Bool) (b : X86.Cpu) (ws : List Nat), 0 < ws.length ∧ b.stopped = false ∧ b.mem = a.mem ∧ k done b ∧
      Modular.Segment text a (if done then retCpu b else b) ws := by
  induction fuel generalizing a seen with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at ok
    dsimp only at ok
    split at ok
    next pc i hit =>
      have rip : pc = a.rip.toNat := by simpa using List.find?_some hit
      subst pc
      have member := List.mem_of_find?_eq_some hit
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at ok
      obtain ⟨n, edge⟩ := Modular.fetched lift bound live member
      have follow (c : X86.Cpu) (eq : machineStep i a = c) (running : c.stopped = false)
          (mem : c.mem = a.mem) (sp : Modular.sp c = Modular.sp a)
          (rest : if c.rip.toNat == header && transferOp i.op && (seen || decide (header ≤ a.rip.toNat)) then k false c
                else walk g header k fuel (seen || a.rip.toNat == header) c) :
          ∃ (done : Bool) (b : X86.Cpu) (ws : List Nat), 0 < ws.length ∧ b.stopped = false ∧ b.mem = a.mem ∧ k done b ∧
            Modular.Segment text a (if done then retCpu b else b) ws := by
        rw [eq] at edge
        split at rest
        · exact ⟨false, c, [n], Nat.succ_pos _, running, mem, rest, edge⟩
        have can : X86.canonical (Modular.dst c) = true := by
          simpa only [Modular.dst, X86.Cpu.readMem, sp, mem] using canon
        obtain ⟨d, b, ws, _, l, h, good, tail⟩ :=
          ih running can rest (fun b hb => (stack b hb).trans sp.symm)
        exact ⟨d, b, [n] ++ ws, by simp, l, h.trans mem, good, edge.trans tail⟩
      split at ok
      · next op =>
        rcases i with ⟨o, n'⟩
        change o = _ at op
        subst o
        have eq : machineStep ⟨.ret, n'⟩ a = retCpu a := by
          simp [machineStep, X86.step, live, retCpu, Modular.dst, Modular.sp,
            show X86.canonical (a.readMem .q (a.regs.get .rsp)) = true from canon]
        rw [eq] at edge
        exact ⟨true, a, [n], Nat.succ_pos _, live, rfl, ok, edge⟩
      · next cc d op =>
        rcases i with ⟨o, n'⟩
        change o = _ at op
        subst o
        cases h : cc.eval a.flags
        · exact follow (a.setRip (a.rip + BitVec.ofNat 64 n')) (by simp [machineStep, X86.step, live, h]) live rfl rfl (ok.2 h)
        · obtain ⟨can, go⟩ := ok.1 h
          exact follow (a.setRip (a.rip + BitVec.ofNat 64 n' + d)) (by simp [machineStep, X86.step, live, h, X86.Cpu.setRipChecked, can]; rfl)
            live rfl rfl go
      · next d op =>
        rcases i with ⟨o, n'⟩
        change o = _ at op
        subst o
        obtain ⟨can, go⟩ := ok
        exact follow (a.setRip (a.rip + BitVec.ofNat 64 n' + d)) (by simp [machineStep, X86.step, live, X86.Cpu.setRipChecked, can]; rfl)
          live rfl rfl go
      · obtain ⟨active, mem, sp, pc', rest⟩ := ok
        have run : (machineStep i a).ms = none := by simpa [X86.Cpu.stopped] using active
        rw [← pc', ← run, ← mem] at rest
        exact follow _ rfl active mem sp rest
    · contradiction

/-- Scale an arbitrary SSA index without assuming it fits a signed offset. -/
theorem scaled (r : Rt) (empty : r.mem = Mem.empty) (x : X86.Val) (elem : Ty)
    (n : String) (i : Word) (reg : r.get n = some (.word i)) :
    gepOf r.mem elem (Load.external x) r [⟨.i 64, .reg n⟩] =
      some (Load.external (x + BitVec.ofNat 64 i * BitVec.ofNat 64 (allocSize elem))) := by
  have blk (v : X86.Val) : blockOf (Load.external v) = 1 := by
    unfold blockOf Load.external ptrOf
    have := v.isLt
    omega
  have ofs : ofsOf (Load.external x) = x.toNat := by
    unfold ofsOf Load.external ptrOf
    have := x.isLt
    omega
  have idx : BitVec.ofInt 64 (signedOf 64 i) = BitVec.ofNat 64 i := by
    unfold signedOf
    split
    · rw [BitVec.ofInt_natCast]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      omega
  have cast (t : Int) : mask 64 t = (BitVec.ofInt 64 t).toNat := by
    rw [mask, BitVec.toNat_ofInt, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
  have val : evalVal r 64 (.reg n) = some i := by simp [evalVal, evalScalar, reg, Scalar.concrete]
  simp only [gepOf, gepOf.loop, idxVal, Ty.bits, val, pure, beq_self_eq_true,
    ↓reduceIte, blk, ofs, cast, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, idx, empty]
  rw [show ptrOf 1 (x + BitVec.ofNat 64 i * BitVec.ofNat 64 (allocSize elem)).toNat =
    Load.external (x + BitVec.ofNat 64 i * BitVec.ofNat 64 (allocSize elem)) from rfl, blk]
  rfl

/-- Address-only projection for shared flat pointers. The load handler
returns untagged words, whereas object GEP requires a block identity.
Make byte offsets explicit modular arithmetic in the projected Fn. This
profile makes no object provenance or inbounds claim. -/
def addressView (f : Fn) : Fn :=
  { f with blocks := f.blocks.map fun b =>
    { b with body := b.body.map fun s =>
      match s.body with
      | .gep (.i 8) base [⟨.i 64, off⟩] =>
        { s with body := .binop .add {} 64 base off }
      | .ptrtoint 64 v => { s with body := .binop .add {} 64 v (.int 64 0) }
      | _ => s } }

/-- Single-index aggregate addressing in the flat view. The proposer
checks freshness of the intermediate name against the complete Fn. -/
def scaledView (f : Fn) : Fn :=
  { f with blocks := (addressView f).blocks.map fun b =>
    { b with body := b.body.flatMap fun s =>
      match s.result, s.body with
      | some dst, .gep elem base [⟨.i 64, off⟩] =>
        [⟨some (dst ++ ".stride"), .binop .mul {} 64 off (.int 64 (allocSize elem))⟩,
         ⟨some dst, .binop .add {} 64 base (.reg (dst ++ ".stride"))⟩]
      | _, _ => [s] } }

def next (f : Effect.Frame) : Prop × Effect.Outcome :=
  match f.block.body with
  | ⟨dst, .gep (.i 8) (.reg n) [⟨_, .int _ k⟩]⟩ :: rest =>
    match f.rt.get n with
    | some (.word v) =>
      let x := BitVec.ofNat 64 v
      (v = Load.external x ∧ f.rt.mem = Mem.empty,
        .tau (Effect.resume f rest (f.rt.bindResult dst (.word (Load.external (x + BitVec.ofInt 64 k))))))
    | _ => (False, Load.request f)
  | ⟨dst, .gep elem (.reg n) [⟨.i 64, .reg j⟩]⟩ :: rest =>
    match f.rt.get n, f.rt.get j with
    | some (.word v), some (.word i) =>
      let x := BitVec.ofNat 64 v
      (v = Load.external x ∧ f.rt.mem = Mem.empty,
        .tau (Effect.resume f rest (f.rt.bindResult dst (.word
          (Load.external (x + BitVec.ofNat 64 i * BitVec.ofNat 64 (allocSize elem)))))))
    | _, _ => (False, Load.request f)
  | ⟨_, .binop .sub ⟨false, false, _, _⟩ ..⟩ :: _
  | ⟨_, .binop .add ⟨false, false, _, _⟩ _ _ (.int ..)⟩ :: _ =>
    (True, localStep f)
  | ⟨dst, .binop .add ⟨false, true, false, false⟩ 64 lhs (.int _ 1)⟩ :: rest =>
    match evalScalar f.rt 64 lhs with
    | some (.word x) =>
      let sum := (BitVec.ofNat 64 x).toNat + 1
      (maskU 64 sum = sum, .tau (Effect.resume f rest (f.rt.bindResult dst (.word sum))))
    | _ => (False, Load.request f)
  | _ => (True, Load.request f)

theorem next_eq {f} (ok : (next f).1) : (next f).2 = Effect.next Load.resolve f := by
  unfold next at *
  split at * <;> try exact Load.request_eq f
  · next dst n ty w k rest body =>
    split at * <;> try contradiction
    next v reg =>
      obtain ⟨eq, empty⟩ := ok
      rw [eq] at reg
      exact (Load.readGep (indices := [.word (mask ty.bits k)]) body reg rfl rfl
        (Load.external_gep _ empty _ _ _ _)).symm
  · next dst elem n j rest body =>
    split at * <;> try contradiction
    next v i reg arg =>
      obtain ⟨eq, empty⟩ := ok
      rw [eq] at reg
      exact (Load.readGep (indices := [.word i]) body reg
        (by simp [evalScalar, arg]) rfl (scaled _ empty _ _ _ _ arg)).symm
  · next dst _ _ w lhs rhs rest body =>
    simp only [localStep, body]
    split
    · next x y hx hy =>
      simp only [Effect.next, body, Effect.internal, applyInstr, hx, hy]
      simp [evalBinary, deferred, evalBinop, Nat.add_comm]
    · simp [Effect.next, body, Effect.internal]
  · next dst _ _ w lhs bits c rest body =>
    simp only [localStep, body]
    split
    · next x val =>
      simp only [Effect.next, body, Effect.internal, applyInstr, val]
      simp [evalScalar, evalBinary, deferred, evalBinop, Nat.add_comm]
    · simp [Effect.next, body, Effect.internal]
  · next dst lhs bits rest body =>
    split at * <;> try contradiction
    next x val =>
      have eq : maskU 64 ((BitVec.ofNat 64 x).toNat + 1) = (BitVec.ofNat 64 x).toNat + 1 := ok
      have lt := Nat.mod_lt ((BitVec.ofNat 64 x).toNat + 1) (by decide : 0 < 2^64)
      change maskU 64 _ < _ at lt
      rw [eq] at lt
      simp at lt eq
      simp [Effect.next, body, Effect.internal, applyInstr, val, evalBinary, deferred,
        evalBinop, show evalScalar f.rt 64 (.int bits 1) = some (.word 1) from rfl, eq,
        show ¬(18446744073709551615 : Nat) ≤ x % 18446744073709551616 from Nat.not_le.mpr (Nat.lt_of_succ_lt_succ lt)]

def read (m : X86.Mem) (head latch : String) (k : Control → Prop) : Nat → Control → Prop
  | fuel+1, .running f =>
    let go := fun (label : String) =>
      (f.fn.blocks.find? (fun b => b.label == label)).isSome = true ∧
      if f.block.label == latch && label == head then k (jump f label)
      else read m head latch k fuel (jump f label)
    match f.block.body, f.block.term with
    | [], .cbr c t e =>
      match controlWord f.rt 1 c with
      | some v => fork (v != 0) (go t) (go e)
      | none => False
    | [], .br t => go t
    | _, _ =>
      (next f).1 ∧
      match (next f).2 with
      | .tau y => read m head latch k fuel y
      | .vis (.load .normal p n .none) cont => read m head latch k fuel (cont (Load.reply m p n))
      | .ret (.word v) => k (.halted (.word v))
      | _ => False
  | _, _ => False

theorem read_sound {m head latch k fuel x} (ok : read m head latch k fuel x) :
    ∃ y n, k y ∧ 0 < n ∧ ∀ u, SSA.control u = x →
      ∃ v, SSA.control v = y ∧ Steps (Load.src m) u (List.replicate n .tau) v := by
  induction fuel generalizing x with
  | zero => contradiction
  | succ fuel ih =>
    cases x with
    | halted | faulted => contradiction
    | running f =>
      have follow (y : Control)
          (edge : ∀ u, SSA.control u = .running f → (Load.src m).step u .tau (SSA.set u y))
          (rest : k y ∨ read m head latch k fuel y) :
          ∃ z n, k z ∧ 0 < n ∧ ∀ u, SSA.control u = .running f →
            ∃ v, SSA.control v = z ∧ Steps (Load.src m) u (List.replicate n .tau) v := by
        rcases rest with last | more
        · exact ⟨y, 1, last, by decide, fun u h => ⟨_, by simp [SSA.control, SSA.set, Effect.setControl],
            Steps.single (edge u h)⟩⟩
        obtain ⟨z, n, hz, _, tail⟩ := ih more
        refine ⟨z, n+1, hz, Nat.succ_pos _, fun u h => ?_⟩
        obtain ⟨v, hv, steps⟩ := tail (SSA.set u y) (by simp [SSA.control, SSA.set, Effect.setControl])
        exact ⟨v, hv, by rw [List.replicate_succ]; exact .step (edge u h) steps⟩
      have branch (label : String) (body : f.block.body = [])
          (term : Effect.localTerm f.block.term = true)
          (hit : (f.fn.blocks.find? (fun b => b.label == label)).isSome = true)
          (exit : finish f.rt f.fn.ret f.block.term = some (.jump label)) :
          Effect.next Load.resolve f = .tau (jump f label) := by
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hit
        simp [Effect.next, body, term, exit, Symbolic.jump, hb]
      rw [read] at ok
      dsimp only at ok
      split at ok
      · next c t e body term =>
        split at ok
        · next v val =>
          cases h : v != 0
          · have jumpOk := branch e body (by rw [term]; rfl) (by first | exact (ok.2 h).1 | exact (ok.1 h).1) (by simp only [term, finish, val, Option.bind_eq_bind, Option.bind_some, h]; rfl)
            exact follow _ (fun u hu => .tau u f _ hu jumpOk)
              (by have := (ok.2 h).2; split at this <;> simp [this])
          · have jumpOk := branch t body (by rw [term]; rfl) (by first | exact (ok.2 h).1 | exact (ok.1 h).1) (by simp only [term, finish, val, Option.bind_eq_bind, Option.bind_some, h]; rfl)
            exact follow _ (fun u hu => .tau u f _ hu jumpOk)
              (by have := (ok.1 h).2; split at this <;> simp [this])
        · contradiction
      · next t body term =>
        exact follow _ (fun u hu => .tau u f _ hu (branch t body (by rw [term]; rfl) ok.1
          (by rw [term]; rfl))) (by have := ok.2; split at this <;> simp [this])
      · obtain ⟨valid, rest⟩ := ok
        rw [next_eq valid] at rest
        split at rest
        · next y h => exact follow y (fun u hu => .tau u f _ hu h) (.inr rest)
        · next p n cont h => exact follow _ (fun u hu =>
            .vis u u f _ cont _ _ hu h ⟨p, n, rfl, rfl, rfl, rfl⟩) (.inr rest)
        · next v h => exact follow _ (fun u hu => .ret u f _ hu h) (.inl rest)
        · contradiction

/-- A retraction describes live SSA words as expressions over the current
CPU. Dead temporaries may be taken from the incoming register file. -/
structure Plan where
  pc : Nat
  header : Block
  latch : String
  regs : X86.Cpu → Rt → List (String × Scalar)
  countdown : Option (X86.Cpu → Nat) := none
  flat : Bool := false
  guard : X86.Cpu → Rt → Bool := fun _ _ => true

def inputs (flat : Bool) (f : Fn) (a : X86.Cpu) : List Word :=
  f.params.zipIdx.map fun ((_, ty), i) =>
    match flat, ty with
    | false, .ptr => Load.external (BitVec.ofNat 64 (argument a i))
    | _, _ => maskU ty.bits (argument a i)

def Plan.head (p : Plan) (f : Fn) (a : X86.Cpu) (r : Rt) : Control :=
  .running ⟨f, p.header, { r with mem := Mem.empty, privateBlocks := [], regs := p.regs a r, pred := p.latch, phiRegs := none }⟩

def sameRegs : List (String × Scalar) → List (String × Scalar) → Prop
  | [], [] => True
  | (n, .word x)::xs, (m, .word y)::ys => n = m ∧ x = y ∧ sameRegs xs ys
  | _, _ => False

theorem sameRegs_eq {xs ys} (h : sameRegs xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    rcases ys with _ | ⟨⟨m, v⟩, ys⟩
    · rcases x with ⟨_, w⟩; cases w <;> contradiction
    rcases x with ⟨n, w⟩
    cases w <;> cases v <;> try contradiction
    obtain ⟨rfl, rfl, rest⟩ := h
    rw [ih rest]

def checkEdge (p : Plan) (f : Fn) (a : X86.Cpu) (y : Control) (done : Bool) (b : X86.Cpu) :=
  frame a b ∧
  match done, y with
  | true, .halted (.word v) => maskU f.ret.bits (b.regs.get .rax).toNat = maskU f.ret.bits v
  | false, .running t =>
    b.rip = BitVec.ofNat 64 p.pc ∧ t.fn = f ∧ t.block = p.header ∧
    t.rt.mem = Mem.empty ∧ t.rt.privateBlocks = [] ∧ t.rt.pred = p.latch ∧
    t.rt.phiRegs = none ∧ sameRegs (p.regs b t.rt) t.rt.regs ∧ Decreases p.countdown a b ∧
    fork (p.guard b t.rt) True False
  | _, _ => False

def segment (f : Fn) (g : Graph) (p : Plan) (a : X86.Cpu) (x : Control) :=
  read a.mem p.header.label p.latch
    (fun y => walk g p.pc (checkEdge p f a y) (g.length + (g.takeWhile (fun i => i.1 < p.pc)).length) false a)
    (f.blocks.foldl (fun n b => n + b.body.length + 1) 0) x

def start (a : X86.Cpu) (pc : Nat) := { a with rip := BitVec.ofNat 64 pc, ms := none }

def Entry (f : Fn) (pc : Nat) (g : Graph) (p : Plan) :=
  ∀ cpu : X86.Cpu, let a := start cpu pc
    match Effect.enter f (inputs p.flat f a) { mem := Mem.empty } with
    | some x => segment f g p a x
    | none => False

def Back (f : Fn) (g : Graph) (p : Plan) :=
  ∀ (cpu : X86.Cpu) (r : Rt), let a := start cpu p.pc
    p.guard a r = true → segment f g p a (p.head f a r)

def Post (a : X86.Cpu) (w : Nat) : RelInv := fun b y =>
  ∃ c v, b = retCpu c ∧ frame a c ∧ c.mem = a.mem ∧ y = .halted (.word v) ∧
    maskU w (c.regs.get .rax).toNat = maskU w v

def Ready (a b : X86.Cpu) := b.stopped = false ∧ frame a b ∧ b.mem = a.mem

theorem frame_trans {a b c} (h : frame a b) (k : frame b c) : frame a c := by
  unfold frame at *
  simp_all

theorem round_checked {text code g f p root a x}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code text)
    (canon : X86.canonical (Modular.dst root) = true) (loop : Back f g p)
    (ready : Ready root a) (ok : segment f g p a x) :
    Round p.countdown text (fun b y => Ready root b ∧ segment f g p b y)
      (Post root f.ret.bits) (fun _ _ => 0) a x := by
  obtain ⟨live, saved, mem⟩ := ready
  have can : X86.canonical (Modular.dst a) = true := by
    simpa only [Modular.dst, X86.Cpu.readMem, Modular.sp, saved.1, mem] using canon
  obtain ⟨y, n, runs, pos, src⟩ := read_sound ok
  obtain ⟨d, b, ws, size, active, keep, ⟨fr, rest⟩, path⟩ :=
    walk_sound lift bound live can runs (fun _ h => h.1.1)
  have fr' := frame_trans saved fr
  cases d
  · cases y with
    | halted | faulted => contradiction
    | running t =>
      obtain ⟨rip, fn, block, empty, priv, pred, phi, regs, dec, guard⟩ := rest
      have eq : start b p.pc = b := by
        have run : b.ms = none := by simpa [X86.Cpu.stopped] using active
        simp [start, ← rip, ← run]
      have ctrl : p.head f b t.rt = .running t := by
        simp [Plan.head, sameRegs_eq regs, ← fn, ← block, ← empty, ← priv, ← pred, ← phi]
      have check := loop b t.rt
      dsimp only at check
      rw [eq, ctrl] at check
      have good : p.guard b t.rt = true := by
        cases h : p.guard b t.rt
        · exact (guard.2 h).elim
        · rfl
      exact ⟨b, _, _, _, .backedge, ⟨keep, ⟨ws, rfl, path⟩, src⟩, ⟨size, pos⟩,
        ⟨⟨active, fr', keep.trans mem⟩, check good⟩, dec⟩
  · cases y with
    | running | faulted => contradiction
    | halted value =>
      cases value with
      | poison => contradiction
      | word v =>
        exact ⟨retCpu b, _, _, _, .exit, ⟨keep, ⟨ws, rfl, path⟩, src⟩, ⟨size, pos⟩,
          b, v, rfl, fr', keep.trans mem, rfl, rest⟩

open Solver.EndToEnd.Simulation

/-- Expose the ordinary simulation interface. A tagged SSA pointer is
observed at the return width, just as at the ABI boundary. -/
def observes (w : Nat) (s : System) (u : SSA.State) :=
  output w s = (SSA.result u).map (maskU w)

def forward (m : X86.Mem) (w : Nat) : ForwardSim machine (silent (Load.src m)) some :=
  cutpoints machine (Load.src m) (observes w) (fun _ _ _ => True)

theorem align {m w s z u t n}
    (steps : Steps machine s (List.replicate (n+1) .tau) z) (last : widths z = [])
    (empty : SSA.result u = none) (final : observes w z t)
    (path : (silent (Load.src m)).step u .tau t) :
    (forward m w).rel s u := by
  change Alignment machine (Load.src m) (observes w) (fun _ _ _ => True) s u
  induction n generalizing s with
  | zero =>
    cases steps with
    | step edge rest =>
      cases rest
      refine .move ?_ trivial edge (unique edge) path (.done final ?_)
      · change issue _ = some _ at edge
        cases h : widths s <;> simp [issue, h, observes, output, empty] at edge ⊢
      · intro l b step
        change issue z = some (l,b) at step
        simp [issue, last] at step
  | succ n ih =>
    rw [List.replicate_succ] at steps
    cases steps with
    | step edge rest =>
      refine .move ?_ trivial edge (unique edge) ⟨rfl, 0, .refl _⟩ (ih rest)
      change issue _ = some _ at edge
      cases h : widths s <;> simp [issue, h, observes, output, empty] at edge ⊢

def Refines (text : PhysicalMemory) (a : X86.Cpu) (x : Control) (w : Nat) :=
  ∃ ws, ∀ u, SSA.control u = x →
    (forward a.mem w).rel (initial text a ws) u

theorem Path.forward_sim {text a x b y nb ns w}
    (path : Path text a x b y nb ns) (post : Post a w b y)
    (running : ∃ f, x = .running f) :
    Refines text a x w := by
  obtain ⟨f, rfl⟩ := running
  obtain ⟨_, ⟨ws, rfl, bin⟩, src⟩ := path
  obtain ⟨c, v, rfl, fr, _, rfl, value⟩ := post
  refine ⟨ws, fun u start => ?_⟩
  obtain ⟨t, halt, steps⟩ := src u start
  obtain ⟨z, exec, _, cpu, last⟩ :=
    bin (initial text a ws) [] rfl rfl (List.append_nil _).symm
  have final : observes w z t := by
    simp [observes, output, last, cpu, retCpu, X86.Cpu.setReg, SSA.result, halt, value]
  cases ws with
  | nil =>
    cases exec
    change a = retCpu c at cpu
    have bad := congrArg (fun d : X86.Cpu => d.regs.get .rsp) cpu
    change a.regs.get .rsp = c.regs.get .rsp + 8 at bad
    rw [fr.1] at bad
    have h := congrArg BitVec.toNat bad
    simp [BitVec.toNat_add] at h
    omega
  | cons n ns =>
    exact align exec last (by simp [SSA.result, start]) final ⟨rfl, _, steps⟩

theorem frame_map {a b : X86.Cpu} (h : frame a b) (r : Rt) :
    RelAtom.holds a b r (.frame { cfa := a.regs.get .rsp + 8 }) := by
  simp [RelAtom.holds, h.1]
  exact h.2

/-- Unbounded refinement for the installed graph. A countdown turns the
finite-prefix alternative into total correctness at its successor. -/
def Universal (file : Solver.Binary.Artifact.File) (f : Fn) (pc : Nat) (xs : Chunks)
    (flat : Bool) (measure : Option (X86.Cpu → Nat)) :=
  Installed file f pc xs ∧ ∃ img, parse file.bytes false = some img ∧
    ∀ a : X86.Cpu, a.stopped = false → a.rip.toNat = pc →
    X86.canonical (Modular.dst a) = true →
    ∃ x, Effect.enter f (inputs flat f a) { mem := Mem.empty } = some x ∧
      ∀ before (n : Nat), ∃ b y nb ns, Path (load img before) a x b y nb ns ∧
        ((Post a f.ret.bits b y ∧ Refines (load img before) a x f.ret.bits) ∨ (Ready a b ∧ n ≤ nb ∧ n ≤ ns ∧
          ∀ r, measure = some r → r b + n = r a))

theorem validate {file f pc xs g p}
    (installed : Installed file f pc xs)
    (lift : Solver.Binary.lift (Solver.Binary.layout pc xs) = some g)
    (entry : Entry f pc g p) (loop : Back f g p) :
    Universal file f pc xs p.flat p.countdown := by
  obtain ⟨img, parsed, raw⟩ := installed.2
  refine ⟨installed, img, parsed, fun a live rip canon => ?_⟩
  have eq : start a pc = a := by
    have run : a.ms = none := by simpa [X86.Cpu.stopped] using live
    simp [start, ← rip, ← run]
  have first := entry a
  dsimp only at first
  rw [eq] at first
  split at first
  next x enter =>
    refine ⟨x, enter, fun before n => ?_⟩
    have ready : Ready a a := ⟨live, by simp [frame], rfl⟩
    obtain ⟨b, y, nb, ns, path, result⟩ := sound
      (inv := fun c u => Ready a c ∧ segment f g p c u) (a := a) (x := x)
      ⟨ready, first⟩ (fun _ _ h => round_checked lift
        (Solver.Binary.Control.bound_chunks (raw before)) canon loop h.1 h.2) n
    exact ⟨b, y, nb, ns, path, result.imp
      (fun h => ⟨h, path.forward_sim h (by
        unfold Effect.enter at enter
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at enter
        obtain ⟨_, _, hx⟩ := enter
        cases hx
        exact ⟨_, rfl⟩)⟩)
      fun h => ⟨h.1.1, (h.2.2.1 (fun _ _ => rfl)).1, (h.2.2.1 (fun _ _ => rfl)).2, h.2.2.2⟩⟩
  · contradiction

/-- A shared-load execution ending in a return fixes both the value and
the maximum length of any prefix. Determinism supplies a common bound for
the successors of a MustReach proof, even without a finite state space. -/
private theorem terminal_bound {m : X86.Mem} {P : Nat → Prop} {u : SSA.State}
    (total : MustReach (Load.src m).edge
      (fun t => ∃ v, SSA.control t = .halted (.word v) ∧ P v) u) :
    ∃ n, ∀ tr t, Steps (Load.src m) u tr t →
      tr.length ≤ n ∧ ∀ v, SSA.control t = .halted (.word v) → P v := by
  induction total with
  | done post =>
    obtain ⟨v, halt, ok⟩ := post
    refine ⟨0, fun tr t run => ?_⟩
    cases run with
    | refl => exact ⟨Nat.le_refl _, by simpa [halt]⟩
    | step edge _ => cases edge <;> simp_all [SSA.control]
  | next progress _ ih =>
    obtain ⟨t, l, edge⟩ := progress
    obtain ⟨n, bound⟩ := ih t ⟨l, edge⟩
    refine ⟨n+1, fun tr z run => ?_⟩
    cases run with
    | refl =>
      refine ⟨Nat.zero_le _, fun v halt => ?_⟩
      cases edge <;> simp_all [SSA.control]
    | step first rest =>
      cases Load.deterministic m _ _ _ _ _ edge first
      obtain ⟨le, post⟩ := bound _ _ rest
      exact ⟨Nat.succ_le_succ le, post⟩

/-- Transfer a total SSA return property through the installed simulation.
The source proof rules out arbitrarily long prefixes, so the certificate
needs no machine countdown. Observe only the ABI bits of the return. -/
theorem Universal.transfer {file f pc xs flat measure} {a : X86.Cpu} {P : Nat → Prop}
    (sim : Universal file f pc xs flat measure)
    (live : a.stopped = false) (rip : a.rip.toNat = pc)
    (canon : X86.canonical (Modular.dst a) = true)
    (total : ∀ x, Effect.enter f (inputs flat f a) { mem := Mem.empty } = some x →
      ∀ u, SSA.control u = x → MustReach (Load.src a.mem).edge
        (fun t => ∃ v, SSA.control t = .halted (.word v) ∧ P (maskU f.ret.bits v)) u) :
    ∃ img x, parse file.bytes false = some img ∧
      Effect.enter f (inputs flat f a) { mem := Mem.empty } = some x ∧
      ∀ before, ∃ b y nb ns, Path (load img before) a x b y nb ns ∧
        Post a f.ret.bits b y ∧ Refines (load img before) a x f.ret.bits ∧
        P (maskU f.ret.bits (b.regs.get .rax).toNat) := by
  obtain ⟨_, img, parsed, run⟩ := sim
  obtain ⟨x, enter, cuts⟩ := run a live rip canon
  refine ⟨img, x, parsed, enter, fun before => ?_⟩
  let u : SSA.State :=
    ⟨fun _ => ⟨⟨a, .user, fun _ => 0, fun _ => 0, 0, false, []⟩, x, fun _ => none, ()⟩,
      before, (), fun _ => (), (), (), ()⟩
  obtain ⟨n, bound⟩ := terminal_bound (total x enter u rfl)
  obtain ⟨b, y, nb, ns, path, result⟩ := cuts before (n+1)
  obtain ⟨t, ctrl, steps⟩ := path.2.2 u rfl
  obtain ⟨le, post⟩ := bound _ _ steps
  rcases result with ⟨done, ref⟩ | ⟨_, _, long, _⟩
  · refine ⟨b, y, nb, ns, path, done, ref, ?_⟩
    obtain ⟨c, v, rfl, _, _, rfl, eq⟩ := done
    change P (maskU f.ret.bits (c.regs.get .rax).toNat)
    rw [eq]
    exact post v ctrl
  · rw [List.length_replicate] at le
    omega

theorem mergedByte (x y : X86.Val) :
    X86.Value.trunc .b (x &&& 18446744073709551360#64 ||| X86.Value.trunc .b y) =
      X86.Value.trunc .b y :=
  X86.Value.trunc_writeView .b x y

theorem lowByte (x y : X86.Val) :
    maskU 8 (x &&& 18446744073709551360#64 ||| X86.Value.trunc .b y).toNat =
      maskU 8 y.toNat := by
  simpa [truncNat, X86.Size.bits, maskU] using congrArg BitVec.toNat (mergedByte x y)

theorem flagBit (x y : X86.Val) :
    maskU 1 (x &&& 18446744073709551360#64 ||| y).toNat = maskU 1 y.toNat := by
  rw [maskU, BitVec.toNat_or, BitVec.toNat_and, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  simp [maskU]

theorem scaledDiff (x y : X86.Val) :
    X86.Value.trunc .d (X86.Value.trunc .d x - X86.Value.trunc .d y) * 8#64 =
      BitVec.ofNat 64 (((4294967296 + x.toNat % 4294967296 - y.toNat % 4294967296) %
        4294967296 % 18446744073709551616) * 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, truncNat, X86.Size.bits, BitVec.toNat_sub]
  omega

theorem wordAddress (n : Nat) : BitVec.ofNat 64 (maskU 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [maskU]

theorem decTwo (x : X86.Val) : x - 1#64 + 2#64 = x + 1#64 := by
  rw [show 2#64 = 1#64 + 1#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem incDec (x : X86.Val) : 1#64 + (x - 1#64) = x := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem incTwo (x : X86.Val) : x + 1#64 + 1#64 = x + 2#64 := by
  rw [BitVec.add_assoc]
  rfl

theorem fourAdd (x : X86.Val) : 4#64 + x = x + 4#64 := BitVec.add_comm ..

theorem oneAdd (x : X86.Val) : 1#64 + x = x + 1#64 := BitVec.add_comm ..

macro "cutpoint_arith" : tactic => `(tactic|
  (first
    | rfl
    | (simp (config := { failIfUnchanged := false }) only
        [wordAddress, BitVec.ofNat_add, X86.Value.trunc_q, mergedByte, lowByte, flagBit, BitVec.mul_one, BitVec.ofNat_toNat, BitVec.setWidth_eq,
         Load.external_word, flatExternal, BitVec.and_self, BitVec.xor_self, BitVec.add_zero, BitVec.zero_add,
         ↓lowSub, X86.Value.trunc_trunc, incDec, decTwo, incTwo, fourAdd, oneAdd, BitVec.sub_add_cancel]
       all_goals simp (config := { failIfUnchanged := false }) [zeroTest, truncNat, X86.Mem.readSize,
         X86.Size.bytes, X86.Size.bits, maskU, wordMod, BitVec.toNat_add, Word]
       all_goals intros
       all_goals try omega
       all_goals repeat' split at *
       all_goals simp_all (config := { failIfUnchanged := false })
         [Load.external, ptrOf, truncNat, X86.Size.bits, BitVec.add_comm] <;> omega)))

end Solver.Certificate.CutpointTV
