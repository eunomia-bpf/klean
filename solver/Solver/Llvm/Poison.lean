import Solver.Llvm.Loop

/-!
# Poison refinement of LLVM executions

Replacing poisoned registers by arbitrary values can only refine an execution:
whatever was defined stays defined, every branch takes the same direction and
every word already computed is unchanged. A certificate established with an
input left poisoned therefore holds for all values of that input.

The covered fragment is `monotoneInstr`. Stores are outside it because a
poisoned store leaves poisoned bytes in memory, which needs a memory relation.
`freeze` needs a relation between oracle choices, external calls need one
between oracle answers, and `gep` is checked more strictly than LLVM here.
-/
namespace Klean.Llvm.Poison

/-- `Below a b`: `b` is at least as defined as `a`. -/
def Below (a b : Scalar) : Prop := a = .poison ∨ a = b

/-- The equality refinement of defined values, observed through Option.
Using the concrete projection here also covers tagged addresses without narrowing. -/
theorem below_iff_concrete (a b : Scalar) :
    Below a b ↔ ∀ x, a.concrete = some x → b.concrete = some x := by
  cases a <;> cases b <;> simp [Below, Scalar.concrete, eq_comm]

theorem Below.refl (a : Scalar) : Below a a := .inr rfl

theorem Below.poison (b : Scalar) : Below .poison b := .inl rfl

theorem Below.word {v : Word} {b : Scalar} (h : Below (.word v) b) : b = .word v := by
  rcases h with h | h
  · cases h
  · exact h.symm

/-- Whatever `x` yields, `y` yields something related to it. -/
def Forward {α : Type} (R : α → α → Prop) (x y : Option α) : Prop :=
  ∀ a, x = some a → ∃ b, y = some b ∧ R a b

theorem binary {op : BinOp} {fl : Flags} {m : Nat} {a b a' b' : Scalar}
    (ha : Below a a') (hb : Below b b') :
    Forward Below (evalBinary op fl m a b) (evalBinary op fl m a' b') := by
  intro v hv
  cases a with
  | word x =>
    cases ha.word
    cases b with
    | word y => cases hb.word; exact ⟨v, hv, .refl v⟩
    | poison =>
      cases op <;> simp [evalBinary, deferred] at hv <;> subst hv <;>
        cases b' <;> exact ⟨_, rfl, .poison _⟩
  | poison =>
    cases b with
    | poison =>
      cases op <;> simp [evalBinary, deferred] at hv <;> subst hv <;>
        cases a' <;> cases b' <;> exact ⟨_, rfl, .poison _⟩
    | word y =>
      cases hb.word
      have poisoned : v = .poison := by
        cases op <;> simp [evalBinary, deferred] at hv <;>
          first | exact hv.symm | exact hv.2.symm
      subst poisoned
      suffices ∃ w, evalBinary op fl m a' (.word y) = some w by
        obtain ⟨w, hw⟩ := this
        exact ⟨w, hw, .poison w⟩
      cases a' with
      | poison => exact ⟨_, hv⟩
      | word x =>
        have bound : y % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have cast : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by simp
        have zero : signedOf m (y % 2 ^ m) = 0 → y % 2 ^ m = 0 := by
          have range : ∀ z q t : Nat, z < q →
              (if z < t then (z : Int) else (z : Int) - (q : Int)) = 0 → z = 0 := by
            intro z q t small h
            split at h <;> omega
          unfold signedOf
          rw [← cast]
          exact range _ _ _ bound
        cases op <;> simp only [evalBinary, deferred] <;> try exact ⟨_, rfl⟩
        all_goals
          split
          · exact ⟨_, rfl⟩
          · rename_i fails
            refine ⟨.poison, ite_eq_left ?_⟩
            simp [evalBinary, signedDivision, maskU] at hv
            simp only [evalBinop, BitVec.toNat_ofNat]
            grind

theorem zext {fw tw : Bits} {nneg : Bool} {a b : Scalar} (h : Below a b) :
    Below (evalZext fw tw nneg a) (evalZext fw tw nneg b) := by
  rcases h with rfl | rfl
  · cases nneg <;> exact .poison _
  · exact .refl _

theorem trunc {fw tw : Bits} {fl : Flags} {a b : Scalar} (h : Below a b) :
    Below (evalTrunc fw tw fl a) (evalTrunc fw tw fl b) := by
  rcases h with rfl | rfl
  · exact .poison _
  · exact .refl _

theorem map {f : Word → Word} {a b : Scalar} (h : Below a b) :
    Below (a.map f) (b.map f) := by
  rcases h with rfl | rfl
  · exact .poison _
  · exact .refl _

/-- Argument lists related position by position. -/
inductive ListBelow : List Scalar → List Scalar → Prop where
  | nil : ListBelow [] []
  | cons {a b as bs} : Below a b → ListBelow as bs → ListBelow (a :: as) (b :: bs)

theorem count {k : BitCount} {w : Nat} {as bs : List Scalar} (h : ListBelow as bs) :
    Forward Below (k.eval w as) (k.eval w bs) := by
  intro v hv
  cases h with
  | nil => cases k <;> simp [BitCount.eval] at hv
  | cons hx rest =>
    rename_i x x' _ _
    cases rest with
    | nil =>
      cases k <;> simp [BitCount.eval] at hv
      subst hv
      exact ⟨_, rfl, map hx⟩
    | cons hf tail =>
      rename_i flag flag' _ _
      cases tail with
      | cons => cases k <;> simp [BitCount.eval] at hv
      | nil =>
        cases flag with
        | poison => cases k <;> simp [BitCount.eval] at hv
        | word n =>
          cases hf.word
          rcases hx with rfl | rfl
          · by_cases small : n ≤ 1
            · cases k <;> simp [BitCount.eval, guard, small] at hv
              all_goals
                subst hv
                cases x' <;> simp [BitCount.eval, guard, small, Below.poison]
                all_goals repeat' split
                all_goals exact ⟨_, rfl⟩
            · cases k <;> simp [BitCount.eval, guard, small, failure] at hv
          · exact ⟨v, hv, .refl v⟩

theorem scalarOp {op : ScalarOp} {w : Nat} {as bs : List Scalar} (h : ListBelow as bs) :
    Forward Below (op.eval w as) (op.eval w bs) := by
  intro v hv
  cases op with
  | count k => exact count h v hv
  | reverse k =>
    cases h with
    | nil => simp [ScalarOp.eval, Reversal.eval] at hv
    | cons hx rest =>
      cases rest with
      | cons => simp [ScalarOp.eval, Reversal.eval] at hv
      | nil =>
        simp [ScalarOp.eval, Reversal.eval] at hv
        subst hv
        exact ⟨_, rfl, map hx⟩
  | funnelShift left =>
    match h, hv with
    | .cons (a := a) (b := a') ha (.cons (a := c) (b := c') hc (.cons (a := n) (b := n') hn .nil)), hv =>
      cases a <;> cases a' <;> simp [Below] at ha <;>
        cases c <;> cases c' <;> simp [Below] at hc <;>
        cases n <;> cases n' <;> simp [Below] at hn
      all_goals
        subst_vars
        simp [ScalarOp.eval] at hv ⊢
        try subst hv
        try simp [Below]
    | .nil, hv | .cons _ .nil, hv | .cons _ (.cons _ .nil), hv
    | .cons _ (.cons _ (.cons _ (.cons _ _))), hv => simp [ScalarOp.eval] at hv
  | limit signed high =>
    match h, hv with
    | .cons (a := a) (b := a') ha (.cons (a := c) (b := c') hc .nil), hv =>
      cases a <;> cases a' <;> simp [Below] at ha <;>
        cases c <;> cases c' <;> simp [Below] at hc
      all_goals
        subst_vars
        simp [ScalarOp.eval] at hv ⊢
        try subst hv
        try simp [Below]
    | .nil, hv | .cons _ .nil, hv | .cons _ (.cons _ (.cons _ _)), hv =>
      simp [ScalarOp.eval] at hv
  | saturate signed minus =>
    match h, hv with
    | .cons (a := a) (b := a') ha (.cons (a := c) (b := c') hc .nil), hv =>
      cases a <;> cases a' <;> simp [Below] at ha <;>
        cases c <;> cases c' <;> simp [Below] at hc
      all_goals
        subst_vars
        simp [ScalarOp.eval] at hv ⊢
        try subst hv
        try simp [Below]
    | .nil, hv | .cons _ .nil, hv | .cons _ (.cons _ (.cons _ _)), hv =>
      simp [ScalarOp.eval] at hv
  | abs =>
    match h, hv with
    | .cons (a := a) (b := a') ha (.cons (a := f) (b := f') hf .nil), hv =>
      cases f with
      | poison => simp [ScalarOp.eval] at hv
      | word flag =>
        cases hf.word
        rcases ha with rfl | rfl
        · by_cases small : flag ≤ 1
          · simp [ScalarOp.eval, guard, small] at hv
            subst hv
            cases a' <;> simp [ScalarOp.eval, guard, small, Below.poison]
            all_goals repeat' split
            all_goals exact ⟨_, rfl⟩
          · simp [ScalarOp.eval, guard, small, failure] at hv
        · exact ⟨v, hv, .refl v⟩
    | .nil, hv | .cons _ .nil, hv | .cons _ (.cons _ (.cons _ _)), hv =>
      simp [ScalarOp.eval] at hv

/-- Optional lookup results: the same names are bound, each at least as defined. -/
def OptBelow : Option Scalar → Option Scalar → Prop
  | none, none => True
  | some a, some b => Below a b
  | _, _ => False

abbrev Regs := List (String × Scalar)

def RegsBelow (a b : Regs) : Prop :=
  ∀ n, OptBelow ((a.find? (fun x => x.1 == n)).map Prod.snd)
    ((b.find? (fun x => x.1 == n)).map Prod.snd)

def SnapshotBelow : Option Regs → Option Regs → Prop
  | none, none => True
  | some a, some b => RegsBelow a b
  | _, _ => False

/-- Two states that differ only in how defined their registers are. -/
structure StateBelow (r t : Rt) : Prop where
  rest : t = { r with regs := t.regs, phiRegs := t.phiRegs }
  regs : RegsBelow r.regs t.regs
  snapshot : SnapshotBelow r.phiRegs t.phiRegs

theorem OptBelow.refl (a : Option Scalar) : OptBelow a a := by
  cases a
  · trivial
  · exact Below.refl _

theorem StateBelow.refl (r : Rt) : StateBelow r r := by
  refine ⟨rfl, fun n => .refl _, ?_⟩
  cases r.phiRegs
  · trivial
  · exact fun n => .refl _

theorem StateBelow.get {r t : Rt} (h : StateBelow r t) (n : String) :
    OptBelow (r.get n) (t.get n) := h.regs n

theorem evalScalar_below {r t : Rt} (h : StateBelow r t) (w : Nat) (v : Val) :
    Forward Below (evalScalar r w v) (evalScalar t w v) := by
  intro x hx
  cases v with
  | reg n =>
    have below := h.get n
    simp only [evalScalar] at hx ⊢
    rw [hx] at below
    cases e : t.get n with
    | none => simp [e, OptBelow] at below
    | some y => exact ⟨y, rfl, by simpa [e, OptBelow] using below⟩
  | glob n =>
    have addr : t.globalAddr = r.globalAddr := by rw [h.rest]
    exact ⟨x, by simpa [evalScalar, addr] using hx, .refl x⟩
  | globAddr n =>
    have addr : t.globalAddr = r.globalAddr := by rw [h.rest]
    exact ⟨x, by simpa [evalScalar, addr] using hx, .refl x⟩
  | arg i =>
    have args : t.args = r.args := by rw [h.rest]
    exact ⟨x, by simpa [evalScalar, args] using hx, .refl x⟩
  | _ => exact ⟨x, hx, .refl x⟩

theorem evalVal_below {r t : Rt} (h : StateBelow r t) {w : Nat} {v : Val} {x : Word}
    (hx : evalVal r w v = some x) : evalVal t w v = some x := by
  simp only [evalVal, Option.bind_eq_some_iff] at hx ⊢
  obtain ⟨a, ha, hc⟩ := hx
  obtain ⟨b, hb, below⟩ := evalScalar_below h w v a ha
  cases a with
  | poison => simp [Scalar.concrete] at hc
  | word y => cases below.word; exact ⟨_, hb, hc⟩

theorem controlWord_below {r t : Rt} (h : StateBelow r t) {w : Nat} {v : Val} {x : Word}
    (hx : controlWord r w v = some x) : controlWord t w v = some x := by
  simp only [controlWord, Option.map_eq_some_iff] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, evalVal_below h hy, rfl⟩

theorem evalList_below {α : Type} {r t : Rt} (h : StateBelow r t) (w : α → Nat) (v : α → Val)
    (xs : List α) :
    Forward ListBelow (xs.mapM fun a => evalScalar r (w a) (v a))
      (xs.mapM fun a => evalScalar t (w a) (v a)) := by
  induction xs with
  | nil => intro as has; simp at has; subst has; exact ⟨[], by simp, .nil⟩
  | cons x xs ih =>
    intro as has
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at has ⊢
    obtain ⟨a, ha, rest, hrest, rfl⟩ := has
    obtain ⟨b, hb, below⟩ := evalScalar_below h _ _ a ha
    obtain ⟨bs, hbs, belows⟩ := ih rest hrest
    exact ⟨b :: bs, ⟨b, hb, bs, hbs, rfl⟩, .cons below belows⟩

theorem find_set (r : Rt) (name other : String) (v : Scalar) :
    (r.set name v).get other = if other = name then some v else r.get other := by
  split
  next h => subst h; exact Loop.get_set_self _ _ _
  next h => exact Loop.get_set_ne _ _ h

theorem StateBelow.bind {r t : Rt} (h : StateBelow r t) (name : Option String)
    {a b : Scalar} (below : Below a b) :
    StateBelow (r.bindResult name a) (t.bindResult name b) := by
  cases name with
  | none => exact h
  | some name =>
    refine ⟨?_, fun n => ?_, h.snapshot⟩
    · simp only [Rt.bindResult, Rt.set]
      rw [h.rest]
    · change OptBelow ((r.set name a).get n) ((t.set name b).get n)
      rw [find_set, find_set]
      split
      · exact below
      · exact h.get n

theorem StateBelow.memory {r t : Rt} (h : StateBelow r t) (mem : Mem) :
    StateBelow { r with mem := mem } { t with mem := mem } := by
  refine ⟨?_, h.regs, h.snapshot⟩
  rw [h.rest]

theorem StateBelow.phiSource {r t : Rt} (h : StateBelow r t) :
    StateBelow r.phiSource t.phiSource := by
  refine ⟨?_, ?_, trivial⟩
  · simp only [Rt.phiSource]
    rw [h.rest]
  · have snapshot := h.snapshot
    simp only [Rt.phiSource]
    cases a : r.phiRegs <;> cases b : t.phiRegs <;> simp [a, b, SnapshotBelow] at snapshot
    · exact h.regs
    · exact snapshot

theorem StateBelow.remember {r t src src' : Rt} (h : StateBelow r t)
    (source : StateBelow src src') :
    StateBelow { r with phiRegs := some src.regs } { t with phiRegs := some src'.regs } := by
  refine ⟨?_, h.regs, source.regs⟩
  rw [h.rest]

theorem StateBelow.arrive {r t : Rt} (h : StateBelow r t) (label : String) :
    StateBelow (r.arrive label) (t.arrive label) := by
  refine ⟨?_, h.regs, trivial⟩
  simp only [Rt.arrive]
  rw [h.rest]

/-- Both runs draw the same choice. -/
private theorem StateBelow.havoc {r t : Rt} (h : StateBelow r t) (name : Option String) :
    StateBelow (r.havoc name) (t.havoc name) := by
  have choice : t.choices t.cursor = r.choices r.cursor := by rw [h.rest]
  have cursor : t.cursor = r.cursor := by rw [h.rest]
  have bound := h.bind name (.refl (Scalar.ofChoice (r.choices r.cursor)))
  unfold Rt.havoc
  rw [choice, cursor]
  refine ⟨?_, bound.regs, bound.snapshot⟩
  have eq := bound.rest
  exact congrArg (fun s : Rt => { s with cursor := r.cursor + 1 }) eq

/-- Instructions whose execution is monotone in definedness. -/
def monotoneInstr : Instr → Bool
  | .gep .. | .store .. | .freeze .. | .checked .. | .insertvalue .. | .ptrtoint .. => false
  | .call c => (scalarCall c).isSome
  | _ => true

theorem apply_below {r t : Rt} (h : StateBelow r t) (name : Option String) {i : Instr}
    (ok : monotoneInstr i = true) :
    Forward StateBelow (applyInstr r name i) (applyInstr t name i) := by
  intro out run
  have mem : t.mem = r.mem := by rw [h.rest]
  have pred : t.pred = r.pred := by rw [h.rest]
  cases i with
  | gep | store | freeze | checked | insertvalue | ptrtoint => simp [monotoneInstr] at ok
  | binop op flags w a b =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := run
    obtain ⟨x', hx', bx⟩ := evalScalar_below h _ _ x hx
    obtain ⟨y', hy', by_⟩ := evalScalar_below h _ _ y hy
    obtain ⟨z', hz', bz⟩ := binary bx by_ z hz
    exact ⟨_, ⟨x', hx', y', hy', z', hz', rfl⟩, h.bind name bz⟩
  | icmp pred w a b =>
    have order : t.ptrOrder = r.ptrOrder := by rw [h.rest]
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at run ⊢
    obtain ⟨x, hx, y, hy, rest⟩ := run
    obtain ⟨x', hx', bx⟩ := evalScalar_below h _ _ x hx
    obtain ⟨y', hy', by_⟩ := evalScalar_below h _ _ y hy
    simp only [hx', hy', order, Option.some.injEq, exists_eq_left']
    cases x with
    | word x =>
      cases y with
      | word y =>
        cases bx.word
        cases by_.word
        cases rest
        exact ⟨_, rfl, h.bind name (.refl _)⟩
      | poison =>
        cases rest
        cases x' <;> cases y' <;> exact ⟨_, rfl, h.bind name (.poison _)⟩
    | poison =>
      cases y <;> cases rest <;> cases x' <;> cases y' <;>
        exact ⟨_, rfl, h.bind name (.poison _)⟩
  | icmpSameSign pred w a b =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at run ⊢
    obtain ⟨x, hx, y, hy, rest⟩ := run
    obtain ⟨x', hx', bx⟩ := evalScalar_below h _ _ x hx
    obtain ⟨y', hy', by_⟩ := evalScalar_below h _ _ y hy
    simp only [hx', hy', Option.some.injEq, exists_eq_left']
    cases x with
    | word x =>
      cases y with
      | word y =>
        cases bx.word
        cases by_.word
        cases rest
        exact ⟨_, rfl, h.bind name (.refl _)⟩
      | poison =>
        cases rest
        cases x' <;> cases y' <;> exact ⟨_, rfl, h.bind name (.poison _)⟩
    | poison =>
      cases y <;> cases rest <;> cases x' <;> cases y' <;>
        exact ⟨_, rfl, h.bind name (.poison _)⟩
  | select c ty a b =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at run ⊢
    obtain ⟨cv, hc, rest⟩ := run
    obtain ⟨cv', hc', bc⟩ := evalScalar_below h _ _ cv hc
    simp only [hc', Option.some.injEq, exists_eq_left']
    have left := evalScalar_below h ty.bits a
    have right := evalScalar_below h ty.bits b
    cases cv with
    | poison =>
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at rest
      obtain ⟨x, hx, y, hy, rfl⟩ := rest
      obtain ⟨x', hx', -⟩ := left x hx
      obtain ⟨y', hy', -⟩ := right y hy
      cases cv' with
      | poison =>
        exact ⟨_, by simp [hx', hy'], h.bind name (.refl _)⟩
      | word v =>
        simp only [hx', hy']
        cases x' <;> cases y' <;> simp only [Option.pure_def, Option.bind_some] <;>
          split <;> exact ⟨_, rfl, h.bind name (.poison _)⟩
    | word v =>
      cases bc.word
      -- Only the chosen arm is observed, whatever shape the other one has.
      generalize evalScalar r ty.bits a = p at rest left
      generalize evalScalar r ty.bits b = q at rest right
      generalize evalScalar t ty.bits a = p' at left ⊢
      generalize evalScalar t ty.bits b = q' at right ⊢
      simp only [Option.pure_def] at rest ⊢
      generalize maskU 1 v = bit at rest ⊢
      obtain ⟨z, hz, rfl⟩ : ∃ z, (if bit != 0 then p else q) = some z ∧
          out = r.bindResult name z := by
        rcases p with - | (p | -) <;> rcases q with - | (q | -) <;>
          cases e : bit != 0 <;> simp [e] at rest ⊢ <;> exact rest.symm
      have arm : Forward Below (if bit != 0 then p else q) (if bit != 0 then p' else q') := by
        split
        · exact left
        · exact right
      obtain ⟨z', hz', bz⟩ := arm z hz
      refine ⟨t.bindResult name z', ?_, h.bind name bz⟩
      rcases p' with - | (p' | -) <;> rcases q' with - | (q' | -) <;>
        cases e : bit != 0 <;> simp [e] at hz' ⊢ <;> subst hz' <;> rfl
  | zext from_ to v nneg =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨x, hx, rfl⟩ := run
    obtain ⟨x', hx', bx⟩ := evalScalar_below h _ _ x hx
    exact ⟨_, ⟨x', hx', rfl⟩, h.bind name (zext bx)⟩
  | sext from_ to v =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨x, hx, rfl⟩ := run
    obtain ⟨x', hx', bx⟩ := evalScalar_below h _ _ x hx
    exact ⟨_, ⟨x', hx', rfl⟩, h.bind name (map bx)⟩
  | trunc from_ to v flags =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨x, hx, rfl⟩ := run
    obtain ⟨x', hx', bx⟩ := evalScalar_below h _ _ x hx
    exact ⟨_, ⟨x', hx', rfl⟩, h.bind name (trunc bx)⟩
  | load elem ptr align =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨p, hp, x, hx, rfl⟩ := run
    rw [mem]
    exact ⟨_, ⟨p, evalVal_below h hp, x, hx, rfl⟩, h.bind name (.refl _)⟩
  | alloca elem count bits =>
    cases count with
    | none =>
      simp only [applyInstr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at run ⊢
      obtain ⟨_, extent, rfl⟩ := run
      rw [mem]
      exact ⟨_, ⟨_, extent, rfl⟩, (h.bind name (.refl _)).memory _⟩
    | some c =>
      simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.pure_def, Option.some.injEq] at run ⊢
      obtain ⟨_, ⟨n, hn, rfl⟩, _, extent, rfl⟩ := run
      rw [mem]
      exact ⟨_, ⟨_, ⟨n, evalVal_below h hn, rfl⟩, _, extent, rfl⟩,
        (h.bind name (.refl _)).memory _⟩
  | phi ty incoming =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨source, found, x, hx, rfl⟩ := run
    obtain ⟨x', hx', bx⟩ := evalScalar_below h.phiSource _ _ x hx
    exact ⟨_, ⟨source, pred ▸ found, x', hx', rfl⟩,
      (h.bind name bx).remember h.phiSource⟩
  | call c =>
    obtain ⟨⟨op, w⟩, scalar⟩ := Option.isSome_iff_exists.mp ok
    simp only [applyInstr, scalar, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨args, hargs, x, hx, rfl⟩ := run
    obtain ⟨args', hargs', below⟩ := evalList_below h (fun _ => w) id c.args args hargs
    obtain ⟨x', hx', bx⟩ := scalarOp below x hx
    exact ⟨_, ⟨args', hargs', x', hx', rfl⟩, h.bind name bx⟩
  | extractvalue v index =>
    have hpairs : t.pairs = r.pairs := by rw [h.rest]
    have hproject : t.project v index = r.project v index := by simp [Rt.project, hpairs]
    simp only [applyInstr, hproject] at run ⊢
    cases found : r.project v index with
    | some x =>
      simp only [found, Option.pure_def, Option.some.injEq] at run ⊢
      subst out
      exact ⟨_, rfl, h.bind name (.refl x)⟩
    | none =>
      simp only [found, Option.pure_def, Option.some.injEq] at run ⊢
      subst out
      exact ⟨_, rfl, h.havoc name⟩
  | extram => simp [applyInstr] at run

def monotoneBlock (b : Block) : Bool := b.body.all fun s => monotoneInstr s.body

def monotoneFn (f : Fn) : Bool := f.blocks.all monotoneBlock

private theorem fold_none (body : List Stmt) :
    body.foldl (fun (acc : Option Rt) s =>
      match acc with
      | none => none
      | some st => applyInstr st s.result s.body) none = none := by
  induction body with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem fold_below (body : List Stmt) (ok : body.all (fun s => monotoneInstr s.body) = true)
    {r t out : Rt} (h : StateBelow r t)
    (run : body.foldl (fun (acc : Option Rt) s =>
      match acc with
      | none => none
      | some st => applyInstr st s.result s.body) (some r) = some out) :
    ∃ out', body.foldl (fun (acc : Option Rt) s =>
      match acc with
      | none => none
      | some st => applyInstr st s.result s.body) (some t) = some out' ∧ StateBelow out out' := by
  induction body generalizing r t with
  | nil => cases run; exact ⟨t, rfl, h⟩
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [List.foldl_cons] at run ⊢
    cases step : applyInstr r s.result s.body with
    | none => rw [step, fold_none] at run; cases run
    | some u =>
      rw [step] at run
      obtain ⟨u', step', below⟩ := apply_below h s.result ok.1 u step
      rw [step']
      exact ih ok.2 below run

theorem block_below {r t : Rt} (h : StateBelow r t) {b : Block} (ok : monotoneBlock b = true)
    {out : Rt} {term : Term} (run : runBlock r b = some (out, term)) :
    ∃ out', runBlock t b = some (out', term) ∧ StateBelow out out' := by
  simp only [runBlock] at run ⊢
  split at run
  · cases run
  next st e =>
    cases run
    obtain ⟨st', e', below⟩ := fold_below b.body ok h e
    refine ⟨st', ?_, below⟩
    split
    next none_ => exact nomatch none_.symm.trans e'
    next u some_ =>
      cases some_.symm.trans e'
      rfl

def ExitBelow : Exit → Exit → Prop
  | .done a, .done b => Below a b
  | .jump a, .jump b => a = b
  | _, _ => False

theorem finish_below {r t : Rt} (h : StateBelow r t) (ret : Ty) (term : Term) :
    Forward ExitBelow (finish r ret term) (finish t ret term) := by
  intro out run
  cases term with
  | unreachable | callbr => simp [finish, failure] at run
  | br target =>
    cases run
    exact ⟨_, rfl, rfl⟩
  | ret v =>
    cases v with
    | none => cases run; exact ⟨_, rfl, Below.refl _⟩
    | some v =>
      simp only [finish, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at run ⊢
      obtain ⟨x, hx, rfl⟩ := run
      obtain ⟨x', hx', bx⟩ := evalScalar_below h _ _ x hx
      exact ⟨_, ⟨x', hx', rfl⟩, bx⟩
  | cbr c yes no =>
    simp only [finish, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨x, hx, rfl⟩ := run
    exact ⟨_, ⟨x, controlWord_below h hx, rfl⟩, rfl⟩
  | switch v fallback cases_ =>
    simp only [finish, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run ⊢
    obtain ⟨x, hx, rfl⟩ := run
    exact ⟨_, ⟨x, controlWord_below h hx, rfl⟩, rfl⟩

/-- Whole executions of the fragment: a run from a less defined state is
matched by a run from every more defined one, with the same control path. -/
theorem run_below {f : Fn} (ok : monotoneFn f = true) (fuel : Nat) (label : String)
    {r t : Rt} (h : StateBelow r t) :
    Forward Below (runFn f fuel r label) (runFn f fuel t label) := by
  induction fuel generalizing label r t with
  | zero => intro _ run; simp [runFn] at run
  | succ fuel ih =>
    intro v run
    simp only [runFn, Option.bind_eq_bind, Option.bind_eq_some_iff] at run ⊢
    obtain ⟨blk, found, ⟨st, term⟩, body, exit, done, rest⟩ := run
    have member := List.all_eq_true.mp ok blk (List.mem_of_find?_eq_some found)
    obtain ⟨st', body', below⟩ := block_below h member body
    obtain ⟨exit', done', exits⟩ := finish_below below f.ret term exit done
    cases exit with
    | done x =>
      cases exit' with
      | jump => exact exits.elim
      | done y =>
        cases rest
        exact ⟨y, ⟨blk, found, (st', term), body', .done y, done', rfl⟩, exits⟩
    | jump target =>
      cases exit' with
      | done => exact exits.elim
      | jump target' =>
        cases exits
        obtain ⟨w, next, bw⟩ := ih target (below.arrive blk.label) v rest
        exact ⟨w, ⟨blk, found, (st', term), body', .jump target, done', next⟩, bw⟩

/-- A word computed while some registers are poisoned is computed for every
value of those registers. One symbolic run with poison therefore certifies a
result that does not depend on them. -/
theorem result_independent {f : Fn} (ok : monotoneFn f = true) {fuel : Nat} {label : String}
    {r t : Rt} (h : StateBelow r t) {v : Word}
    (run : runFn f fuel r label = some (.word v)) :
    runFn f fuel t label = some (.word v) := by
  obtain ⟨b, next, below⟩ := run_below ok fuel label h _ run
  cases below.word
  exact next

/-- Poisoned registers may be given any values. -/
theorem StateBelow.concretize (r : Rt) (name : String) (v : Scalar)
    (poisoned : r.get name = some .poison) : StateBelow r (r.set name v) := by
  refine ⟨rfl, fun n => ?_, (StateBelow.refl r).snapshot⟩
  change OptBelow (r.get n) ((r.set name v).get n)
  rw [find_set]
  split
  next same => rw [same, poisoned]; exact Below.poison v
  · exact OptBelow.refl _

/-- Every step of `icmp samesign` is covered by the same comparison without the
flag: the flag only replaces a comparison bit with poison. -/
theorem sameSign_below_icmp (r : Rt) (name : Option String) (pred : IcmpPred) (w : Nat)
    (a b : Val) :
    Forward StateBelow (applyInstr r name (.icmpSameSign pred w a b))
      (applyInstr r name (.icmp pred (.int w) a b)) := by
  intro out run
  have refl := StateBelow.refl r
  simp only [applyInstr, beq_iff_eq] at run
  cases hx : evalScalar r (if w = 0 then 32 else w) a with
  | none => simp [hx] at run
  | some x =>
    cases hy : evalScalar r (if w = 0 then 32 else w) b with
    | none => simp [hx, hy] at run
    | some y =>
      rw [hx, hy] at run
      cases x with
      | poison =>
        cases y <;> cases run <;>
          exact ⟨r.bindResult name .poison, by simp [applyInstr, hx, hy],
            refl.bind name (.refl _)⟩
      | word x =>
        cases y with
        | poison =>
          cases run
          exact ⟨r.bindResult name .poison, by simp [applyInstr, hx, hy],
            refl.bind name (.refl _)⟩
        | word y =>
          cases run
          refine ⟨r.bindResult name (.word
            (if compareInt pred (if w = 0 then 32 else w) x y then 1 else 0)),
            by simp [applyInstr, compareWords, hx, hy], refl.bind name ?_⟩
          cases sameSign (if w = 0 then 32 else w) x y <;>
            first | exact .poison _ | exact .refl _

end Klean.Llvm.Poison
