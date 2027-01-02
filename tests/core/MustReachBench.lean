import Solver.Certificate.FrameContract
import Solver.Core.Cpu
import Solver.Llvm.Semantics
import Lean.Elab.BuiltinCommand

/-! Portable musl string scans. The two function terms are emitted afresh by
the repository extractor. The only static reductions below are over their
individual blocks. In particular the exit reached by the zero-byte query
includes the inlined length calculation and the final pointer addition. -/
open Solver.Core Solver.Certificate Klean.Llvm
namespace B1

open Lean Elab Command in
run_cmd do
  let out ← IO.Process.output { cmd := "python3", args := #["-B", "tests/core/test_must_reach.py", "--emit"] }
  if out.exitCode != 0 then throwError "{out.stderr}"
  for line in out.stdout.trimAscii.toString.splitOn "\n" do
    let .ok decl := Parser.runParserCategory (← getEnv) `command line
      | throwError "invalid SSA declaration"
    elabCommand decl

/-- One immutable object. Offsets are mathematical naturals. In the flat64
instance even the one-past pointer must fit, and offsets must fit ptrdiff_t.
The logical instance has no address-space or input-length ceiling. -/
structure Image where
  buf : Array UInt8
  base : Nat
  flat64 : Bool

def Fits (a : Image) : Prop :=
  a.flat64 = true → 0 < a.base ∧ a.base + a.buf.size < 2^64 ∧ a.buf.size < 2^63

def readByte (a : Image) (p : Nat) : Option UInt8 :=
  if a.base ≤ p then a.buf[p - a.base]? else none

/-- The object-relative subset uses checked loads and allows a one-past GEP.
Address arithmetic is exact. Flat64 additionally checks representability.
All other accepted instructions and terminators use the SSA interpreter. -/
def address (a : Image) (p : Nat) : Option Nat :=
  if a.base ≤ p ∧ p ≤ a.base + a.buf.size ∧ (a.flat64 = true → p < 2^64)
  then some p else none

def offset (a : Image) (p i : Nat) : Option Nat :=
  if a.flat64 = false ∨ i < 2^63 then address a (p + i) else none

def distance (l h : Nat) : Option Nat := if h ≤ l then some (l - h) else none

abbrev PC := Exit × Rt

def instr (a : Image) (r : Rt) (s : Stmt) (k : Rt → Option PC) : Option PC := do
  let put := fun v => k (r.bindResult s.result (.word v))
  match s.body with
  | .load (.i 8) p _ =>
    let b ← readByte a (← evalVal r 64 p)
    put b.toNat
  | .gep (.i 8) p [⟨.i 64, d⟩] =>
    put (← offset a (← evalVal r 64 p) (← evalVal r 64 d))
  | .ptrtoint 64 p => put (← address a (← evalVal r 64 p))
  | .binop .sub ⟨false, false, false, false⟩ 64 x y =>
    put (← distance (← evalVal r 64 x) (← evalVal r 64 y))
  | .phi .. | .icmp .. | .trunc .. | .binop .and .. | .binop .or .. =>
    k (← applyInstr r s.result s.body)
  | _ => none

def tick (a : Image) (f : Fn) (pc : PC) : Option PC := do
  let (.jump label, r) := pc | none
  let b ← f.blocks.find? (fun b => b.label == label)
  let last := fun t : Rt => (finish t f.ret b.term).map fun e => (e, t.arrive b.label)
  b.body.foldr (fun s k r => instr a r s k) last r

abbrev platform : Platform :=
  ⟨.x86_64, .sequential, Unit, PC, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

abbrev State := MachineState platform

def rule (a : Image) (f : Fn) : CpuRule platform := fun i c l d =>
  i = 0 ∧ l = .tau ∧ tick a f c.control = some d.control ∧ d = { c with control := d.control }

def put (s : State) (pc : PC) : State := replaceCpu s 0 { s.cpus 0 with control := pc }

def blank : Rt := { mem := Mem.empty }

def caller (s : State) : State := put s (.jump "", blank)

private theorem overwrite (s : State) (p q : PC) : put (put s p) q = put s q := by
  simp [put, replaceCpu, funext_iff]
  intro x
  split <;> simp_all

private theorem frame (a : Image) (f : Fn) (F : State → Prop) :
    Nonempty (FrameContract (rule a f).machine caller F) := by
  refine ⟨⟨fun _ _ _ => False, ?_, fun _ _ _ _ h => h.elim⟩⟩
  rintro s _ _ ⟨i, d, ⟨rfl, _, _, eq⟩, rfl⟩
  left
  change caller (replaceCpu s 0 d) = _
  rw [eq]
  exact overwrite s _ _

variable {a : Image} {f : Fn} {s : State} {p q : PC} {Q : State → Prop}

/-- Stuck or malformed instructions have no successor. Both existence and
uniqueness are needed here, including for the final block. -/
private theorem advance (ok : tick a f p = some q)
    (k : MustReach (rule a f).machine.edge Q (put s q)) :
    MustReach₁ (rule a f).machine.edge Q (put s p) := by
  have pc : ((put s p).cpus 0).control = p := by simp [put, replaceCpu]
  constructor
  · refine ⟨_, .tau, 0, { (put s p).cpus 0 with control := q }, ⟨rfl, rfl, ?_, rfl⟩, rfl⟩
    exact pc.symm ▸ ok
  · rintro _ ⟨_, i, d, ⟨rfl, _, h, eq⟩, rfl⟩
    rw [pc, ok] at h
    rw [eq, ← Option.some.inj h]
    change MustReach _ _ (put (put s p) q)
    rwa [overwrite]

inductive Mode where
  | length | zero | find

def program : Mode → Fn
  | .length => fn_strlen
  | _ => fn___strchrnul

def header : Mode → String
  | .zero => "for.cond.i"
  | _ => "for.cond"

def out : Mode → String
  | .length => "for.end"
  | .zero => "strlen.exit"
  | .find => "return"

def entry (f : Fn) (args : List Nat) : PC :=
  (.jump "entry", entryState f args blank)

def low (c : UInt32) := c.toUInt8

def cmp (x y : Nat) : Nat := if maskU 8 x == maskU 8 y then 1 else 0

def start (m : Mode) (base : Nat) (c : UInt32) : Rt :=
  let r := (entry fn___strchrnul [base, c.toNat]).2
  let t := (r.set "conv1" (.word (low c).toNat)).set "tobool.not"
    (.word (if low c = 0 then 1 else 0))
  match m with
  | .length => (entry fn_strlen [base]).2.arrive "entry"
  | .zero => t.arrive "entry"
  | .find => (t.set "0" (.word (low c).toNat)).arrive "for.cond.preheader"

def test (m : Mode) (c : UInt32) (v : UInt8) : Nat :=
  let z := cmp v.toNat 0
  match m with
  | .find => (BitVec.ofNat 1 z ||| BitVec.ofNat 1 (cmp v.toNat (low c).toNat)).toNat
  | _ => z

/-- Canonical register contents after a visit. The back edge overwrites
the previous iteration's definitions, retaining the live arguments. -/
def after (m : Mode) (base : Nat) (c : UInt32) (p : Nat) (v : UInt8) (next : Nat) : Rt :=
  let r := start m base c
  let set := fun (t : Rt) n w => t.set n (.word w)
  let z := cmp v.toNat 0
  let t := match m with
    | .length =>
      let t := set (set r "s.addr.0" p) "0" v.toNat
      set (set t "tobool.not" z) "incdec.ptr" next
    | .zero =>
      let t := set (set r "s.addr.0.i" p) "1" v.toNat
      set (set t "tobool.not.i" z) "incdec.ptr.i" next
    | .find =>
      let t := set (set r "s.addr.0" p) "2" v.toNat
      let t := set (set t "tobool3.not" z) "cmp.not" (cmp v.toNat (low c).toNat)
      set (set t "or.cond" (test m c v)) "incdec.ptr" next
  t.arrive (header m)

def visit (a : Image) (m : Mode) (c : UInt32) (p : Nat) : Option PC := do
  let v ← readByte a p
  let n ← offset a p 1
  return (.jump (if maskU 1 (test m c v) != 0 then out m else header m),
    after m a.base c p v n)

private theorem first (a : Image) (m : Mode) (c : UInt32) :
    tick a (program m) (.jump (header m), start m a.base c) =
      visit a m c a.base := by
  cases m <;> rfl

private theorem again (a : Image) (m : Mode) (c : UInt32) (p n : Nat) (v : UInt8) :
    tick a (program m) (.jump (header m), after m a.base c p v n) =
      visit a m c n := by
  cases m <;> rfl

def conv (c : UInt32) : Nat :=
  (BitVec.ofNat 32 c.toNat &&& BitVec.ofNat 32 255).toNat

def branch (c : UInt32) : Nat := if maskU 32 (conv c) == maskU 32 0 then 1 else 0

def dispatch (base : Nat) (c : UInt32) : Rt :=
  let r := (entry fn___strchrnul [base, c.toNat]).2
  ((r.set "conv1" (.word (conv c))).set "tobool.not" (.word (branch c))).arrive "entry"

private theorem beginSearch (a : Image) (c : UInt32) :
    tick a fn___strchrnul (entry fn___strchrnul [a.base, c.toNat]) =
      some (.jump (if maskU 1 (branch c) != 0 then "for.cond.i" else "for.cond.preheader"),
        dispatch a.base c) := by rfl

private theorem preheader (a : Image) (c : UInt32) :
    tick a fn___strchrnul (.jump "for.cond.preheader", dispatch a.base c) =
      some (.jump "for.cond", ((dispatch a.base c).set "0"
        (.word (maskU 8 (maskU 32 c.toNat)))).arrive "for.cond.preheader") := by rfl

private theorem converted (c : UInt32) : conv c = (low c).toNat := by
  have h := Nat.and_two_pow_sub_one_eq_mod c.toNat 8
  simp only [conv, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.toNat_lt]
  exact h

private theorem branched (c : UInt32) :
    branch c = if low c = 0 then 1 else 0 := by
  have small : (low c).toNat < 2^32 := by have := (low c).toNat_lt; omega
  have z : (low c).toNat = 0 ↔ low c = 0 := UInt8.toNat_inj (b := 0)
  simp [branch, converted, maskU, Nat.mod_eq_of_lt small, z]

private theorem dispatched (base : Nat) (c : UInt32) :
    dispatch base c = start .zero base c := by
  unfold dispatch
  rw [converted, branched]
  rfl

private theorem narrowed (a : Image) (c : UInt32) :
    tick a fn___strchrnul (.jump "for.cond.preheader", dispatch a.base c) =
      some (.jump "for.cond", start .find a.base c) := by
  rw [preheader, dispatched]
  simp only [maskU, Nat.mod_eq_of_lt c.toNat_lt]
  rfl

private theorem addr_ok (ha : Fits a) (i : Nat) (h : i ≤ a.buf.size) :
    address a (a.base + i) = some (a.base + i) := by
  unfold address
  rw [ite_eq_left]
  exact ⟨by omega, by omega, fun k => by have := (ha k).2.1; omega⟩

def casts (r : Rt) (x y d : Nat) : Rt :=
  ((r.set "sub.ptr.lhs.cast" (.word x)).set "sub.ptr.rhs.cast" (.word y)).set
    "sub.ptr.sub" (.word d)

def inlined (r : Rt) (x y d n : Nat) : Rt :=
  let t := (r.set "sub.ptr.lhs.cast.i" (.word x)).set "sub.ptr.rhs.cast.i" (.word y)
  ((t.set "sub.ptr.sub.i" (.word d)).set "add.ptr" (.word n)).arrive "strlen.exit"

private theorem endLength (a : Image) (c : UInt32) (p n : Nat) (v : UInt8) :
    let r := after .length a.base c p v n
    tick a fn_strlen (.jump "for.end", r) = (do
      let x ← address a p
      let y ← address a a.base
      let d ← distance x y
      return (.done (.word d), (casts r x y d).arrive "for.end")) := by rfl

private theorem endZero (a : Image) (c : UInt32) (p n : Nat) (v : UInt8) :
    let r := after .zero a.base c p v n
    tick a fn___strchrnul (.jump "strlen.exit", r) = (do
      let x ← address a p
      let y ← address a a.base
      let d ← distance x y
      let z ← offset a a.base d
      return (.jump "return", inlined r x y d z)) := by rfl

private theorem returnZero (a : Image) (r : Rt) (x y d n : Nat) :
    tick a fn___strchrnul (.jump "return", inlined r x y d n) =
      some (.done (.word n), ((inlined r x y d n).set "retval.0" (.word n)).arrive "return") := by rfl

private theorem returnFind (a : Image) (c : UInt32) (p n : Nat) (v : UInt8) :
    let r := after .find a.base c p v n
    tick a fn___strchrnul (.jump "return", r) =
      some (.done (.word p), (r.set "retval.0" (.word p)).arrive "return") := by rfl

def LoadedInput (buf : Array UInt8) (len : Nat) : Prop :=
  buf[len]? = some 0 ∧ ∀ j, j < len → buf[j]? ≠ some 0

private theorem loaded (len : Nat) : ∃ buf, LoadedInput buf len := by
  refine ⟨(Array.replicate len 1).push 0, ?_, ?_⟩
  · rw [Array.getElem?_push]
    simp
  · intro j hj
    simp [Array.getElem?_push, hj, Nat.ne_of_lt hj]

def needle (m : Mode) (c : UInt32) : UInt8 :=
  match m with
  | .find => low c
  | _ => 0

def FirstHit (buf : Array UInt8) (len : Nat) (b : UInt8) (i : Nat) : Prop :=
  i ≤ len ∧ (i = len ∨ buf[i]? = some b) ∧ ∀ j, j < i → buf[j]? ≠ some b

def result (m : Mode) (base i : Nat) : Nat :=
  match m with
  | .length => i
  | _ => base + i

def Returned (n : Nat) (s : State) : Prop :=
  ((s.cpus 0).control : PC).1 = .done (.word n)

def Goal (a : Image) (len : Nat) (m : Mode) (c : UInt32) (t : State) : Prop :=
  ∃ i, FirstHit a.buf len (needle m c) i ∧ Returned (result m a.base i) t

private theorem cmpByte (x y : UInt8) :
    cmp x.toNat y.toNat = if x = y then 1 else 0 := by
  simp [cmp, maskU, Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt, UInt8.toNat_inj]

private theorem guard_exact (m : Mode) (c : UInt32) (v : UInt8) :
    (maskU 1 (test m c v) != 0) = true ↔ v = 0 ∨ v = needle m c := by
  have z : cmp v.toNat 0 = if v = 0 then 1 else 0 := cmpByte v 0
  cases m <;> by_cases hv : v = 0 <;> by_cases hc : v = low c <;>
    simp only [test, needle, z, cmpByte, hv, hc, ↓reduceIte] <;> simp_all [maskU]

private theorem returned {n : Nat} {r : Rt} :
    Returned n (put s (.done (.word n), r)) := by simp [Returned, put, replaceCpu]

private theorem leave {len : Nat} {m : Mode} {c : UInt32} {i : Nat}
    (ha : Fits a) (inRange : i < a.buf.size) (hit : FirstHit a.buf len (needle m c) i)
    (v : UInt8) (n : Nat) :
    MustReach (rule a (program m)).machine.edge (Goal a len m c)
      (put s (.jump (out m), after m a.base c (a.base + i) v n)) := by
  have baseOk : address a a.base = some a.base := addr_ok ha 0 (by omega)
  have dist : distance (a.base + i) a.base = some i := by simp [distance]
  have off : offset a a.base i = some (a.base + i) := by
    unfold offset
    rw [ite_eq_left _ , addr_ok ha _ (by omega)]
    cases e : a.flat64
    · exact .inl rfl
    · exact .inr (Nat.lt_trans inRange (ha e).2.2)
  cases m with
  | length =>
    have h := endLength a c (a.base + i) n v
    dsimp only at h
    simp only [addr_ok ha i (Nat.le_of_lt inRange), baseOk, Option.bind_eq_bind, Option.bind_some,
      dist, Option.pure_def] at h
    exact .of_step (advance h (.done ⟨i, hit, returned⟩))
  | zero =>
    have h := endZero a c (a.base + i) n v
    dsimp only at h
    simp only [addr_ok ha i (Nat.le_of_lt inRange), baseOk, Option.bind_eq_bind, Option.bind_some,
      dist, off, Option.pure_def] at h
    exact .of_step (advance h (.of_step (advance (returnZero a _ _ _ _ _) (.done ⟨i, hit, returned⟩))))
  | find =>
    exact .of_step (advance (returnFind a c (a.base + i) n v) (.done ⟨i, hit, returned⟩))

/-- At a cutpoint the arguments are live, all earlier bytes missed, and
the next block has the checked transfer at offset i. -/
def Inv (a : Image) (len : Nat) (m : Mode) (c : UInt32) (s : State) (i : Nat) (t : State) : Prop :=
  i ≤ len ∧ (∀ j, j < i → a.buf[j]? ≠ some (needle m c)) ∧
    ∃ pc, t = put s pc ∧ tick a (program m) pc = visit a m c (a.base + i)

def rank (len i : Nat) := len - i

private theorem scanBlock {len : Nat} (ha : Fits a) (input : LoadedInput a.buf len)
    (m : Mode) (c : UInt32) (s : State) (i : Nat) :
    BlockSpec (rule a (program m)).machine.edge (Inv a len m c s i)
      (fun t => Goal a len m c t ∨ ∃ j, Inv a len m c s j t ∧ rank len j < rank len i) := by
  constructor
  rintro _ ⟨le, before, pc, rfl, transfer⟩
  have last : len < a.buf.size := by
    apply Classical.byContradiction
    intro h
    have null := input.1
    rw [Array.getElem?_eq_none (by omega)] at null
    contradiction
  have bound : i < a.buf.size := by omega
  let v := a.buf[i]
  have cell : a.buf[i]? = some v := Array.getElem?_eq_getElem bound
  have load : readByte a (a.base + i) = some v := by simp [readByte, cell]
  have inc : offset a (a.base + i) 1 = some (a.base + (i+1)) := by
    simp only [offset, show (1 : Nat) < 2^63 by omega, or_true, ↓reduceIte, Nat.add_assoc]
    exact addr_ok ha _ bound
  simp only [visit, load, Option.bind_eq_bind, Option.bind_some, inc, Option.pure_def] at transfer
  by_cases stop : v = 0 ∨ v = needle m c
  · rw [ite_eq_left ((guard_exact m c v).mpr stop)] at transfer
    have hit : FirstHit a.buf len (needle m c) i := by
      refine ⟨le, ?_, before⟩
      rcases stop with zero | matchByte
      · left
        apply Classical.byContradiction
        intro ne
        exact input.2 i (by omega) (cell.trans (congrArg some zero))
      · exact .inr (cell.trans (congrArg some matchByte))
    apply advance transfer
    exact (leave ha bound hit v _).mono fun _ h => Or.inl h
  · rw [ite_eq_right (mt (guard_exact m c v).mp stop)] at transfer
    have more : i < len := by
      apply Classical.byContradiction
      intro hn
      have eq : i = len := by omega
      subst i
      exact stop (.inl (Option.some.inj (cell.symm.trans input.1)))
    apply advance transfer
    refine .done (.inr ⟨i + 1, ⟨more, ?_, _, rfl, again a m c _ _ v⟩, ?_⟩)
    · intro j hj
      by_cases h : j = i
      · subst j
        exact fun eq => stop (.inr (Option.some.inj (cell.symm.trans eq)))
      · exact before j (by omega)
    · unfold rank
      omega

private theorem loop {len : Nat} (ha : Fits a) (input : LoadedInput a.buf len)
    (m : Mode) (c : UInt32) (s : State) :
    MustReach (rule a (program m)).machine.edge (Goal a len m c)
      (put s (.jump (header m), start m a.base c)) := by
  let site : Nat → Fin 1 := fun _ => 0
  let lib : CutpointCert.Library site (rule a (program m)).machine.edge
      (Inv a len m c s) (Goal a len m c) (rank len) Nat.lt :=
    #[⟨0, fun i _ => scanBlock ha input m c s i⟩]
  have init : Inv a len m c s 0 (put s (.jump (header m), start m a.base c)) :=
    ⟨Nat.zero_le _, fun j hj => (Nat.not_lt_zero j hj).elim, _, rfl, first a m c⟩
  exact CutpointCert.check_sound lib Nat.lt_wfRel.wf (cert := ⟨#[0]⟩) init rfl

/-- Universal safety at *every* reachable block, including those on the
return path. An invalid load, invalid GEP or failed instruction yields none. -/
def Safe (a : Image) (f : Fn) (s : State) : Prop :=
  ∀ t, Reachable (rule a f).machine s t →
    match ((t.cpus 0).control : PC).1 with
    | .done _ => True
    | .jump _ => (tick a f (t.cpus 0).control).isSome = true

private theorem safe {post : State → Prop}
    (h : MustReach (rule a f).machine.edge post s)
    (halt : ∀ t, post t → ∃ n, Returned n t) : Safe a f s := by
  have closed : ∀ u l t, MustReach (rule a f).machine.edge post u →
      (rule a f).machine.step u l t → MustReach (rule a f).machine.edge post t := by
    intro u l t path edge
    cases path with
    | next _ succ => exact succ t ⟨l, edge⟩
    | done ok =>
      obtain ⟨n, hn⟩ := halt _ ok
      obtain ⟨i, d, ⟨rfl, _, run, _⟩, _⟩ := edge
      unfold Returned at hn
      change tick a f (((u.cpus 0).control : PC).1, ((u.cpus 0).control : PC).2) = _ at run
      rw [hn] at run
      contradiction
  intro t reach
  cases Reachable.invariant_induction h closed t reach with
  | done ok =>
    obtain ⟨n, hn⟩ := halt _ ok
    unfold Returned at hn
    rw [hn]
    trivial
  | next progress _ =>
    obtain ⟨_, _, i, d, ⟨rfl, _, run, _⟩, _⟩ := progress
    split
    · trivial
    · rw [run]
      rfl

private theorem preserve (F : State → Prop) (hf : F (caller s)) {post : State → Prop}
    (h : MustReach (rule a f).machine.edge post (put s p)) :
    MustReach (rule a f).machine.edge (fun t => post t ∧ F (caller t)) (put s p) := by
  obtain ⟨contract⟩ := frame a f F
  apply contract.preserve h
  unfold caller
  rwa [overwrite]

private theorem strlen_total (buf : Array UInt8) (len base : Nat) (flat64 : Bool)
    (s : State) (F : State → Prop) (hf : F (caller s))
    (ha : Fits ⟨buf, base, flat64⟩) (input : LoadedInput buf len) :
    let a : Image := ⟨buf, base, flat64⟩
    let init := put s (entry fn_strlen [base])
    Safe a fn_strlen init ∧ MustReach (rule a fn_strlen).machine.edge
      (fun t => Returned len t ∧ F (caller t)) init := by
  intro a init
  have h : MustReach (rule a fn_strlen).machine.edge (Returned len) init := by
    have begin : tick a fn_strlen (entry fn_strlen [base]) =
        some (.jump (header .length), start .length base 0) := rfl
    apply MustReach.of_step
    apply advance begin
    apply (loop ha input .length 0 s).mono
    rintro t ⟨i, ⟨le, hit, _⟩, ret⟩
    have eq : i = len := by
      rcases hit with h | h
      · exact h
      · have no : ¬ i < len := fun lt => input.2 i lt h
        omega
    subst i
    exact ret
  exact ⟨safe h (fun _ r => ⟨len, r⟩), preserve F hf h⟩

private theorem strchrnul_total (buf : Array UInt8) (len base : Nat) (flat64 : Bool)
    (c : UInt32) (s : State) (F : State → Prop) (hf : F (caller s))
    (ha : Fits ⟨buf, base, flat64⟩) (input : LoadedInput buf len) :
    let a : Image := ⟨buf, base, flat64⟩
    let init := put s (entry fn___strchrnul [base, c.toNat])
    Safe a fn___strchrnul init ∧ MustReach (rule a fn___strchrnul).machine.edge
      (fun t => (∃ i, FirstHit buf len (low c) i ∧ Returned (base + i) t) ∧ F (caller t)) init := by
  intro a init
  have h : MustReach (rule a fn___strchrnul).machine.edge
      (fun t => ∃ i, FirstHit buf len (low c) i ∧ Returned (base + i) t) init := by
    have begin := beginSearch a c
    rw [branched] at begin
    by_cases z : low c = 0
    · rw [ite_eq_left z, dispatched] at begin
      apply MustReach.of_step
      apply advance begin
      apply (loop ha input .zero c s).mono
      rintro t ⟨i, hit, ret⟩
      exact ⟨i, by rw [z]; exact hit, ret⟩
    · rw [ite_eq_right z] at begin
      exact .of_step (advance begin (.of_step (advance (narrowed a c) (loop ha input .find c s))))
  refine ⟨safe h ?_, preserve F hf h⟩
  rintro t ⟨i, _, ret⟩
  exact ⟨base + i, ret⟩

#print axioms loaded
#print axioms strlen_total
#print axioms strchrnul_total
#check strlen_total
#check strchrnul_total

end B1
