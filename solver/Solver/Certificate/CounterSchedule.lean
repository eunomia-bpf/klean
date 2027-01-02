import Solver.Certificate.CounterTransfer
import Solver.Certificate.LinkedArray
import Solver.Binary.BlockLift

/-! Return traces with tail transfers and interrupt masking. Data lives in
the selected CPU's local ISA view. Other CPUs may retire between any two
instructions. They must preserve the selected view and the physical text. -/

namespace Solver.Certificate.CounterSchedule
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86 Solver.Certificate.CounterTransfer
open Solver.Certificate.LinkedArray Klean.Flow

abbrev Arch := Solver.Machine.Arch.X86.State

def word (a : Val) (x : Arch) := x.isa.readMem .q a

/-- Exact one-byte system encodings use the same transitions as X86.execute. -/
def tick (bs : List UInt8) (x : Arch) : Option Arch := do
  guard (!x.isa.stopped)
  if bs == [0x9c] then return pushfq x
  if bs == [0xfa] then
    guard (x.mode = .kernel)
    return { cli x with isa := x.isa.advance 1 }
  if bs == [0xfb] then
    guard (x.mode = .kernel)
    return { sti x with isa := x.isa.advance 1 }
  let some (.user ins) := decode bs | none
  return retire x (X86.step ins x.isa)

inductive Change where
  | same | up | down
  deriving DecidableEq, Repr

def Change.effect (a : Val) (x y : Arch) : Change → Prop
  | .same => word a y = word a x
  | .up => word a y = word a x + 1
  | .down => word a y = word a x - 1 ∧ y.isa.flags.zf = decide (word a y = 0)

/-- The implementation must justify each local effect by instruction
semantics. No equality of the entry and return words is an input. -/
structure Checker where
  step : Val → Val → Slice → Arch → Option (Change × Arch)
  sound : ∀ {slot base b x k y}, step slot base b x = some (k, y) →
    x.isa.rip.toNat = b.pc ∧ tick b.bytes x = some y ∧ k.effect (base + slot) x y

structure Plan where
  front : List Slice
  inc : Slice
  body : List Slice
  dec : Slice
  test : Slice
  tail : List Slice
  ret : Slice
  targets : List Symbol

def Plan.first (q : Plan) := q.front ++ [q.inc]
def Plan.second (q : Plan) := q.body ++ [q.dec, q.test]
def Plan.last (q : Plan) := q.tail ++ [q.ret]
def Plan.code (q : Plan) := q.first ++ q.second ++ q.last

def inside (fn : Symbol) (pc : Nat) := fn.addr ≤ pc && pc < fn.addr + fn.size

/-- The target of a cross-symbol JMP inherits the current continuation.
Repeated visits still check the same ELF bytes and function extents. -/
def names : List Slice → Symbol → List Symbol → List Symbol → Bool
  | [], _, _, _ => false
  | b :: bs, fn, stack, targets =>
    inside fn b.pc && b.pc + b.bytes.length ≤ fn.addr + fn.size &&
    match decode b.bytes with
    | some (.user ⟨.call (.rel d), n⟩) =>
      match targets with
      | next :: rest =>
        (BitVec.ofNat 64 (b.pc + n) + d).toNat == next.addr &&
          names bs next (fn :: stack) rest
      | [] => false
    | some (.user ⟨.jmp (.rel d), n⟩) =>
      let pc := (BitVec.ofNat 64 (b.pc + n) + d).toNat
      if inside fn pc then names bs fn stack targets
      else match targets with
        | next :: rest => pc == next.addr && names bs next stack rest
        | [] => false
    | some (.user ⟨.call _, _⟩) | some (.user ⟨.jmp _, _⟩) => false
    | some (.user ⟨.ret, _⟩) =>
      match stack with
      | prev :: rest => names bs prev rest targets
      | [] => bs.isEmpty && targets.isEmpty
    | _ => names bs fn stack targets

abbrev Stack := List (Val × Val)

def resume (b : Slice) (x y : Arch) (stack : Stack) : Option Stack := do
  match decode b.bytes with
  | some (.user ⟨.call (.rel _), n⟩) =>
    return (x.isa.rip + BitVec.ofNat 64 n, x.isa.regs.get .rsp) :: stack
  | some (.user ⟨.ret, _⟩) =>
    let (pc, sp) :: rest := stack | none
    guard (!y.isa.stopped && y.isa.rip == pc && y.isa.regs.get .rsp == sp)
    return rest
  | _ => return stack

/-- Callee acquisitions may span sibling calls but must stay above the
caller's floor and be balanced before each observed cut. -/
def run (c : Checker) (slot base : Val) : List Slice → Arch → Stack → Nat → Option Arch
  | [], x, stack, depth => if stack.isEmpty && depth == 0 then some x else none
  | b :: bs, x, stack, depth => do
    let (k, y) ← c.step slot base b x
    let rest ← resume b x y stack
    match k with
    | .same => run c slot base bs y rest depth
    | .up =>
      guard (!stack.isEmpty && decide ((word (base + slot) x).toNat + 1 < 2^64))
      run c slot base bs y rest (depth + 1)
    | .down =>
      guard (!stack.isEmpty && depth > 0)
      run c slot base bs y rest (depth - 1)

def cut (x y : Arch) : Option Nat :=
  if y.isa.stopped || y.isa.regs.get .rsp == x.isa.regs.get .rsp + 8 then none
  else if y.isa.rip = x.isa.rip then some 0 else some 1

def zeroTest (b : Slice) : Bool :=
  match decode b.bytes with
  | some (.user ⟨.jcc .e _, _⟩) | some (.user ⟨.jcc .ne _, _⟩) => true
  | _ => false

def takeStep (c : Checker) (slot base : Val) (b : Slice) (x : Arch) (want : Change) :
    Option Arch := do
  let (k, y) ← c.step slot base b x
  guard (k = want)
  return y

def select (c : Checker) (q : Plan) (slot : Val) (x : Arch) :
    Option (Arch × Arch × Arch) := do
  let base := x.isa.gsBase
  let p ← run c slot base q.front x [] 0
  let h ← takeStep c slot base q.inc p .up
  let m ← run c slot base q.body h [] 0
  let d ← takeStep c slot base q.dec m .down
  let u ← takeStep c slot base q.test d .same
  guard (zeroTest q.test && cut x u == some 1)
  let z ← run c slot base q.tail u [] 0
  guard (z.isa.regs.get .rsp == x.isa.regs.get .rsp &&
    decide (decode q.ret.bytes = some (.user ⟨.ret, 1⟩)))
  let t ← takeStep c slot base q.ret z .same
  guard (cut x t == none)
  return (h, u, t)

def domain (c : Checker) (q : Plan) (pc slot : Val) (x : Arch) :=
  let n := word (x.isa.gsBase + slot) x
  !x.isa.stopped && x.isa.rip == pc && n != 0 && decide (n.toNat + 1 < 2^64) &&
    (select c q slot x).isSome

/-- A local execution is independent of the effect classifier. -/
inductive Local : List Slice → Arch → Arch → Prop
  | nil (x) : Local [] x x
  | cons {b bs x y z} : x.isa.rip.toNat = b.pc → tick b.bytes x = some y →
      Local bs y z → Local (b :: bs) x z

private theorem Local.append {a b x y z} (l : Local a x y) (r : Local b y z) :
    Local (a ++ b) x z := by
  induction l with
  | nil => exact r
  | cons hit step _ ih => exact .cons hit step (ih r)

private theorem passed {p : Prop} [Decidable p] {u : Unit} (h : guard p = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

private theorem run_sound {c slot base bs x stack depth y}
    (ok : run c slot base bs x stack depth = some y) :
    Local bs x y ∧ word (base + slot) y + BitVec.ofNat 64 depth = word (base + slot) x := by
  induction bs generalizing x stack depth with
  | nil =>
    simp only [run] at ok
    split at ok
    · next h =>
      have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
      cases Option.some.inj ok
      exact ⟨.nil _, by simp [eq]⟩
    · contradiction
  | cons b bs ih =>
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨k, v⟩, one, rest, _, ok⟩ := ok
    obtain ⟨pc, step, effect⟩ := c.sound one
    cases k with
    | same =>
      obtain ⟨tail, kept⟩ := ih ok
      exact ⟨.cons pc step tail, kept.trans effect⟩
    | up =>
      simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨_, _, ok⟩ := ok
      obtain ⟨tail, kept⟩ := ih ok
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at kept
      exact ⟨.cons pc step tail, (BitVec.add_left_inj 1).mp (kept.trans effect)⟩
    | down =>
      simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨_, pos, ok⟩ := ok
      have lt := passed pos
      simp at lt
      obtain ⟨tail, kept⟩ := ih ok
      have eq := kept.trans effect.1
      refine ⟨.cons pc step tail, ?_⟩
      rw [show depth = depth - 1 + 1 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, eq]
      exact BitVec.sub_add_cancel _ _

private theorem take_sound {c slot base b x k y} (ok : takeStep c slot base b x k = some y) :
    x.isa.rip.toNat = b.pc ∧ tick b.bytes x = some y ∧ Change.effect (base + slot) x y k := by
  simp only [takeStep, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨⟨j, v⟩, step, _, eq, rfl⟩ := ok
  cases passed eq
  exact c.sound step

private theorem selected {c q slot x h u t}
    (nz : word (x.isa.gsBase + slot) x ≠ 0)
    (ok : select c q slot x = some (h, u, t)) :
    let a := x.isa.gsBase + slot
    Local q.first x h ∧ Local q.second h u ∧ Local q.last u t ∧
    cut x u = some 1 ∧ cut x t = none ∧
    word a h = word a x + 1 ∧ word a u = word a x ∧ word a t = word a u ∧
    ∃ d, Local (q.body ++ [q.dec]) h d ∧ d.isa.flags.zf = false ∧ Local [q.test] d u := by
  intro a
  simp only [select, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨p, pre, _, inc, m, mid, d, dec, _, test, _, branch, z, post, _, _, _, ret, _, exit,
    rfl, rfl, rfl⟩ := ok
  obtain ⟨front, pm⟩ := run_sound pre
  obtain ⟨body, mm⟩ := run_sound mid
  obtain ⟨tail, zm⟩ := run_sound post
  simp at pm mm zm
  obtain ⟨ip, is, up⟩ := take_sound inc
  obtain ⟨dp, ds, down, flags⟩ := take_sound dec
  obtain ⟨jp, js, same⟩ := take_sound test
  obtain ⟨rp, rs, last⟩ := take_sound ret
  simp only [Change.effect] at up same last
  have low : word a d = word a x := by
    unfold a
    rw [down, mm, up, pm, BitVec.add_sub_cancel]
  exact ⟨front.append (.cons ip is (.nil _)), body.append (.cons dp ds (.cons jp js (.nil _))),
    tail.append (.cons rp rs (.nil _)), beq_iff_eq.mp (Bool.and_eq_true_iff.mp (passed branch)).2,
    beq_iff_eq.mp (passed exit), by unfold a; rw [up, pm],
    same.trans low, last.trans zm, d, body.append (.cons dp ds (.nil _)),
    by rw [flags, show word _ d = _ from low]; exact decide_eq_false nz, .cons jp js (.nil _)⟩

variable {p : Platform}
abbrev World (p : Platform) := MachineState (platform p)

def cpu (s : World p) (i : CpuId) : Arch := (s.cpus i).arch

/-- The list indexes only the selected CPU's retirements. Interference
can occur at any boundary and has no bound on its length. -/
inductive Runs (i : CpuId) : List Slice → World p → World p → Prop
  | done (s) : Runs i [] s s
  | outside {bs s u t} : u.memory = s.memory → cpu u i = cpu s i →
      Runs i bs u t → Runs i bs s t
  | own {b : Slice} {bs s y t} : (cpu s i).isa.rip.toNat = b.pc →
      tick (fetch s.memory b.pc b.bytes.length) (cpu s i) = some y →
      Runs i bs (replaceCpu s i { s.cpus i with arch := y }) t → Runs i (b :: bs) s t

private theorem Runs.result {i bs} {s t : World p} (steps : Runs i bs s t)
    {x y} (start : cpu s i = x) (bound : Bound bs s.memory) (path : Local bs x y) :
    cpu t i = y := by
  induction steps generalizing x with
  | done => cases path; exact start
  | outside mem eq _ ih => exact ih (eq.trans start) (by rw [mem]; exact bound) path
  | @own b bs s v t _ step _ ih =>
    cases path with
    | cons _ next rest =>
      rw [bound b (.head _), start, next] at step
      cases Option.some.inj step
      exact ih (by simp [cpu, replaceCpu]) (fun a ha => bound a (.tail _ ha)) rest

private theorem Local.realize {bs x y} (path : Local bs x y) (s : World p) (i : CpuId)
    (start : cpu s i = x) (bound : Bound bs s.memory) :
    ∃ t, Runs i bs s t ∧ t.memory = s.memory ∧ cpu t i = y ∧
      ∀ j, j ≠ i → cpu t j = cpu s j := by
  induction path generalizing s with
  | nil => exact ⟨s, .done _, rfl, start, fun _ _ => rfl⟩
  | @cons b bs x y z pc step _ ih =>
    let u := replaceCpu s i { s.cpus i with arch := y }
    obtain ⟨t, tail, mem, last, others⟩ := ih u (by simp [cpu, u, replaceCpu])
      (fun a ha => bound a (.tail _ ha))
    refine ⟨t, .own (by rw [start, pc]) (by rw [bound b (.head _), start, step]) tail,
      mem, last, fun j ne => (others j ne).trans ?_⟩
    simp [u, cpu, replaceCpu, ne]
    rfl

def count (i : CpuId) (a : Val) (s : World p) := (word a (cpu s i)).toNat

/-- Two completed invocations. The second acquisition occurs strictly
between the first acquisition and release. Both holdings are live at v. -/
def Overlap (s : World p) (i j : CpuId) (x : Arch) (a : Val)
    (q : Plan) (cfg : Cfg) (r : Route) (key : String) : Prop :=
  ∃ h v u t w z, Runs i q.first s h ∧ Runs j q.first h v ∧
    Runs i q.second v u ∧ Runs i q.last u t ∧ Runs j q.second t w ∧ Runs j q.last w z ∧
    count j a v = count j a s + 1 ∧ count i a v = count i a s + 1 ∧
    count j a t = count j a v ∧ count i a z = count i a t ∧
    Routed r cfg key i s h u t (fun y => cut x (cpu y i)) (count i a) ∧
    Routed r cfg key j s v w z (fun y => cut x (cpu y j)) (count j a)

/-- The activation domain is nonempty. Construct a loaded two-CPU
execution from any initial world, and cover every returning schedule
under the rely for all admitted inputs. -/
def Interleaved (img : Image) (pc slot : Val) (c : Checker) (q : Plan)
    (cfg : Cfg) (r : Route) (key : String) : Prop :=
  (∃ x, domain c q pc slot x = true ∧
    ∀ {p : Platform} (seed : World p) (i j : CpuId), j ≠ i →
      ∃ s : World p, s.memory = load img seed.memory ∧ cpu s i = x ∧ cpu s j = x ∧
        Overlap s i j x (x.isa.gsBase + slot) q cfg r key) ∧
  ∀ {p : Platform} (s : World p) (i : CpuId) (x : Arch),
    cpu s i = x → Loaded img s.memory → domain c q pc slot x = true →
    ∀ h u t, Runs i q.first s h → Runs i q.second h u → Runs i q.last u t →
      (∃ d, Local (q.body ++ [q.dec]) (cpu h i) d ∧ d.isa.flags.zf = false ∧
        Local [q.test] d (cpu u i)) ∧
      Routed r cfg key i s h u t (fun y => cut x (cpu y i)) (count i (x.isa.gsBase + slot))

private theorem Runs.text {i bs} {s t : World p} (steps : Runs i bs s t) :
    t.memory = s.memory := by
  induction steps with
  | done => rfl
  | outside mem _ _ ih => exact ih.trans mem
  | own _ _ _ ih => exact ih

theorem interleaved {img pc slot c q cfg inv r key witness}
    (checked : checkInvE cfg inv [] [] = true) (ok : Route.check r cfg key = true)
    (sample : domain c q pc slot witness = true)
    (image : check img = true)
    (fetchAll : ∀ m, Loaded img m → Bound q.code m) :
    Interleaved img pc slot c q cfg r key := by
  suffices both : ∀ {p : Platform} (s : World p) (x : Arch),
      Loaded img s.memory → domain c q pc slot x = true →
      let a := x.isa.gsBase + slot
      (∀ i, cpu s i = x → ∀ h u t, Runs i q.first s h → Runs i q.second h u → Runs i q.last u t →
        (∃ d, Local (q.body ++ [q.dec]) (cpu h i) d ∧ d.isa.flags.zf = false ∧
          Local [q.test] d (cpu u i)) ∧
        Routed r cfg key i s h u t (fun y => cut x (cpu y i)) (count i a)) ∧
      ∀ i j, j ≠ i → cpu s i = x → cpu s j = x → Overlap s i j x a q cfg r key by
    refine ⟨⟨witness, sample, ?_⟩, fun s i x start loaded input => (both s x loaded input).1 i start⟩
    intro p seed i j ne
    let s : World p := { seed with
      memory := load img seed.memory
      cpus := fun k => { seed.cpus k with arch := witness } }
    exact ⟨s, rfl, rfl, rfl, (both s witness (load_loaded image seed.memory) sample).2 i j ne rfl rfl⟩
  intro p s x loaded input a
  simp only [domain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Option.isSome_iff_exists] at input
  obtain ⟨⟨⟨⟨live, _⟩, nz⟩, room⟩, ⟨⟨b, d, e⟩, run⟩⟩ := input
  obtain ⟨first, second, last, branch, exit, up, down, kept, flag⟩ :=
    selected (by simpa using nz) run
  have bound := fetchAll _ loaded
  have f : Bound q.first s.memory := fun z hz => bound z (by simp [Plan.code, hz])
  have m : Bound q.second s.memory := fun z hz => bound z (by simp [Plan.code, hz])
  have l : Bound q.last s.memory := fun z hz => bound z (by simp [Plan.code, hz])
  have gain : (word a b).toNat = (word a x).toNat + 1 := by
    unfold a
    rw [up, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  suffices universal : ∀ i, cpu s i = x → ∀ h u t, Runs i q.first s h → Runs i q.second h u → Runs i q.last u t →
      (∃ w, Local (q.body ++ [q.dec]) (cpu h i) w ∧ w.isa.flags.zf = false ∧
        Local [q.test] w (cpu u i)) ∧
      Routed r cfg key i s h u t (fun y => cut x (cpu y i)) (count i a) by
    refine ⟨universal, ?_⟩
    intro i j ne start other
    obtain ⟨h, sh, hm, hi, hj⟩ := first.realize s i start f
    obtain ⟨v, hv, vm, vj, vi⟩ := first.realize h j ((hj j ne).trans other) (by rw [hm]; exact f)
    obtain ⟨u, vu, um, ui, uj⟩ := second.realize v i ((vi i ne.symm).trans hi)
      (by rw [vm, hm]; exact m)
    obtain ⟨t, ut, tm, _, tj⟩ := last.realize u i ui (by rw [um, vm, hm]; exact l)
    have prior := (tj j ne).trans (uj j ne)
    obtain ⟨w, tw, wm, wj, wi⟩ := second.realize t j (prior.trans vj)
      (by rw [tm, um, vm, hm]; exact m)
    obtain ⟨z, wz, _, _, zi⟩ := last.realize w j wj (by rw [wm, tm, um, vm, hm]; exact l)
    exact ⟨h, v, u, t, w, z, sh, hv, vu, ut, tw, wz, by unfold count; rw [vj, other, gain],
      by unfold count; rw [vi i ne.symm, hi, start, gain],
      by unfold count; rw [tj j ne, uj j ne],
      by unfold count; rw [zi i ne.symm, wi i ne.symm],
      (universal i start h u t sh (.outside vm (vi i ne.symm) vu) ut).2,
      (universal j other v w z (.outside hm (hj j ne) hv) (.outside (tm.trans um) prior tw) wz).2⟩
  intro i start h u t sh hu ut
  have peak := sh.result start f first
  have post := hu.result peak (by rw [sh.text]; exact m) second
  have final := ut.result post (by rw [hu.text, sh.text]; exact l) last
  obtain ⟨walk, safe, done, cert, acts⟩ := Route.sound checked ok
  refine ⟨by rw [peak, post]; exact flag, walk, safe, done, ?_⟩
  apply CounterTransfer.transfer cert acts
  · simp [cut, start, live, Route.project]
  · rw [post]; exact branch
  · rw [final]; exact exit
  · unfold count; rw [peak, start]; exact gain
  · unfold count a; rw [post, start, down]
  · unfold count a; rw [final, post, kept]

def Receipt (f : File) (fn obj : Symbol) (c : Checker) (q : Plan)
    (cfg : Cfg) (r : Route) (key : String) : Prop :=
  fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8 ∧
  (q.targets.all (·.matches f true) && names q.code fn [] q.targets) = true ∧
  r.check cfg key = true ∧ ∃ img, parse f.bytes false = some img ∧
    Interleaved img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) c q cfg r key

theorem replay {f : File} {img : Image} {m : Mapping} {fn obj : Symbol}
    {c : Checker} {q : Plan} {cfg : Cfg} {inv : Inv} {r : Route} {key : String}
    (parsed : parse f.bytes false = some img) (valid : m.ok f) (mem : m.segment f ∈ img.segments)
    (sym : fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8)
    (walk : (q.targets.all (·.matches f true) && names q.code fn [] q.targets) = true)
    (raw : q.code.all (fun s => decide (
      s.pc + s.bytes.length ≤ 2^64 ∧ m.base ≤ s.pc ∧ s.pc + s.bytes.length ≤ m.base + m.len ∧
      f.slice (m.off + (s.pc-m.base)) s.bytes.length = s.bytes)) = true)
    (checked : checkInvE cfg inv [] [] = true) (ok : r.check cfg key = true)
    (witness : Arch)
    (sample : domain c q (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) witness = true) :
    Receipt f fn obj c q cfg r key := by
  refine ⟨sym.1, sym.2.1, sym.2.2, walk, ok, img, parsed, interleaved checked ok sample (parse_check parsed) ?_⟩
  intro memory loaded s hit
  obtain ⟨_, lo, hi, bytes⟩ := of_decide_eq_true (List.all_eq_true.mp raw s hit)
  exact (fetch_slice valid mem loaded lo hi).trans bytes

end Solver.Certificate.CounterSchedule
