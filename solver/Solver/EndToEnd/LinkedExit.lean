import Solver.EndToEnd.LinkedWrites

/-! Taken conditional edges in one loaded ELF64 image. Check the first
fetch and optionally continue through a live destination prefix. -/
namespace Solver.EndToEnd.LinkedExit
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86

structure Entry where
  table : Nat
  slot : Nat
  base : Nat
  size : Nat

structure Exit where
  branch : Slice
  target : Entry
  first : List UInt8

structure Edge extends Exit where
  source : Entry
  body : Control.Body

def Entry.valid (e : Entry) (f : File) : Bool := f.function e.table e.slot e.base e.size

def Edge.code (e : Edge) := layout e.source.base e.body

def Edge.relative (e : Edge) (d : Val) : Val :=
  BitVec.ofNat 64 e.branch.pc + BitVec.ofNat 64 e.branch.bytes.length + d

/-- The shared decoder sign-extends rel8 and rel32. Compare the full RIP,
including the instruction length, before accepting a proposed symbol. -/
def matchesTarget (e : Edge) : Bool :=
  match decode e.branch.bytes with
  | some (.user ⟨.jcc _ d, n⟩) =>
    n == e.branch.bytes.length &&
    canonical (e.relative d) && (e.relative d).toNat == e.target.base
  | _ => false

def inspectSource (f : File) (src : Mapping) (s : Entry) (body : Control.Body) : Bool :=
  s.valid f && decide (src.base ≤ s.base ∧ s.base + s.size ≤ src.base + src.len) &&
  f.slice (src.off + (s.base - src.base)) s.size == body.flatten &&
  body.flatten.length == s.size && (lift (layout s.base body)).isSome

def inspect (f : File) (dst : Mapping) (e : Edge) : Bool :=
  e.target.valid f &&
  decide ((e.target.base < e.source.base ∨ e.source.base + e.source.size ≤ e.target.base) ∧
    dst.base ≤ e.target.base ∧ e.target.base + e.first.length ≤ dst.base + dst.len ∧
    e.first.length ≤ e.target.size) &&
  f.slice (dst.off + (e.target.base - dst.base)) e.first.length == e.first &&
  matchesTarget e && (decode e.first).isSome

/-- Start at the branch with its condition true. The CPU that retires it
fetches the proposed instruction from its resulting RIP in the same text. -/
def Taken (e : Edge) (g : Graph) (cc : Cc) (d : Val) (op : Insn) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    s.memory = m → a.isa.rip.toNat = e.branch.pc → a.isa.stopped = false →
    cc.eval a.isa.flags = true →
    ∃ t, (machine p (fromBytes e.code)).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      let b : State := (t.cpus i).arch
      b.isa.stopped = false ∧ b.isa.rip = e.relative d ∧ b.isa.rip.toNat = e.target.base ∧
      b.isa = a.isa.setRip (e.relative d) ∧
      fetch t.memory b.isa.rip.toNat e.first.length = e.first ∧
      decode (fetch t.memory b.isa.rip.toNat e.first.length) = some op

theorem taken {e : Edge} {cc : Cc} {d : Val} {op : Insn} {m : PhysicalMemory}
    {g : Graph} (lifted : lift e.code = some g)
    (bound : Bound e.code m) (member : e.branch ∈ e.code)
    (branch : decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩))
    (canon : canonical (e.relative d) = true) (target : (e.relative d).toNat = e.target.base)
    (hit : fetch m e.target.base e.first.length = e.first) (first : decode e.first = some op) :
    Taken e g cc d op m := by
  intro p s i a mem rip live flags
  let u : Instr := ⟨.jcc cc d, e.branch.bytes.length⟩
  let t := replaceCpu s i { s.cpus i with arch := retire a (X86.step u a.isa) }
  have step : (machine p (fromBytes e.code)).step s .tau t := by
    refine ⟨i, .user u, ⟨e.branch, member, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩
    rw [mem, bound _ member]
    exact branch
  have addr : a.isa.rip + BitVec.ofNat 64 e.branch.bytes.length + d = e.relative d := by
    simp [Edge.relative, ← rip]
  have result : ((t.cpus i).arch : State).isa = a.isa.setRip (e.relative d) := by
    have lock : (Op.jcc cc d).lockIllegal = false := rfl
    simp only [t, replaceCpu, ↓reduceIte, retire, u, X86.step, live, lock, Bool.false_eq_true,
      flags, addr, Cpu.setRipChecked, canon]
    rfl
  refine ⟨t, step, (step_iff lifted (mem.symm ▸ bound)).mp step, ?_⟩
  dsimp only
  rw [result, Cpu.setRip_rip, target, text_preserved step, mem, hit]
  exact ⟨live, rfl, rfl, rfl, rfl, first⟩

def Receipt (f : File) (img : Image) (e : Edge) : Prop :=
  parse f.bytes false = some img ∧ e.source.valid f = true ∧ e.target.valid f = true ∧
  e.body.flatten.length = e.source.size ∧ e.branch ∈ e.code ∧
  (e.target.base < e.source.base ∨ e.source.base + e.source.size ≤ e.target.base) ∧
  (∃ dst : Mapping, dst.ok f ∧ dst.segment f true ∈ img.segments ∧
    dst.base ≤ e.target.base ∧ e.target.base + e.first.length ≤ dst.base + dst.len ∧
    e.first.length ≤ e.target.size) ∧
  ∃ g cc d op, lift e.code = some g ∧
    decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩) ∧
    (e.relative d).toNat = e.target.base ∧ decode e.first = some op ∧
    ∀ prior, let m := load img prior
      Bound e.code m ∧ fetch m e.target.base e.first.length = e.first ∧ Taken e g cc d op m

theorem replay {f : File} {img : Image} {src dst : Mapping} {e : Edge}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (source : inspectSource f src e.source e.body = true)
    (member : e.branch ∈ e.code) (ok : inspect f dst e = true) : Receipt f img e := by
  simp only [inspectSource, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at source
  obtain ⟨⟨⟨⟨srcSym, lo, hi⟩, raw⟩, len⟩, g, lifted⟩ := source
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨dstSym, outside, dl, dh, fits⟩, bytes⟩, matchOk⟩, op, first⟩ := ok
  unfold matchesTarget at matchOk
  split at matchOk <;> try contradiction
  next cc d n branch =>
    simp only [Bool.and_eq_true, beq_iff_eq] at matchOk
    obtain ⟨⟨rfl, canon⟩, target⟩ := matchOk
    refine ⟨parsed, srcSym, dstSym, len, member, outside,
      ⟨dst, dv, dm, dl, dh, fits⟩, g, cc, d, op, lifted, branch,
      target, first, fun prior => ?_⟩
    have loaded := load_loaded (parse_check parsed) prior
    have bound : Bound e.code (load img prior) := by
      apply Control.bound_chunks
      rw [len, fetch_slice sv sm loaded lo hi, raw]
    have hit := (fetch_slice dv dm loaded dl dh).trans bytes
    exact ⟨bound, hit, taken lifted bound member branch canon target hit first⟩

def key (x : Slice) := (x.pc, x.bytes)

/-- Check a complete source once even when it has many external exits. -/
theorem batch {f : File} {img : Image} {src dst : Mapping} {s : Entry}
    {body : Control.Body} {exits : List Exit}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (source : inspectSource f src s body = true)
    (members : (exits.map (fun x => key x.branch)).isSublist
      ((layout s.base body).map key) = true)
    (ok : exits.all (fun x => inspect f dst ⟨x, s, body⟩) = true) :
    ∀ x ∈ exits, Receipt f img ⟨x, s, body⟩ := by
  intro x hx
  have sub := List.isSublist_iff_sublist.mp members
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem hx))
  have same : y = x.branch := by
    cases y
    cases h : x.branch
    rw [h] at eq
    simpa [key] using eq
  exact replay parsed sv sm dv dm source (same ▸ hy) (List.all_eq_true.mp ok x hx)

/-- The executed part ends immediately before the next complete instruction. -/
structure Prefix where
  body : Control.Body
  stores : List Nat
  next : List UInt8

def Prefix.stop (x : Prefix) (e : Edge) := e.target.base + x.body.flatten.length

open LinkedWrites in
def inspectPrefix (f : File) (dst : Mapping) (e : Edge) (x : Prefix) : Bool :=
  let pc := e.target.base
  let n := x.body.flatten.length
  let stop := x.stop e
  x.body.head? == some e.first &&
  decide (dst.base ≤ pc ∧ stop + x.next.length ≤ dst.base + dst.len ∧
    n + x.next.length ≤ e.target.size ∧ stop < 2^64) &&
  f.slice (dst.off + (pc - dst.base)) n == x.body.flatten &&
  f.slice (dst.off + (stop - dst.base)) x.next.length == x.next &&
  (decode x.next).isSome &&
  (plan pc x.body).any fun xs =>
    !xs.isEmpty && checkEnd false xs && widths xs == x.stores &&
    (endRip (BitVec.ofNat 64 pc) xs).toNat == stop &&
    decide (lift (layout pc x.body) = some (graph (BitVec.ofNat 64 pc) xs))

/- Start at the taken edge, without restarting the CPU at the destination.
The destination contract and trace both use the state produced by the Jcc. -/
open LinkedWrites in
def PrefixReceipt (f : File) (img : Image) (e : Edge) (x : Prefix) : Prop :=
  let pc := e.target.base
  let code := layout pc x.body
  let addr := BitVec.ofNat 64 pc
  Receipt f img e ∧ x.body.head? = some e.first ∧
  x.body.flatten.length + x.next.length ≤ e.target.size ∧
  ∃ g cc d xs op, lift e.code = some g ∧
    decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩) ∧
    xs ≠ [] ∧ checkEnd false xs = true ∧ widths xs = x.stores ∧
    lift code = some (graph addr xs) ∧ decode x.next = some op ∧
    ∀ (prior : PhysicalMemory) (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      let a : State := (s.cpus i).arch
      s.memory = load img prior → a.isa.rip.toNat = e.branch.pc →
      a.isa.stopped = false → cc.eval a.isa.flags = true →
      ∃ t u, (machine p (fromBytes e.code)).step s .tau t ∧
        (machine p (fromGraph g)).step s .tau t ∧
        (t.cpus i).arch.isa = a.isa.setRip addr ∧
        ContractSatisfied (machine p (fromBytes code)) t (contract p (graph addr xs)) ∧
        Steps (machine p (fromBytes code)) t (List.replicate xs.length .tau) u ∧
        let b := (u.cpus i).arch.isa
        let spans := footprint xs (t.cpus i).arch.isa
        spans.length = x.stores.sum ∧
        (∀ q, q ∉ spans → b.mem.read q = a.isa.mem.read q) ∧
        b.stopped = false ∧ b.rip.toNat = x.stop e ∧
        fetch u.memory b.rip.toNat x.next.length = x.next ∧
        decode (fetch u.memory b.rip.toNat x.next.length) = some op

open LinkedWrites in
theorem replayPrefix {f : File} {img : Image} {e : Edge} {x : Prefix} {dst : Mapping}
    (edge : Receipt f img e) (valid : dst.ok f) (mem : dst.segment f ∈ img.segments)
    (ok : inspectPrefix f dst e x = true) : PrefixReceipt f img e x := by
  simp only [inspectPrefix, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.any_eq_true, Option.isSome_iff_exists, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨first, lo, hi, fits, _⟩, bytes⟩, next⟩, op, dec⟩,
    xs, _, ⟨⟨⟨⟨ne, ck⟩, stores⟩, stop⟩, lifted⟩⟩ := ok
  have original := edge
  obtain ⟨parsed, _, _, _, _, _, _, g, cc, d, _, src, branch, _, _, run⟩ := edge
  refine ⟨original, first, fits, g, cc, d, xs, op, src, branch, ne, ck, stores, lifted, dec, ?_⟩
  intro prior p s i a h rip live flags
  obtain ⟨t, step, sim, alive, _, hit, state, _, _⟩ := (run prior).2.2 p s i h rip live flags
  have addr : (t.cpus i).arch.isa.rip = BitVec.ofNat 64 e.target.base := by
    simp [← hit]
  have same : (t.cpus i).arch.isa = a.isa.setRip (BitVec.ofNat 64 e.target.base) := by
    rw [← addr, state, Cpu.setRip_rip]
  have text := (text_preserved step).trans h
  have loaded := load_loaded (parse_check parsed) prior
  have bound : Bound (layout e.target.base x.body) t.memory := by
    apply Control.bound_chunks
    have endOk : e.target.base + x.body.flatten.length ≤ dst.base + dst.len :=
      Nat.le_trans (Nat.le_add_right (x.stop e) _) hi
    rw [text, fetch_slice valid mem loaded lo endOk, bytes]
  obtain ⟨b, path, outside, last⟩ := execution (g := graph (BitVec.ofNat 64 e.target.base) xs)
    ck i (t.cpus i).arch (fun _ => alive) (by rw [addr]; exact fun _ h => h)
  obtain ⟨go, final⟩ := last rfl alive
  obtain ⟨u, steps, result⟩ := path.steps lifted t bound rfl
  have stable : u.memory = load img prior :=
    steps.invariant_induction (Inv := fun v => v.memory = load img prior)
      (fun _ _ _ eq step => (text_preserved step).trans eq) text
  have endPc : b.isa.rip.toNat = x.stop e := by rw [final, addr, stop]
  have fetchNext : fetch (load img prior) (x.stop e) x.next.length = x.next := (fetch_slice valid mem loaded
    (Nat.le_trans lo (Nat.le_add_right e.target.base x.body.flatten.length)) hi).trans next
  refine ⟨t, u, step, sim, same, LinkedWrites.verified ck lifted p t bound, steps, ?_⟩
  dsimp only
  rw [result, footprint_length, stores, endPc, stable, fetchNext]
  exact ⟨rfl, fun q miss => (outside q miss).trans (by rw [same]; rfl), go, rfl, rfl, dec⟩

end Solver.EndToEnd.LinkedExit
