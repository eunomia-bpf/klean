import Solver.EndToEnd.LinkedWrites

/-! Taken conditional edges in one loaded ELF64 image. Check the first fetch
and, where available, a complete path to a terminal transfer. -/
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
      fetch t.memory b.isa.rip.toNat e.first.length = e.first ∧
      decode (fetch t.memory b.isa.rip.toNat e.first.length) = some op ∧
      b.isa = a.isa.setRip (e.relative d)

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
  exact ⟨live, rfl, rfl, rfl, first, rfl⟩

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

open LinkedWrites

inductive Terminal where
  | ret
  | jump
  deriving DecidableEq

def terminal (xs : Plan) : Option Terminal :=
  match xs.getLast? with
  | some (.ret, _) => some .ret
  | some (.jump _, _) => some .jump
  | _ => none

structure Destination where
  body : Control.Body
  stores : List Nat
  exit : Terminal

def inspectDestination (f : File) (dst : Mapping) (e : Edge) (r : Destination) : Bool :=
  let pc := e.target.base
  let n := r.body.flatten.length
  r.body.head? == some e.first &&
  decide (dst.base ≤ pc ∧ pc + n ≤ dst.base + dst.len ∧ n ≤ e.target.size) &&
  f.slice (dst.off + (pc - dst.base)) n == r.body.flatten &&
  (plan pc r.body).any fun xs =>
    checkPlan xs && widths xs == r.stores && decide (terminal xs = some r.exit) &&
    decide (lift (layout pc r.body) = some (graph (BitVec.ofNat 64 pc) xs))

theorem includeSteps {p : Platform} {small large : List Slice}
    (sub : ∀ x ∈ small, x ∈ large) {s t : MachineState (platform p)} {tr : Trace}
    (path : Steps (machine p (fromBytes small)) s tr t) :
    Steps (machine p (fromBytes large)) s tr t := by
  induction path with
  | refl => exact .refl _
  | step h _ ih =>
    obtain ⟨i, op, ⟨x, hx, pc, dec⟩, rest⟩ := h
    exact .step ⟨i, op, ⟨x, sub x hx, pc, dec⟩, rest⟩ ih

/-- From the taken Jcc, execute the whole destination plan, including the
ISA effect of its last instruction. No liveness is required after RET or JMP. -/
def Transfer (f : File) (img : Image) (e : Edge) (r : Destination) : Prop :=
  let code := layout e.target.base r.body
  let pc := BitVec.ofNat 64 e.target.base
  Receipt f img e ∧ r.body.head? = some e.first ∧ r.body.flatten.length ≤ e.target.size ∧
  ∃ cc d xs, decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩) ∧
    checkPlan xs = true ∧ terminal xs = some r.exit ∧ widths xs = r.stores ∧
    lift code = some (graph pc xs) ∧
    ∀ (prior : PhysicalMemory) (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      let a : State := (s.cpus i).arch
      let entry := a.isa.setRip pc
      s.memory = load img prior → a.isa.rip.toNat = e.branch.pc → a.isa.stopped = false →
      cc.eval a.isa.flags = true →
      ContractSatisfied (machine p (fromBytes code)) s (contract p (graph pc xs)) ∧
      (footprint xs entry).length = r.stores.sum ∧
      ∃ t, Steps (machine p (fromBytes (e.code ++ code))) s
          (.tau :: List.replicate xs.length .tau) t ∧
        Runs xs entry (t.cpus i).arch.isa ∧
        ∀ q, q ∉ footprint xs entry → (t.cpus i).arch.isa.mem.read q = a.isa.mem.read q

theorem transfer {f : File} {img : Image} {dst : Mapping} {e : Edge} {r : Destination}
    (edge : Receipt f img e) (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (ok : inspectDestination f dst e r = true) : Transfer f img e r := by
  simp only [inspectDestination, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.any_eq_true] at ok
  obtain ⟨⟨⟨head, lo, hi, fits⟩, raw⟩, xs, _, ⟨⟨⟨ck, stores⟩, last⟩, lifted⟩⟩ := ok
  refine ⟨edge, head, fits, ?_⟩
  obtain ⟨parsed, _, _, _, _, _, _, g, cc, d, op, _, branch, target, _, takenEdge⟩ := edge
  refine ⟨cc, d, xs, branch, ck, last, stores, lifted, ?_⟩
  intro prior p s i a entry mem rip live flags
  have bound : Bound (layout e.target.base r.body) s.memory := by
    rw [mem]
    apply Control.bound_chunks
    rw [fetch_slice dv dm (load_loaded (parse_check parsed) prior) lo hi, raw]
  refine ⟨LinkedWrites.verified ck lifted p s bound, by rw [footprint_length, stores], ?_⟩
  obtain ⟨u, step, _, alive, _, _, _, _, result⟩ :=
    (takenEdge prior).2.2 p s i mem rip live flags
  have same : ((u.cpus i).arch : State).isa = entry := by
    rw [result]
    simp [entry, ← target, a]
  obtain ⟨b, path, runs, outside⟩ := execution (g := graph (BitVec.ofNat 64 e.target.base) xs)
    ck i (u.cpus i).arch (fun _ => alive) (by rw [same]; exact fun _ h => h)
  obtain ⟨t, steps, final⟩ := path.steps lifted u (by rw [text_preserved step]; exact bound) rfl
  refine ⟨t, Steps.trans (includeSteps (fun _ h => List.mem_append_left _ h) (Steps.single step))
    (includeSteps (fun _ h => List.mem_append_right _ h) steps), ?_⟩
  rw [same] at runs outside
  rw [final]
  exact ⟨runs, outside⟩

end Solver.EndToEnd.LinkedExit
