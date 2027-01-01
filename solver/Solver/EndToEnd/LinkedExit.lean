import Solver.Certificate.LoadMap

/-! Taken conditional edges in one loaded ELF64 image. The claim ends at
the first complete instruction fetch at the destination. -/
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

def Path (e : Edge) (g : Graph) (cc : Cc) (take : Bool)
    (rip : Val) (pc : Nat) (bytes : List UInt8) (op : Insn) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    s.memory = m → a.isa.rip.toNat = e.branch.pc → a.isa.stopped = false →
    cc.eval a.isa.flags = take →
    ∃ t, (machine p (fromBytes e.code)).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      let b : State := (t.cpus i).arch
      b.isa.stopped = false ∧ b.isa.rip = rip ∧ b.isa.rip.toNat = pc ∧
      fetch t.memory b.isa.rip.toNat bytes.length = bytes ∧
      decode (fetch t.memory b.isa.rip.toNat bytes.length) = some op

def Taken (e : Edge) (g : Graph) (cc : Cc) (d : Val) (op : Insn) (m : PhysicalMemory) : Prop :=
  Path e g cc true (e.relative d) e.target.base e.first op m

/-- The lifted step and the byte step retire the same instruction. Select
the next fetch using the incoming flags, without replacing the CPU. -/
theorem fetchAfter {e : Edge} {cc : Cc} {d : Val} {op : Insn} {m : PhysicalMemory}
    {g : Graph} (lifted : lift e.code = some g)
    (bound : Bound e.code m) (member : e.branch ∈ e.code)
    (branch : decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩))
    {take : Bool} {rip : Val} {pc : Nat} {bytes : List UInt8}
    (dest : (if take then e.relative d else e.relative 0) = rip)
    (canon : take = true → canonical (e.relative d) = true) (target : rip.toNat = pc)
    (hit : fetch m pc bytes.length = bytes) (first : decode bytes = some op) :
    Path e g cc take rip pc bytes op m := by
  intro p s i a mem atBranch live flags
  let u : Instr := ⟨.jcc cc d, e.branch.bytes.length⟩
  let t := replaceCpu s i { s.cpus i with arch := retire a (X86.step u a.isa) }
  have step : (machine p (fromBytes e.code)).step s .tau t := by
    refine ⟨i, .user u, ⟨e.branch, member, atBranch.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩
    rw [mem, bound _ member]
    exact branch
  have addr : a.isa.rip + BitVec.ofNat 64 e.branch.bytes.length = e.relative 0 := by
    simp [Edge.relative, ← atBranch]
  have result : ((t.cpus i).arch : State).isa = a.isa.setRip rip := by
    have lock : (Op.jcc cc d).lockIllegal = false := rfl
    simp only [t, replaceCpu, ↓reduceIte, retire, u, X86.step, live, lock,
      Bool.false_eq_true, flags, addr, ← dest]
    cases take
    · rfl
    · simp only [↓reduceIte, Cpu.setRipChecked, show e.relative 0 + d = e.relative d by simp [Edge.relative],
        canon rfl]
      rfl
  refine ⟨t, step, (step_iff lifted (mem.symm ▸ bound)).mp step, ?_⟩
  dsimp only
  rw [result, Cpu.setRip_rip, target, text_preserved step, mem, hit]
  exact ⟨live, rfl, rfl, rfl, first⟩

theorem taken {e : Edge} {cc : Cc} {d : Val} {op : Insn} {m : PhysicalMemory}
    {g : Graph} (lifted : lift e.code = some g)
    (bound : Bound e.code m) (member : e.branch ∈ e.code)
    (branch : decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩))
    (canon : canonical (e.relative d) = true) (target : (e.relative d).toNat = e.target.base)
    (hit : fetch m e.target.base e.first.length = e.first) (first : decode e.first = some op) :
    Taken e g cc d op m := by
  exact fetchAfter lifted bound member branch (take := true) rfl (fun _ => canon) target hit first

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

def fall (x : Exit) (bytes : List UInt8) : Slice :=
  ⟨x.branch.pc + x.branch.bytes.length, bytes⟩

def checkFall (s : Entry) (x : Exit) (bytes : List UInt8) : Bool :=
  let next := fall x bytes
  decide (s.base ≤ next.pc ∧ next.pc + bytes.length ≤ s.base + s.size ∧ next.pc < 2^64) &&
    (decode bytes).isSome

/-- Both outcomes start at the same checked branch with the same graph,
displacement and store. The successor instruction is fetched, not run. -/
def Both (f : File) (img : Image) (e : Edge) (bytes : List UInt8) : Prop :=
  Receipt f img e ∧ fall e.toExit bytes ∈ e.code ∧
  ∃ g cc d op next, lift e.code = some g ∧
    decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩) ∧
    decode e.first = some op ∧ decode bytes = some next ∧
    ∀ prior, let m := load img prior
      Taken e g cc d op m ∧
      Path e g cc false (e.relative 0) (e.branch.pc + e.branch.bytes.length) bytes next m

theorem both {f : File} {img : Image} {e : Edge} {bytes : List UInt8}
    (receipt : Receipt f img e) (member : fall e.toExit bytes ∈ e.code)
    (check : checkFall e.source e.toExit bytes = true) : Both f img e bytes := by
  refine ⟨receipt, member, ?_⟩
  obtain ⟨_, _, _, _, branchMem, _, _, g, cc, d, op, lifted, branch, _, first, runs⟩ := receipt
  obtain ⟨bounds, decoded⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨_, _, small⟩ := of_decide_eq_true bounds
  obtain ⟨next, decoded⟩ := Option.isSome_iff_exists.mp decoded
  change e.branch.pc + e.branch.bytes.length < 2^64 at small
  have addr : (e.relative 0).toNat = e.branch.pc + e.branch.bytes.length := by
    simp [Edge.relative, ← BitVec.ofNat_add, Nat.mod_eq_of_lt small]
  refine ⟨g, cc, d, op, next, lifted, branch, first, decoded, fun prior => ?_⟩
  obtain ⟨bound, _, yes⟩ := runs prior
  exact ⟨yes, fetchAfter lifted bound branchMem branch (take := false) rfl
    (by simp) addr (bound _ member) decoded⟩

theorem bothBatch {f : File} {img : Image} {s : Entry} {body : Control.Body}
    {pairs : List (Exit × List UInt8)}
    (takenEdges : ∀ x ∈ pairs.map Prod.fst, Receipt f img ⟨x, s, body⟩)
    (members : (pairs.map (fun x => key (fall x.1 x.2))).isSublist
      ((layout s.base body).map key) = true)
    (ok : pairs.all (fun x => checkFall s x.1 x.2) = true) :
    ∀ x ∈ pairs, Both f img ⟨x.1, s, body⟩ x.2 := by
  intro x hx
  have sub := List.isSublist_iff_sublist.mp members
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem hx))
  have same : y = fall x.1 x.2 := by
    cases y
    simpa [key, fall] using eq
  exact both (takenEdges _ (List.mem_map_of_mem hx)) (same ▸ hy) (List.all_eq_true.mp ok x hx)

end Solver.EndToEnd.LinkedExit
