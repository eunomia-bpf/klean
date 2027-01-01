import Solver.Certificate.LoadMap

/-! Control transfers in one loaded ELF64 image. External conditional edges
stop at destination fetch. Internal direct jumps also execute that instruction. -/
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
  exact ⟨live, rfl, rfl, rfl, first⟩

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

/-- A local edge inside one symbol. Neither window requires a complete
partition of the intervening bytes or a path from the symbol entry. -/
structure Jump where
  src : Slice
  dst : Slice

namespace Jump

def code (j : Jump) := [j.src, j.dst]

def relative (j : Jump) (d : Val) : Val :=
  BitVec.ofNat 64 j.src.pc + BitVec.ofNat 64 j.src.bytes.length + d

def check (j : Jump) : Bool :=
  match decode j.src.bytes, decode j.dst.bytes with
  | some (.user ⟨.jmp (.rel d), n⟩), some (.user _) =>
    n == j.src.bytes.length && canonical (j.relative d) &&
    (j.relative d).toNat == j.dst.pc && (lift j.code).isSome
  | _, _ => false

def inspect (f : File) (r : Mapping) (e : Entry) (j : Jump) : Bool :=
  j.check && j.code.all fun x =>
    decide (e.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ e.base + e.size ∧
      r.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ r.base + r.len) &&
    f.slice (r.off + (x.pc - r.base)) x.bytes.length == x.bytes

/-- Execute the destination with exactly the CPU and text left by the jump.
The second instruction may itself branch, write data or stop the CPU. -/
def Pair (j : Jump) (g : Graph) (u : Instr) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    s.memory = m → a.isa.rip.toNat = j.src.pc → a.isa.stopped = false →
    ∃ t v, (machine p (fromBytes j.code)).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      (machine p (fromBytes j.code)).step t .tau v ∧
      (machine p (fromGraph g)).step t .tau v ∧
      let b : State := (t.cpus i).arch
      b.isa.rip.toNat = j.dst.pc ∧ b.isa = a.isa.setRip b.isa.rip ∧
      decode (fetch t.memory b.isa.rip.toNat j.dst.bytes.length) = some (.user u) ∧
      (v.cpus i).arch = retire b (X86.step u b.isa)

theorem execute {j : Jump} {g : Graph} {d : Val} {u : Instr} {m : PhysicalMemory}
    (lifted : lift j.code = some g) (bound : Bound j.code m)
    (branch : decode j.src.bytes = some (.user ⟨.jmp (.rel d), j.src.bytes.length⟩))
    (canon : canonical (j.relative d) = true) (target : (j.relative d).toNat = j.dst.pc)
    (dest : decode j.dst.bytes = some (.user u)) : Pair j g u m := by
  intro p s i a mem rip live
  let jump : Instr := ⟨.jmp (.rel d), j.src.bytes.length⟩
  let t := replaceCpu s i { s.cpus i with arch := retire a (X86.step jump a.isa) }
  have step : (machine p (fromBytes j.code)).step s .tau t := by
    refine ⟨i, .user jump, ⟨j.src, by simp [code], rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩
    rw [mem, bound _ (by simp [code])]
    exact branch
  let b : State := (t.cpus i).arch
  have addr : a.isa.rip + BitVec.ofNat 64 j.src.bytes.length + d = j.relative d := by
    simp [relative, ← rip]
  have result : b.isa = a.isa.setRip (j.relative d) := by
    have lock : (Op.jmp (.rel d)).lockIllegal = false := rfl
    simp only [b, t, replaceCpu, ↓reduceIte, retire, jump, X86.step, live, lock,
      Bool.false_eq_true, addr, Cpu.setRipChecked, canon]
    rfl
  have pc : b.isa.rip.toNat = j.dst.pc := by rw [result, Cpu.setRip_rip, target]
  have stable := (text_preserved step).trans mem
  have hit : decode (fetch t.memory j.dst.pc j.dst.bytes.length) = some (.user u) := by
    rw [stable, bound _ (by simp [code]), dest]
  let v := replaceCpu t i { t.cpus i with arch := retire b (X86.step u b.isa) }
  have next : (machine p (fromBytes j.code)).step t .tau v :=
    ⟨i, .user u, ⟨j.dst, by simp [code], pc.symm, hit⟩,
      ⟨by change b.isa.stopped = false; rw [result]; exact live, by simp⟩, rfl, rfl⟩
  refine ⟨t, v, step, (step_iff lifted (mem.symm ▸ bound)).mp step, next,
    (step_iff lifted (stable.symm ▸ bound)).mp next, pc, ?_, ?_, ?_⟩
  · change b.isa = a.isa.setRip b.isa.rip
    rw [result, Cpu.setRip_rip]
  · exact pc.symm ▸ hit
  · simp [v, replaceCpu, b]
    rfl

def Receipt (f : File) (img : Image) (e : Entry) (j : Jump) : Prop :=
  parse f.bytes false = some img ∧ e.valid f = true ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f true ∈ img.segments ∧
    ∀ x ∈ j.code, e.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ e.base + e.size ∧
      r.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ r.base + r.len) ∧
  ∃ g d u, lift j.code = some g ∧
    decode j.src.bytes = some (.user ⟨.jmp (.rel d), j.src.bytes.length⟩) ∧
    (j.relative d).toNat = j.dst.pc ∧ decode j.dst.bytes = some (.user u) ∧
    ∀ prior, let m := load img prior
      Bound j.code m ∧ Pair j g u m

theorem batch {f : File} {img : Image} {r : Mapping} {rows : List (Entry × List Jump)}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (ok : rows.all (fun (e, js) => e.valid f && js.all (inspect f r e)) = true) :
    ∀ row ∈ rows, ∀ j ∈ row.2, Receipt f img row.1 j := by
  rintro ⟨e, js⟩ hr j hj
  obtain ⟨sym, all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
  have pass := List.all_eq_true.mp all j hj
  simp only [inspect, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at pass
  obtain ⟨ck, spans⟩ := pass
  unfold check at ck
  split at ck <;> try contradiction
  next d n u branch dest =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at ck
    obtain ⟨⟨⟨rfl, canon⟩, target⟩, g, lifted⟩ := ck
    refine ⟨parsed, sym, ⟨r, valid, seg, fun x h => (spans x h).1⟩, g, d, u,
      lifted, branch, target, dest, fun prior => ?_⟩
    have bound : Bound j.code (load img prior) := by
      intro x hx
      obtain ⟨⟨_, _, lo, hi⟩, bytes⟩ := spans x hx
      exact (fetch_slice valid seg (load_loaded (parse_check parsed) prior) lo hi).trans bytes
    exact ⟨bound, execute lifted bound branch canon target dest⟩

end Jump

end Solver.EndToEnd.LinkedExit
