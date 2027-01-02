import Solver.Certificate.LinkedPointer

/-! Bounds through internal direct jumps, on the original executable store. -/
namespace Solver.EndToEnd.LinkedRange
open Solver.Binary.LinkedCfg Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
open Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedGraph

structure Extent where
  base : Nat
  size : Nat

/-- Use the entire symbol, independently of which boundaries were proposed. -/
def internal (e : Extent) (next : Val) : Node → Option Val
  | .scalar (.jump d) =>
    let dst := next + d
    if e.base ≤ dst.toNat ∧ dst.toNat < e.base + e.size then some dst else none
  | _ => none

def finish (e : Extent) (next : Val) (a : Node) : Bool :=
  a.done && (internal e next a).isNone

def successors (e : Extent) (P : Val → Bool) (next : Val) (a : Node) : Bool :=
  a.successors P next && match internal e next a with
  | some dst => canonical dst && P dst
  | none => true

theorem retire {e : Extent} {g : Table} {a : Node} {n : Nat} {c : Cpu}
    (live : c.stopped = false) (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true)
    (P : Val → Bool) (all : successors e P (c.rip + BitVec.ofNat 64 n) a = true)
    (more : finish e (c.rip + BitVec.ofNat 64 n) a = false) :
    (a.run n c).stopped = false ∧ P (a.run n c).rip = true := by
  obtain ⟨ordinary, jump⟩ := Bool.and_eq_true_iff.mp all
  cases h : internal e (c.rip + BitVec.ofNat 64 n) a with
  | none =>
    exact (Node.retire live ok P ordinary).2 (by simpa [finish, h] using more)
  | some dst =>
    rw [h] at jump
    obtain ⟨canon, hit⟩ := Bool.and_eq_true_iff.mp jump
    unfold internal at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    simp only [Node.run, Action.run, Action.op, X86.step, live, Cpu.setRipChecked, canon]
    exact ⟨live, hit⟩

abbrev Rank := Val → Nat

def lower (g : Table) (r : Rank) (pc dst : Val) : Bool :=
  boundary g dst && decide (0 < r dst ∧ r dst < r pc)

/-- Zero omits a node only when no positive node leads to it. -/
def checkRanks (e : Extent) (g : Table) (r : Rank) : Bool :=
  (decoded g).all fun (pc, next, op) => op.any fun a =>
    r pc == 0 || successors e (lower g r pc) next a

variable {p : Platform} {i : CpuId} {g : Table} {e : Extent} {r : Rank}

def budget (r : Rank) (s : State p) (i : CpuId) : Nat :=
  if code s i = [] then 0 else r (cpu s i).rip

def Ready (g : Table) (r : Rank) (s : State p) (i : CpuId) : Prop :=
  LinkedGraph.Good g s i ∧ (code s i ≠ [] → 0 < r (cpu s i).rip)

theorem advance {s t : State p} {l : Label} (ck : checkRanks e g r = true)
    (ok : Ready g r s i) (step : (LinkedGraph.machine p i g true (finish e)).step s l t) :
    Ready g r t i ∧ budget r t i < budget r s i ∧ (cpu t i).mem = (cpu s i).mem ∧
      t.memory = s.memory ∧ (LinkedGraph.machine p i g false (finish e)).step s l t := by
  obtain ⟨lifted, more, b, a, mem, dec, here, rfl⟩ := checked_step ok.1 step
  have pos := ok.2 more
  have ranks := List.all_eq_true.mp ck _ (List.mem_map_of_mem mem)
  simp only [dec, Option.any_some, beq_iff_eq, Bool.or_eq_true] at ranks
  obtain ⟨ram, table, windows, ready⟩ := ok.1
  have live := (ready more).1
  have same := (Node.frame live here).1
  have ram' : mirror (a.run b.length (cpu s i)).mem = s.memory := by rw [same, ram]
  have next (hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a = false) :=
    retire live here (lower g r _) (ranks.resolve_left (Nat.ne_of_gt pos)) hd
  simp only [lower, Bool.and_eq_true, decide_eq_true_eq] at next
  refine ⟨?_, ?_, by rw [cpu_install, same], ram', lifted⟩ <;>
    simp only [Ready, LinkedGraph.Good, budget, code_install, cpu_install, ite_eq_right more] <;>
    cases hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a
  · specialize next hd
    exact ⟨⟨rfl, table, by rw [same]; exact windows, fun _ => ⟨next.1, next.2.1⟩⟩,
      fun _ => next.2.2.1⟩
  · exact ⟨⟨rfl, table, by rw [same]; exact windows, fun ne => (ne rfl).elim⟩,
      fun ne => (ne rfl).elim⟩
  · simpa only [Bool.false_eq_true, ite_false, ite_eq_right more] using (next hd).2.2.2
  · exact pos

theorem rule (p : Platform) (i : CpuId) (ck : checkRanks e g r = true) :
    Rule (LinkedGraph.machine p i g true (finish e)) (LinkedGraph.machine p i g false (finish e))
      (fun s => Ready g r s i) (LinkedBlock.frame i) := by
  intro s l t ok step
  obtain ⟨next, _, mem, ram, lifted⟩ := advance ck ok step
  exact ⟨next, ⟨mem, ram⟩, lifted⟩

def simulation (p : Platform) (i : CpuId) (ck : checkRanks e g r = true) :=
  (rule p i ck).simulation

def contract (p : Platform) (i : CpuId) (e : Extent) (g : Table) (r : Rank) (n : Nat) :
    Contract (platform p) where
  pre s := Ready g r s i ∧ budget r s i = n
  post s := Ready g r s i ∧ (code s i ≠ [] →
    ∃ t, (LinkedGraph.machine p i g true (finish e)).step s .tau t)
  rely _ _ := True
  guarantee := LinkedBlock.frame i
  traceSafe tr := tr.length ≤ n

theorem verified {s : State p} (ck : checkRanks e g r = true) (ok : Ready g r s i) :
    ContractSatisfied (LinkedGraph.machine p i g true (finish e)) s
      (contract p i e g r (budget r s i)) := by
  refine (rule p i ck).verified ok ⟨ok, rfl⟩ (fun _ h => ⟨h, progressWith _ h.1⟩) ?_
  intro tr t path
  exact Nat.le_of_add_right_le ((rule p i ck).ranked (fun u => budget r u i)
    (fun _ _ _ h step => (advance ck h step).2.1) ok path)

def ranks (g : Table) (ns : List Nat) : Rank :=
  fun pc => (((g.map Prod.fst).zip ns).lookup pc).getD 0

/-- The addresses which `successors` asks of its predicate, read off the rule
itself. `none` means that no predicate admits the node. -/
def required (e : Extent) (next : Val) (a : Node) : Option (List Val) :=
  let targets := next :: match a with
    | .scalar (.jump d) | .branch _ d => [next + d]
    | .scalar _ => []
  if successors e (fun _ => true) next a then
    some (targets.filter fun t => !successors e (· != t) next a)
  else none

/-- Untrusted rank search over the reversed graph, visiting each node and edge
once. A node is ranked after all its successors, one above the largest of them;
unresolved nodes keep rank zero. `checkRanks` rechecks the result. -/
def propose (e : Extent) (g : Table) : List Nat := Id.run do
  let nodes := (decoded g).toArray
  let mut index : Std.HashMap Val Nat := {}
  for h : j in [:nodes.size] do
    index := index.insertIfNew nodes[j].1 j
  let mut pending := Array.replicate nodes.size 0
  let mut preds : Array (List Nat) := Array.replicate nodes.size []
  let mut ns := Array.replicate nodes.size 0
  let mut queue : Array Nat := #[]
  for h : j in [:nodes.size] do
    let (_, next, op) := nodes[j]
    let some deps := op.bind (required e next) |>.bind (·.mapM (index[·]?)) | continue
    pending := pending.set! j deps.length
    for d in deps do
      preds := preds.modify d (j :: ·)
    if deps.isEmpty then
      ns := ns.set! j 1
      queue := queue.push j
  -- Ranks leave the queue in increasing order, so the last successor is largest.
  for head in [:nodes.size] do
    let some j := queue[head]? | break
    for q in preds[j]! do
      pending := pending.modify q (· - 1)
      if pending[q]! == 0 then
        ns := ns.set! q (ns[j]! + 1)
        queue := queue.push q
  return ns.toList

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  body : Block
  values : List Nat
  steps : Nat

def Row.extent (x : Row) : Extent := ⟨x.pc, x.body.flatten.length⟩
def Row.graph (x : Row) := layout (BitVec.ofNat 64 x.pc) x.body
def Row.rank (x : Row) := ranks x.graph x.values

def hasJump (e : Extent) (g : Table) : Bool :=
  (decoded g).any fun (_, next, op) => op.any fun a => (internal e next a).isSome

def inspect (f : File) (text : Mapping) (x : Row) : Bool :=
  let n := x.body.flatten.length
  decide (text.base ≤ x.pc ∧ x.pc + n ≤ text.base + text.len) &&
  f.function x.table x.symbol x.pc n &&
  (f.slice (text.off + (x.pc - text.base)) n).map UInt8.toBitVec == x.body.flatten &&
  LinkedGraph.accept x.pc x.body && hasJump x.extent x.graph &&
  decide (x.values.length = x.body.length ∧ 0 < x.steps ∧ x.steps ≤ x.body.length ∧
    x.rank (BitVec.ofNat 64 x.pc) = x.steps) && checkRanks x.extent x.graph x.rank

/-- A loaded executable symbol, including its internal direct jumps. -/
def Receipt (f : File) (img : Image) (x : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function x.table x.symbol x.pc x.body.flatten.length = true ∧
  hasJump x.extent x.graph = true ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 x.pc, ms := none } x.body
      let exec := LinkedGraph.machine p i x.graph true (finish x.extent)
      ContractSatisfied exec start (contract p i x.extent x.graph x.rank x.steps) ∧
      ∀ tr t, Steps exec start tr t →
        Steps (LinkedGraph.machine p i x.graph false (finish x.extent)) start (mapTrace some tr) t

theorem replay {f : File} {img : Image} {text : Mapping} {x : Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspect f text x = true) : Receipt f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨lo, hi⟩, sym⟩, eq⟩, accepted⟩, jump⟩, _, pos, _, rank⟩, ck⟩ := ok
  refine ⟨parsed, sym, jump, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i start exec
  have ready : Ready x.graph x.rank start i := by
    refine ⟨good_install s i _ accepted ?_, ?_⟩
    · rw [LinkedPointer.fetch_mirror, fetch_slice tv tm loaded lo hi, eq]
    · simp only [start, cpu_install, rank]
      exact fun _ => pos
  have cost : budget x.rank start i = x.steps := by
    have ne : x.body ≠ [] := by intro h; simp [LinkedGraph.accept, h] at accepted
    simp [budget, start, ne, rank]
  exact ⟨cost ▸ verified ck ready, fun _ _ path => ((rule p i ck).replay ready path).1⟩

end Solver.EndToEnd.LinkedRange

/-! A taken back edge and its scalar header share the checked table and
the original store. The header falls through and leaves the CPU live. -/
namespace Solver.EndToEnd.LinkedBackedge
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock
open Solver.EndToEnd.LinkedGraph

variable {p : Platform} {i : CpuId} {g : Table}

theorem backedge_header {s t u : State p} {l : Label}
    (ok : Good g s i)
    (step : (machine p i g true).step s l t)
    (back : (cpu t i).rip.toNat < (cpu s i).rip.toNat)
    (headerScalar : ∀ b a, ((cpu t i).rip, b) ∈ g → decodeNode b = some a →
      ∃ a', a = .scalar a' ∧ a'.terminal = false)
    (headerStep : (machine p i g true).step t .tau u) :
    (cpu u i).mem = (cpu s i).mem ∧ u.memory = s.memory ∧
    (cpu t i).rip.toNat < (cpu s i).rip.toNat ∧
    ∃ b a', ((cpu t i).rip, b) ∈ g ∧ decodeNode b = some (.scalar a') ∧
      a'.terminal = false ∧
      (cpu u i).rip = (cpu t i).rip + BitVec.ofNat 64 b.length ∧
      (cpu u i).stopped = false := by
  obtain ⟨goodT, memT, ramT, _⟩ := advance ok step
  obtain ⟨_, more, b, a, mem, dec, check, rfl⟩ := checked_step goodT headerStep
  obtain ⟨a', rfl, hterm⟩ := headerScalar b a mem dec
  have live : (cpu t i).stopped = false := (goodT.2.2.2 more).1
  have legal : a'.op.lockIllegal = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp check).2
  obtain ⟨same, next⟩ := Action.frame a' b.length (cpu t i) live legal
  refine ⟨?_, ?_, back, b, a', mem, dec, hterm, ?_⟩
  · simpa only [cpu_install, Node.run] using same.trans memT
  · exact (congrArg mirror same).trans (goodT.1.symm.trans ramT)
  · simpa only [cpu_install, Node.run] using next hterm

/-- The header step exists whenever the invocation has not ended. -/
theorem backedge_header_step {s t : State p}
    (ok : Good g s i)
    (step : (machine p i g true).step s l t)
    (back : (cpu t i).rip.toNat < (cpu s i).rip.toNat)
    (more : code t i ≠ [])
    (headerScalar : ∀ b a, ((cpu t i).rip, b) ∈ g → decodeNode b = some a →
      ∃ a', a = .scalar a' ∧ a'.terminal = false) :
    ∃ u, (machine p i g true).step t .tau u ∧
      (cpu u i).mem = (cpu s i).mem ∧ u.memory = s.memory ∧
      (cpu t i).rip.toNat < (cpu s i).rip.toNat ∧
      ∃ b a', ((cpu t i).rip, b) ∈ g ∧ decodeNode b = some (.scalar a') ∧
        a'.terminal = false ∧
        (cpu u i).rip = (cpu t i).rip + BitVec.ofNat 64 b.length ∧
        (cpu u i).stopped = false := by
  obtain ⟨goodT, _, _, _⟩ := advance ok step
  obtain ⟨u, headerStep⟩ := progress goodT more
  exact ⟨u, headerStep, backedge_header ok step back headerScalar headerStep⟩

end Solver.EndToEnd.LinkedBackedge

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

open Solver.EndToEnd.LinkedBlock (Block mirror install cpu)

/-- The symbol extent fixes the cut. No bytes beyond it are required. -/
def Exclusion (f : File) (img : Image) (e : Entry) (xs : Block) : Prop :=
  parse f.bytes false = some img ∧ e.valid f = true ∧ xs.flatten.length = e.size ∧
  LinkedGraph.acceptExit e.base xs = true ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : LinkedBlock.State p) (i : CpuId),
      let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 e.base, ms := none } xs
      let g := LinkedGraph.layout (BitVec.ofNat 64 e.base) xs
      let cut := LinkedGraph.outside e.base e.size
      let exec := LinkedGraph.machine p i g true (cut := cut)
      ContractSatisfied exec start (LinkedGraph.contract p i g cut) ∧
      ∀ tr t, Steps exec start tr t →
        Steps (LinkedGraph.machine p i g false (cut := cut)) start (mapTrace some tr) t

theorem exclusion {f : File} {img : Image} {src : Mapping} {e : Entry} {xs : Block}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (ok : (e.valid f && decide (src.base ≤ e.base ∧ e.base + e.size ≤ src.base + src.len) &&
      (f.slice (src.off + (e.base - src.base)) e.size).map UInt8.toBitVec == xs.flatten &&
      xs.flatten.length == e.size && LinkedGraph.acceptExit e.base xs) = true) :
    Exclusion f img e xs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨sym, lo, hi⟩, bytes⟩, len⟩, accepted⟩ := ok
  refine ⟨parsed, sym, len, accepted, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i start g cut exec
  have good : LinkedGraph.Good g start i cut := by
    apply LinkedGraph.good_install
    · unfold cut
      rw [← len]
      exact (Bool.and_eq_true_iff.mp accepted).1
    · rw [LinkedPointer.fetch_mirror, len, fetch_slice sv sm loaded lo hi, bytes]
  exact ⟨LinkedGraph.verified good, fun _ _ path => ((LinkedGraph.rule p i g cut).replay good path).1⟩

/-! Direct jumps inside one symbol. Each receipt starts at the jump and
retires the destination instruction too. Neither needs a partition of the
other bytes in the symbol or a path from its entry. -/

/-- The first and last byte of a window have canonical addresses. -/
def spanOk (x : Slice) : Bool :=
  canonical (BitVec.ofNat 64 x.pc) && canonical (BitVec.ofNat 64 (x.pc + x.bytes.length - 1))

def windows (f : File) (r : Mapping) (e : Entry) (xs : List Slice) : Bool :=
  xs.all fun x => spanOk x &&
    decide (e.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ e.base + e.size ∧
      r.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ r.base + r.len) &&
    f.slice (r.off + (x.pc - r.base)) x.bytes.length == x.bytes

def Within (r : Mapping) (e : Entry) (xs : List Slice) : Prop :=
  ∀ x ∈ xs, spanOk x = true ∧ e.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ e.base + e.size ∧
    r.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ r.base + r.len

theorem windows_sound {f : File} {img : Image} {r : Mapping} {e : Entry} {xs : List Slice}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (ok : windows f r e xs = true) :
    Within r e xs ∧ ∀ prior, Bound xs (load img prior) := by
  simp only [windows, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  refine ⟨fun x hx => ⟨(ok x hx).1.1, (ok x hx).1.2⟩, fun prior x hx => ?_⟩
  obtain ⟨⟨_, _, _, lo, hi⟩, bytes⟩ := ok x hx
  exact (fetch_slice valid seg (load_loaded (parse_check parsed) prior) lo hi).trans bytes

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
  j.check && windows f r e j.code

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
  (∃ r : Mapping, r.ok f ∧ r.segment f true ∈ img.segments ∧ Within r e j.code) ∧
  ∃ g d u, lift j.code = some g ∧
    decode j.src.bytes = some (.user ⟨.jmp (.rel d), j.src.bytes.length⟩) ∧
    (j.relative d).toNat = j.dst.pc ∧ decode j.dst.bytes = some (.user u) ∧
    ∀ prior, let m := load img prior
      Bound j.code m ∧ Pair j g u m

theorem replay {f : File} {img : Image} {r : Mapping} {e : Entry} {j : Jump}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (sym : e.valid f = true) (pass : inspect f r e j = true) : Receipt f img e j := by
  simp only [inspect, Bool.and_eq_true] at pass
  obtain ⟨ck, spans⟩ := pass
  obtain ⟨within, bound⟩ := windows_sound parsed valid seg spans
  unfold check at ck
  split at ck <;> try contradiction
  next d n u branch dest =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at ck
    obtain ⟨⟨⟨rfl, canon⟩, target⟩, g, lifted⟩ := ck
    exact ⟨parsed, sym, ⟨r, valid, seg, within⟩, g, d, u, lifted, branch, target, dest,
      fun prior => ⟨bound prior, execute lifted (bound prior) branch canon target dest⟩⟩

theorem batch {f : File} {img : Image} {r : Mapping} {rows : List (Entry × List Jump)}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (ok : rows.all (fun (e, js) => e.valid f && js.all (inspect f r e)) = true) :
    ∀ row ∈ rows, ∀ j ∈ row.2, Receipt f img row.1 j := by
  rintro ⟨e, js⟩ hr j hj
  obtain ⟨sym, all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
  exact replay parsed valid seg sym (List.all_eq_true.mp all j hj)

end Jump

/-- A jump whose destination is a conditional branch, with the instruction
at each of the two outgoing addresses. Neither of those is executed. -/
structure Fork where
  jump : Jump
  taken : Slice
  fall : Slice

namespace Fork

def next (k : Fork) : Val :=
  BitVec.ofNat 64 k.jump.dst.pc + BitVec.ofNat 64 k.jump.dst.bytes.length

def check (k : Fork) : Bool :=
  k.jump.check && match decode k.jump.dst.bytes with
  | some (.user ⟨.jcc _ d, n⟩) =>
    n == k.jump.dst.bytes.length &&
    canonical (k.next + d) && (k.next + d).toNat == k.taken.pc &&
    canonical k.next && k.next.toNat == k.fall.pc &&
    (decode k.taken.bytes).isSome && (decode k.fall.bytes).isSome
  | _ => false

def inspect (f : File) (r : Mapping) (e : Entry) (k : Fork) : Bool :=
  k.check && windows f r e k.jump.code && windows f r e [k.taken, k.fall]

/-- The flags at the jump select the successor of the branch. The live CPU
reaches a complete instruction there, in unchanged text. -/
def Split (k : Fork) (g : Graph) (cc : Cc) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    s.memory = m → a.isa.rip.toNat = k.jump.src.pc → a.isa.stopped = false →
    ∃ t v, (machine p (fromBytes k.jump.code)).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      (machine p (fromBytes k.jump.code)).step t .tau v ∧
      (machine p (fromGraph g)).step t .tau v ∧
      let c : State := (v.cpus i).arch
      let out := if cc.eval a.isa.flags then k.taken else k.fall
      c.isa.stopped = false ∧ c.isa.rip.toNat = out.pc ∧
      fetch v.memory c.isa.rip.toNat out.bytes.length = out.bytes ∧
      (decode out.bytes).isSome

theorem execute {k : Fork} {g : Graph} {cc : Cc} {d : Val} {m : PhysicalMemory}
    (pair : Jump.Pair k.jump g ⟨.jcc cc d, k.jump.dst.bytes.length⟩ m)
    (bound : Bound [k.taken, k.fall] m)
    (canon : canonical (k.next + d) = true) (target : (k.next + d).toNat = k.taken.pc)
    (through : k.next.toNat = k.fall.pc)
    (first : (decode k.taken.bytes).isSome) (second : (decode k.fall.bytes).isSome) :
    Split k g cc m := by
  intro p s i a mem rip live
  obtain ⟨t, v, one, oneG, two, twoG, pc, same, _, arch⟩ := pair p s i mem rip live
  refine ⟨t, v, one, oneG, two, twoG, ?_⟩
  dsimp only
  generalize hb : ((t.cpus i).arch : State) = b at pc same arch
  have alive : b.isa.stopped = false := by rw [same]; exact live
  have flags : b.isa.flags = a.isa.flags := by rw [same]; rfl
  have addr : b.isa.rip + BitVec.ofNat 64 k.jump.dst.bytes.length = k.next := by
    simp [next, ← pc]
  have text : v.memory = m := (text_preserved two).trans ((text_preserved one).trans mem)
  have lock : (Op.jcc cc d).lockIllegal = false := rfl
  have result : ((v.cpus i).arch : State).isa.stopped = false ∧
      ((v.cpus i).arch : State).isa.rip = if cc.eval a.isa.flags then k.next + d else k.next := by
    rw [arch]
    simp only [retire, X86.step, alive, lock, Bool.false_eq_true, ite_false, flags, addr]
    split
    · simp only [Cpu.setRipChecked, canon, ite_true]
      exact ⟨alive, trivial⟩
    · exact ⟨alive, rfl⟩
  refine ⟨result.1, ?_⟩
  rw [result.2, text]
  split
  · exact ⟨target, target ▸ bound k.taken (by simp), first⟩
  · exact ⟨through, through ▸ bound k.fall (by simp), second⟩

def Receipt (f : File) (img : Image) (e : Entry) (k : Fork) : Prop :=
  Jump.Receipt f img e k.jump ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f true ∈ img.segments ∧ Within r e [k.taken, k.fall]) ∧
  ∃ g cc d, lift k.jump.code = some g ∧
    decode k.jump.dst.bytes = some (.user ⟨.jcc cc d, k.jump.dst.bytes.length⟩) ∧
    (k.next + d).toNat = k.taken.pc ∧ k.next.toNat = k.fall.pc ∧
    ∀ prior, let m := load img prior
      Bound [k.taken, k.fall] m ∧ Split k g cc m

theorem replay {f : File} {img : Image} {r : Mapping} {e : Entry} {k : Fork}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (sym : e.valid f = true) (pass : inspect f r e k = true) : Receipt f img e k := by
  simp only [inspect, Bool.and_eq_true] at pass
  obtain ⟨⟨ck, own⟩, out⟩ := pass
  unfold check at ck
  obtain ⟨jumpOk, ck⟩ := Bool.and_eq_true_iff.mp ck
  have base : Jump.Receipt f img e k.jump :=
    Jump.replay parsed valid seg sym (Bool.and_eq_true_iff.mpr ⟨jumpOk, own⟩)
  obtain ⟨within, bound⟩ := windows_sound parsed valid seg out
  split at ck <;> try contradiction
  next cc d n dest =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ck
    obtain ⟨⟨⟨⟨⟨⟨rfl, canon⟩, target⟩, _⟩, through⟩, first⟩, second⟩ := ck
    have ⟨_, _, _, g, j, u, lifted, _, _, dec, both⟩ := base
    obtain rfl : u = ⟨.jcc cc d, k.jump.dst.bytes.length⟩ := by
      rw [dest] at dec
      exact (Insn.user.inj (Option.some.inj dec)).symm
    exact ⟨base, ⟨r, valid, seg, within⟩, g, cc, d, lifted, dest, target, through,
      fun prior => ⟨bound prior, execute (both prior).2 (bound prior) canon target through
        first second⟩⟩

theorem batch {f : File} {img : Image} {r : Mapping} {rows : List (Entry × List Fork)}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (ok : rows.all (fun (e, ks) => e.valid f && ks.all (inspect f r e)) = true) :
    ∀ row ∈ rows, ∀ k ∈ row.2, Receipt f img row.1 k := by
  rintro ⟨e, ks⟩ hr k hk
  obtain ⟨sym, all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
  exact replay parsed valid seg sym (List.all_eq_true.mp all k hk)

end Fork

end Solver.EndToEnd.LinkedExit
