import Solver.Certificate.CounterTransfer
import Solver.Certificate.LinkedArray
import Solver.Isa.AsmDischarge

/-! Validate a GS-relative acquire/release pair at a named ELF entry.
A nonzero incoming word rules out the out-of-line zero case. Headroom
makes the transient value a natural-number ownership increment. -/
namespace Solver.EndToEnd.LinkedCounter
open Solver.Core Solver.Binary Solver.Machine.Arch.X86 _root_.X86
open Solver.Certificate.CounterTransfer Solver.Certificate.LinkedArray
open Klean.Isa.IsaDischarge Klean.Flow

def operandAt (d : Val) : Operand := .mem { seg := some .gs, ripRel := true, disp := d }

def update (k : UnKind) (d : Val) : Instr := ⟨.un k .q (operandAt d), 8⟩

def ops (inc dec jump : Val) : List Insn :=
  [.user ⟨.endbr64, 4⟩, .user (update .inc inc), .user (update .dec dec),
   .user ⟨.jcc .e jump, 2⟩, .user ⟨.ret, 1⟩]

def word (addr : Val) (c : Cpu) := c.readMem .q addr

def change (k : Rmw) (addr : Val) (c : Cpu) := (k.effect .q addr c).advance 8

theorem inc_step (c : Cpu) (live : c.stopped = false) (d : Val) :
    X86.step (update .inc d) c = change .inc (c.gsBase + (c.rip + 8 + d)) c := by
  simp [update, operandAt, X86.step, live, change, Rmw.effect, Cpu.readOperand,
    Cpu.writeOperand, Ea.addr, Ea.offset]
  <;> rfl

theorem dec_step (c : Cpu) (live : c.stopped = false) (d : Val) :
    X86.step (update .dec d) c = change .dec (c.gsBase + (c.rip + 8 + d)) c := by
  simp [update, operandAt, X86.step, live, change, Rmw.effect, Cpu.readOperand,
    Cpu.writeOperand, Ea.addr, Ea.offset]
  <;> rfl

theorem read_inc (a : Val) (c : Cpu) : word a (change .inc a c) = word a c + 1 := by
  change (c.mem.writeSize .q a (Flags.addResult .q (word a c) 1)).readSize .q a = _
  rw [readBack, Flags.addResult, Value.trunc_q]

theorem read_dec (a : Val) (c : Cpu) : word a (change .dec a c) = word a c - 1 := by
  change (c.mem.writeSize .q a (Flags.subResult .q (word a c) 1)).readSize .q a = _
  rw [readBack, Flags.subResult, Value.trunc_q]

abbrev Arch := Solver.Machine.Arch.X86.State

def landing (c : Cpu) := c.advance 4
def high (a : Val) (c : Cpu) := change .inc a (landing c)
def low (a : Val) (c : Cpu) := change .dec a (high a c)
def result (a : Val) (c : Cpu) := X86.step ⟨.ret, 1⟩ ((low a c).advance 2)

theorem values (a : Val) (c : Cpu) :
    word a (high a c) = word a c + 1 ∧ word a (low a c) = word a c := by
  have h : word a (high a c) = word a c + 1 := read_inc a (landing c)
  exact ⟨h, by rw [low, read_dec, h, BitVec.add_sub_cancel]⟩

theorem nonzero (a : Val) (c : Cpu) (nz : word a c ≠ 0) :
    (low a c).flags.zf = false := by
  change Value.isZero .q (Flags.subResult .q (word a (high a c)) 1) = false
  rw [Flags.subResult, Value.trunc_q, (values a c).1, BitVec.add_sub_cancel]
  simp [Value.isZero]
  exact nz

theorem return_word (a : Val) (c : Cpu) (live : c.stopped = false) :
    word a (result a c) = word a c := by
  have keep (u : Cpu) (h : u.stopped = false) :
      (X86.step ⟨.ret, 1⟩ u).mem = u.mem := by
    simp [X86.step, h]
    split
    · rfl
    · simp [Cpu.halt, show u.ms = none by simpa [Cpu.stopped] using h]
  change (X86.step ⟨.ret, 1⟩ ((low a c).advance 2)).mem.readSize .q a = _
  rw [keep _ (show ((low a c).advance 2).stopped = false from live)]
  exact (values a c).2

def graph (pc inc dec jump : Val) := chain pc (ops inc dec jump)

def fall (a : Val) (c : Cpu) := (low a c).advance 2

/-- Preserve the interior cut after INC and both SSA block boundaries. -/
theorem path (i : CpuId) (s : Arch) (slot inc dec jump : Val)
    (live : s.isa.stopped = false)
    (a1 : s.isa.rip + 4 + 8 + inc = slot)
    (a2 : s.isa.rip + 4 + 8 + 8 + dec = slot)
    (nz : word (s.isa.gsBase + slot) s.isa ≠ 0) :
    let a := s.isa.gsBase + slot
    let g := graph s.isa.rip inc dec jump
    let h := retire s (high a s.isa)
    let u := retire s (fall a s.isa)
    Path g i s [.tau, .tau] h ∧ Path g i h [.tau, .tau] u ∧
      Path g i u [.tau] (retire s (result a s.isa)) := by
  intro a g h u
  let b := retire s (landing s.isa)
  let d := retire s (low a s.isa)
  refine ⟨.next (op := .user ⟨.endbr64, 4⟩) (b := b) (.head _)
    ⟨live, by simp⟩ ?_ (.next (op := .user (update .inc inc)) (.tail _ (.head _))
      ⟨live, by simp⟩ ?_ (.done _)), ?_, ?_⟩
  · simp [effect, X86.step, live, b, landing, Cpu.advance]
    rfl
  · change (Label.tau, retire b (X86.step (update .inc inc) (landing s.isa))) = _
    rw [inc_step (landing s.isa) live, show (landing s.isa).rip + 8 + inc = slot from a1]
    rfl
  · refine .next (op := .user (update .dec dec)) (b := d) (.tail _ (.tail _ (.head _)))
      ⟨live, by simp⟩ ?_ (.next (op := .user ⟨.jcc .e jump, 2⟩)
        (.tail _ (.tail _ (.tail _ (.head _)))) ⟨live, by simp⟩ ?_ (.done _))
    · change (Label.tau, retire h (X86.step (update .dec dec) (high a s.isa))) = _
      rw [dec_step (high a s.isa) live, show (high a s.isa).rip + 8 + dec = slot from a2]
      rfl
    · have l : d.isa.stopped = false := live
      have z : d.isa.flags.zf = false := nonzero a _ nz
      simp [effect, X86.step, l, Cc.eval, z, u, fall, Cpu.advance]
      rfl
  · exact .next (op := .user ⟨.ret, 1⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ⟨live, by simp⟩ rfl (.done _)

theorem unique {g : Graph} (nd : (g.map Prod.fst).Nodup)
    {pc : Nat} {x y : Insn} (a : (pc, x) ∈ g) (b : (pc, y) ∈ g) : x = y := by
  induction g with
  | nil => contradiction
  | cons h t ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl | ha <;> rcases List.mem_cons.mp b with eq | hb
    · exact (Prod.mk.inj eq).2.symm
    · exact (nd.1 (List.mem_map.mpr ⟨_, hb, rfl⟩)).elim
    · subst h
      exact (nd.1 (List.mem_map.mpr ⟨_, ha, rfl⟩)).elim
    · exact ih nd.2 ha hb

/-- Arbitrary paths of equal length on this CPU cannot choose a different
outcome. The check rejects conflicting instruction boundaries. -/
theorem deterministic {g : Graph} {i : CpuId} {s t u : Arch} {tr tr' : Trace}
    (nd : (g.map Prod.fst).Nodup) (left : Path g i s tr t)
    (right : Path g i s tr' u) (same : tr.length = tr'.length) : t = u := by
  induction left generalizing u tr' with
  | done => cases right <;> simp_all
  | next hit _ eq _ ih =>
    cases right with
    | done => simp at same
    | next hit' _ eq' tail =>
      rw [unique nd hit hit', eq'] at eq
      cases eq
      exact ih tail (Nat.succ.inj same)

/-- A popped stack or a halted RET ends this invocation even if the
return address happens to equal an instruction address in the body. -/
def location (entry dst : Nat) (c x : Cpu) : Option Nat :=
  if x.stopped || x.regs.get .rsp != c.regs.get .rsp then none
  else if x.rip = c.rip then some entry else some dst

theorem returned (entry dst : Nat) (a : Val) (c : Cpu) (live : c.stopped = false) :
    location entry dst c (result a c) = none := by
  change location _ _ c (X86.step ⟨.ret, 1⟩ (fall a c)) = _
  have l : (fall a c).stopped = false := live
  have sp : (fall a c).regs.get .rsp = c.regs.get .rsp := rfl
  simp [X86.step, l]
  split
  · simp [location, Cpu.setReg, Value.writeView, sp]
  · simp [location, Cpu.halt, show (fall a c).ms = none by simpa [Cpu.stopped] using l,
      Cpu.stopped]

variable {p : Platform} {xs : Control.Body} {pc : Val}

theorem bound_after {s t : MachineState (platform p)} {tr : Trace}
    (bound : Bound (Binary.layout pc.toNat xs) s.memory)
    (run : Steps (machine p (fromBytes (Binary.layout pc.toNat xs))) s tr t) :
    Bound (Binary.layout pc.toNat xs) t.memory :=
  run.invariant_induction (Inv := fun x => Bound (Binary.layout pc.toNat xs) x.memory)
    (fun _ _ _ h step => by rw [text_preserved step]; exact h) bound

open Solver.Machine.Image Solver.Binary.Artifact

def Closed (img : Image) (pc slot : Val) (xs : Control.Body)
    (cfg : Cfg) (dst : Nat) (key : String) : Prop :=
  ∀ {p : Platform} (s : MachineState (platform p)) (i : CpuId) (x : Arch),
    (s.cpus i).arch = x → Solver.Machine.Image.Loaded img s.memory →
    x.isa.rip = pc → x.isa.stopped = false →
    let a := x.isa.gsBase + slot
    let v := word a x.isa
    v ≠ 0 → v.toNat + 1 < 2^64 →
    let M := machine p (fromBytes (Binary.layout pc.toNat xs))
    ∃ h u t, Steps M s [.tau, .tau] h ∧ Steps M h [.tau, .tau] u ∧ Steps M u [.tau] t ∧
      (∀ g, lift (Binary.layout pc.toNat xs) = some g → ∀ tr z, Path g i x tr z →
        (tr.length = 2 → z = (h.cpus i).arch) ∧ (tr.length = 4 → z = (u.cpus i).arch) ∧
        (tr.length = 5 → z = (t.cpus i).arch)) ∧
      Transfer cfg key i s h u t (fun y => location cfg.entry dst x.isa (y.cpus i).arch.isa)
        (fun y => (word a (y.cpus i).arch.isa).toNat) ∧
      ∀ frame held, v.toNat = frame + held →
        Solver.Resource.Shared.Adequate (invocation s h u t) s
          (readout cfg.entry (fun y => location cfg.entry dst x.isa (y.cpus i).arch.isa)
            (fun y => (word a (y.cpus i).arch.isa).toNat) v.toNat) frame
          ⟨0, pairFn, pairBlock, held⟩

theorem closed {img : Image} {slot : Val} {cfg : Cfg} {dst : Nat} {key : String} {inv : Inv}
    (inc dec jump : Val)
    (decoded : lift (Binary.layout pc.toNat xs) = some (graph pc inc dec jump))
    (nd : ((graph pc inc dec jump).map Prod.fst).Nodup)
    (incAddr : pc + 4 + 8 + inc = slot) (decAddr : pc + 4 + 8 + 8 + dec = slot)
    (checked : checkInvE cfg inv [] [] = true) (ok : accepts cfg dst key = true)
    (fetch : ∀ m, Solver.Machine.Image.Loaded img m → Bound (Binary.layout pc.toNat xs) m) :
    Closed img pc slot xs cfg dst key := by
  intro p s i x cpu loaded rip live a v nz room M
  have bound := fetch _ loaded
  have run := path i x slot inc dec jump live (by rw [rip]; exact incAddr)
    (by rw [rip]; exact decAddr) nz
  rw [rip] at run
  obtain ⟨first, second, last⟩ := run
  obtain ⟨h, sh, peak⟩ := first.steps decoded s bound cpu
  obtain ⟨u, hu, branch⟩ := second.steps decoded h (bound_after bound sh) peak
  obtain ⟨t, ut, after⟩ := last.steps decoded u (bound_after (bound_after bound sh) hu) branch
  refine ⟨h, u, t, sh, hu, ut, ?_, ?_⟩
  · intro g lifted tr z other
    rw [decoded] at lifted
    cases lifted
    rw [peak, branch, after]
    exact ⟨deterministic nd other first, deterministic nd other (first.append second),
      deterministic nd other ((first.append second).append last)⟩
  have ne : dst ≠ cfg.entry := by
    intro same
    simp only [accepts, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, acts⟩, ret⟩, _⟩, _⟩, _⟩, _⟩ := ok
    rw [same, acts] at ret
    simp at ret
  have moved (b : Cpu) (ok : b.stopped = false) (sp : b.regs.get .rsp = x.isa.regs.get .rsp)
      (diff : b.rip ≠ x.isa.rip) : location cfg.entry dst x.isa b = some dst := by
    simp [location, ok, sp, diff]
  have atEntry : location cfg.entry dst x.isa (s.cpus i).arch.isa = some cfg.entry := by
    simp [cpu, location, live]
  have atPeak : location cfg.entry dst x.isa (h.cpus i).arch.isa = some dst := by
    rw [peak]
    refine moved (high a x.isa) live rfl ?_
    change x.isa.rip + 4 + 8 ≠ x.isa.rip
    rw [BitVec.add_assoc]
    simp
  have atBranch : location cfg.entry dst x.isa (u.cpus i).arch.isa = some dst := by
    rw [branch]
    refine moved (fall a x.isa) live rfl ?_
    change x.isa.rip + 4 + 8 + 8 + 2 ≠ x.isa.rip
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    simp
  have atExit : location cfg.entry dst x.isa (t.cpus i).arch.isa = none := by
    rw [after]; exact returned _ _ _ _ live
  have up : (word a (h.cpus i).arch.isa).toNat = (word a (s.cpus i).arch.isa).toNat + 1 := by
    rw [peak, cpu]
    change (word a (high a x.isa)).toNat = v.toNat + 1
    rw [(values a x.isa).1, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  have down : (word a (u.cpus i).arch.isa).toNat = (word a (s.cpus i).arch.isa).toNat := by
    rw [branch, cpu]
    exact congrArg BitVec.toNat (values a x.isa).2
  have kept : (word a (t.cpus i).arch.isa).toNat = (word a (u.cpus i).arch.isa).toNat := by
    rw [after, branch]
    exact congrArg BitVec.toNat ((return_word a x.isa live).trans (values a x.isa).2.symm)
  have entryWord : (word a (s.cpus i).arch.isa).toNat = v.toNat := by rw [cpu]
  refine ⟨transfer checked ok atEntry atBranch atExit up down kept, fun frame held split => ?_⟩
  rw [← entryWord] at split ⊢
  exact Solver.Certificate.CounterTransfer.adequate ne atEntry atPeak atBranch atExit
    up down kept split

/-- Both named symbols, the executable mapping and the Flow certificate
belong to the same receipt. Only the entry prefix through RET is executed. -/
def Receipt (f : File) (fn obj : Symbol) (xs : Control.Body) (cfg : Cfg)
    (dst : Nat) (key : String) : Prop :=
  fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8 ∧
  xs.flatten.length ≤ fn.size ∧ accepts cfg dst key = true ∧
  ∃ img, parse f.bytes false = some img ∧
    Closed img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs cfg dst key

theorem replay {f : File} {img : Image} {r : Mapping} {fn obj : Symbol}
    {cfg : Cfg} {dst : Nat} {key : String}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (mem : r.segment f ∈ img.segments)
    (sym : fn.matches f true = true ∧ obj.matches f false = true ∧ obj.size = 8)
    (extent : r.base ≤ fn.addr ∧ fn.addr + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (fn.addr-r.base)) xs.flatten.length = xs.flatten)
    (size : xs.flatten.length ≤ fn.size ∧ fn.addr < 2^64)
    (ok : accepts cfg dst key = true)
    (proof : (∀ m, Loaded img m → Bound (Binary.layout (BitVec.ofNat 64 fn.addr).toNat xs) m) →
      Closed img (BitVec.ofNat 64 fn.addr) (BitVec.ofNat 64 obj.addr) xs cfg dst key) :
    Receipt f fn obj xs cfg dst key := by
  refine ⟨sym.1, sym.2.1, sym.2.2, size.1, ok, img, parsed, proof ?_⟩
  intro m loaded
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt size.2]
  exact Control.bound_chunks ((fetch_slice valid mem loaded extent.1 extent.2).trans raw)

end Solver.EndToEnd.LinkedCounter
