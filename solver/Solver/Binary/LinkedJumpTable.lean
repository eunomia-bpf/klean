import Solver.Binary.JumpTable

/-! Replay of a guarded dispatch at ELF link addresses. The instruction
port and the data port are separate. Only an in-range selection needs
the four bytes it reads to agree across the two ports. -/
namespace Solver.Binary.JumpTable
open Solver.Core Solver.Machine.Arch.X86 _root_.X86
open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd

/-- Propose registers, lengths and displacements. Replay compares every
operand and PC against the full chain, including the scale and ADD order. -/
def recognize (pc : Nat) (xs : Control.Body) : Option Dispatch := do
  let g ← lift (layout pc xs)
  let [.user ⟨.bin .cmp width (.reg idx false) (.imm limit), n⟩, .user ⟨.jcc .a j, m⟩,
       .user ⟨.lea .q b ea, l⟩, .user ⟨.movx .sign .q .d r _, k⟩,
       .user ⟨.bin .add .., p⟩, .user ⟨.jmp (.indirect _), q⟩] := g.map Prod.snd | none
  return ⟨width, idx, limit, j, b, ea.disp, r, n, m, l, k, p, q⟩

def word (bs : List UInt8) : Val :=
  bs.foldr (fun b v => (v <<< 8) ||| b.toBitVec.setWidth 64) 0

theorem read_word (m : Mem) (addr n : Nat) :
    word (fetch (LinkedBlock.mirror m) addr n) = m.readN (BitVec.ofNat 64 addr) n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    rw [fetch, show ∀ b bs, word (b :: bs) = (word bs <<< 8) ||| b.toBitVec.setWidth 64
      from fun _ _ => rfl, ih, Mem.readN, BitVec.ofNat_add]
    rfl

abbrev Landing := Nat × List UInt8

def backed (f : File) (r : Mapping) (pc : Nat) (bs : List UInt8) : Bool :=
  decide (r.base ≤ pc ∧ pc + bs.length ≤ r.base + r.len) &&
    f.slice (r.off + (pc-r.base)) bs.length == bs

def landing (f : File) (text : Mapping) (v : Val) (x : Landing) : Bool :=
  canonical v && (v.toNat == x.1) && (decode x.2).isSome && backed f text x.1 x.2

def slot (base : Val) (j : Nat) := base.toNat + j * 4

def relative (base : Val) (bs : List UInt8) := Value.sext .d (word bs) + base

def check (f : File) (text data : Mapping) (pc : Nat) (xs : Control.Body)
    (other : Landing) (cases : List Landing) (d : Dispatch) : Bool :=
  let start := BitVec.ofNat 64 pc
  let base := d.table start
  decide (d.valid ∧ lift (layout pc xs) = some (chain start d.ops)) &&
    backed f text pc xs.flatten && landing f text (d.next start + d.fallback) other &&
    decide (data.write = false ∧ cases.length = d.count ∧
      data.base ≤ base.toNat ∧ slot base d.count ≤ data.base + data.len) &&
    (List.range cases.length).all fun j =>
      let bs := f.slice (data.off + (slot base j - data.base)) 4
      landing f text (relative base bs) (cases[j]?.getD other)

def accept (f : File) (text data : Mapping) (pc : Nat) (xs : Control.Body)
    (other : Landing) (cases : List Landing) : Bool :=
  (recognize pc xs).any (check f text data pc xs other cases)

def Lands (m : PhysicalMemory) (v : Val) (x : Landing) : Prop :=
  canonical v = true ∧ v.toNat = x.1 ∧ fetch m x.1 x.2.length = x.2 ∧ (decode x.2).isSome = true

variable {f : File} {img : Image} {text data : Mapping} {pc : Nat}
  {xs : Control.Body} {other : Landing} {cases : List Landing}
  {m : PhysicalMemory} {d : Dispatch}

private theorem bytes {bs : List UInt8} (good : text.ok f) (seg : text.segment f ∈ img.segments)
    (loaded : Loaded img m) (ok : backed f text pc bs = true) : fetch m pc bs.length = bs := by
  simp only [backed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  exact (fetch_slice good seg loaded ok.1.1 ok.1.2).trans ok.2

private theorem lands {v : Val} {x : Landing} (good : text.ok f)
    (seg : text.segment f ∈ img.segments) (loaded : Loaded img m)
    (ok : landing f text v x = true) : Lands m v x := by
  simp only [landing, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, bytes good seg loaded ok.2, ok.1.2⟩

/-- The operational data memory needs only the selected slot. An out-of-range
index takes the default branch without a data premise. -/
def Agrees (d : Dispatch) (m : PhysicalMemory) (c : Cpu) : Prop :=
  let j := (c.regs.get d.index).toNat
  let addr := slot (d.table c.rip) j
  j < d.count → fetch (LinkedBlock.mirror c.mem) addr 4 = fetch m addr 4

theorem destination {exec : Bool}
    (tx : text.ok f) (code : text.segment f ∈ img.segments)
    (dt : data.ok f) (seg : data.segment f exec ∈ img.segments)
    (loaded : Loaded img m) (ok : check f text data pc xs other cases d = true)
    (c : Cpu) (start : c.rip = BitVec.ofNat 64 pc) (agree : Agrees d m c) :
    Lands m (d.target c) (cases[(c.regs.get d.index).toNat]?.getD other) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, defaultOK⟩, _, len, lo, hi⟩, all⟩ := ok
  rw [Dispatch.target]
  split
  · next h =>
    rw [List.getElem?_eq_none (by omega), start]
    exact lands tx code loaded defaultOK
  next h =>
    let j := (c.regs.get d.index).toNat
    let base := d.table c.rip
    have lt : j < d.count := Nat.lt_of_not_ge h
    have chosen := List.all_eq_true.mp all j (List.mem_range.mpr (by omega))
    rw [← start] at lo hi chosen
    have low : data.base ≤ slot base j := Nat.le_trans lo (Nat.le_add_right ..)
    have high : slot base j + 4 ≤ data.base + data.len := by
      change slot base d.count ≤ _ at hi
      unfold slot at *
      omega
    have chosenBytes := (agree lt).trans (fetch_slice dt seg loaded low high)
    rw [← chosenBytes, relative, read_word] at chosen
    have ea : BitVec.ofNat 64 (slot base j) = base + c.regs.get d.index * 4 := by
      simp [slot, j, BitVec.ofNat_add, BitVec.ofNat_mul]
    rw [ea] at chosen
    exact lands tx code loaded chosen

/-- The data premise is realizable. Overlaying the selected four bytes
suffices and leaves the register file unconstrained. -/
theorem populate (d : Dispatch) (c : Cpu) (m : PhysicalMemory)
    (bound : slot (d.table c.rip) d.count ≤ 2^64) :
    ∃ mem, Agrees d m {c with mem := mem} := by
  let addr := slot (d.table c.rip) (c.regs.get d.index).toNat
  let bs := fetch m addr 4
  have len : bs.length = 4 := rfl
  refine ⟨LinkedBlock.overlay c.mem addr (bs.map UInt8.toBitVec), ?_⟩
  intro lt
  change (c.regs.get d.index).toNat < d.count at lt
  have installed := Control.installed c.mem addr [bs] (by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, len]
    unfold addr slot at *
    omega)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at installed
  exact (show fetch _ addr bs.length = bs from installed ⟨addr, bs⟩ (by simp [layout]))

def Linked (f : File) (pc : Nat) (xs : Control.Body) (other : Landing)
    (cases : List Landing) : Prop :=
  ∃ img text data exec d, parse f.bytes false = some img ∧
    text.segment f ∈ img.segments ∧ data.segment f exec ∈ img.segments ∧
    recognize pc xs = some d ∧ check f text data pc xs other cases d = true ∧
    d.count = cases.length ∧ lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) d.ops) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)) (i : CpuId),
      let c := ((s.cpus i).arch : State).isa
      s.memory = load img before → c.rip.toNat = pc → c.stopped = false → d.fits c →
      Agrees d s.memory c →
      ∃ t, Steps (machine p (fromBytes (layout pc xs))) s (List.replicate (d.cost c) .tau) t ∧
        let out := ((t.cpus i).arch : State).isa
        out.stopped = false ∧ out.mem = c.mem ∧
        Lands t.memory out.rip (cases[(c.regs.get d.index).toNat]?.getD other)

theorem linked {exec : Bool} (parsed : parse f.bytes false = some img)
    (tx : text.ok f) (code : text.segment f ∈ img.segments)
    (dt : data.ok f) (seg : data.segment f exec ∈ img.segments)
    (ok : accept f text data pc xs other cases = true) : Linked f pc xs other cases := by
  cases recEq : recognize pc xs with
  | none => simp [accept, recEq] at ok
  | some d =>
    simp only [accept, recEq, Option.any] at ok
    have facts := ok
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at facts
    obtain ⟨⟨⟨⟨⟨valid, lifted⟩, raw⟩, _⟩, _, len, _⟩, _⟩ := facts
    refine ⟨img, text, data, exec, d, parsed, code, seg, recEq, ok, len.symm, lifted, ?_⟩
    intro before p s i c init pcEq live fits agree
    have loaded : Loaded img s.memory := init.symm ▸ load_loaded (parse_check parsed) before
    have start : c.rip = BitVec.ofNat 64 pc := by rw [← pcEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have dest := destination tx code dt seg loaded ok c start agree
    obtain ⟨z, path, rip, alive, same⟩ := d.execute i (s.cpus i).arch valid fits live dest.1
    have bound := Control.bound_chunks (xs := xs) (bytes tx code loaded raw)
    rw [← start] at lifted
    obtain ⟨t, steps, last⟩ := path.steps lifted s bound rfl
    have unchanged : t.memory = s.memory :=
      Steps.invariant_induction (Inv := fun u => u.memory = s.memory)
        (fun _ _ _ h step => (text_preserved step).trans h) steps rfl
    refine ⟨t, steps, ?_⟩
    simp only [last, unchanged, rip]
    exact ⟨alive, same, dest⟩

end Solver.Binary.JumpTable
