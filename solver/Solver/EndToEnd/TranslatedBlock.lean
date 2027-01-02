import Solver.Certificate.LinkedBlock
import Solver.Machine.MMU
import Solver.Machine.PageWalk
import Solver.Binary.Artifact
import Solver.Machine.Relocation
import Solver.Certificate.LinkedPort

/-! Instruction fetch through a byte-granular translation cache. The data and
stack operands still use the ISA's total virtual store. On a failed fetch,
bad decode or unexpected store the concrete relation permits any successor. -/
namespace Solver.EndToEnd.TranslatedBlock
open Solver.Core Solver.Machine Solver.Isa.Jit X86
open LinkedBlock (Block State cpu code platform)

def readText (pt : PageTable) (m : PhysicalMemory) (cache : Tlb) (pc : Nat) :
    Nat → Option (Bytes × Tlb)
  | 0 => some ([], cache)
  | n + 1 => do
    let (some pa, next) := MMU.translate pt cache ⟨pc.toUInt64⟩ | none
    let (rest, last) ← readText pt m next (pc+1) n
    return ((m pa).toBitVec :: rest, last)

variable {pt : PageTable} {m : PhysicalMemory} {cache last : Tlb} {pc pa : Nat}

theorem split_read (x y : Bytes)
    (h : readText pt m cache pc (x ++ y).length = some (x ++ y, last)) :
    ∃ next, readText pt m cache pc x.length = some (x, next) ∧
      readText pt m next (pc+x.length) y.length = some (y, last) := by
  induction x generalizing pc cache with
  | nil => exact ⟨cache, rfl, h⟩
  | cons b xs ih =>
    simp only [List.cons_append, List.length_cons, readText] at h ⊢
    cases eq : MMU.translate pt cache ⟨pc.toUInt64⟩ with
    | mk opt c =>
      rw [eq] at h
      cases opt with
      | none => contradiction
      | some addr =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨bs, t⟩, got, e⟩ := h
        cases e
        obtain ⟨mid, front, back⟩ := ih got
        exact ⟨mid, by simp [front], by rw [show pc + (xs.length + 1) = pc+1+xs.length by omega]; exact back⟩

/-- Use effective translations. A stale hit is observable even after a page
table edit, and a missing translation cannot supply a byte. -/
def Maps (pt : PageTable) (cache : Tlb) (pc pa n : Nat) : Prop :=
  ∀ j < n, (MMU.translate pt cache ⟨(pc+j).toUInt64⟩).1 = some (pa+j).toUInt64

theorem fill_stable (pt : PageTable) (cache : Tlb) (v w : CpuVA) :
    (MMU.translate pt (MMU.translate pt cache v).2 w).1 = (MMU.translate pt cache w).1 := by
  cases h : cache v with
  | some p => simp [MMU.translate, h]
  | none =>
    by_cases e : w = v
    · subst w; cases g : MMU.walk pt v <;> simp [MMU.translate, h, g]
    · cases g : cache w <;> simp [MMU.translate, h, e, g]

/-- A successful fetch changes exactly the requested cache window to the
effective translations. A warm hit takes precedence over a later walk. -/
theorem read_cache {n : Nat} {bs : Bytes} (fit : pc+n ≤ 2^64)
    (got : readText pt m cache pc n = some (bs, last)) (v : CpuVA) :
    last v = if pc ≤ v.addr.toNat ∧ v.addr.toNat < pc+n then
      (MMU.translate pt cache v).1 else cache v := by
  induction n generalizing cache pc bs with
  | zero =>
    simp [readText] at got
    rw [← got.2, ite_eq_right (by omega)]
  | succ n ih =>
    let w : CpuVA := ⟨pc.toUInt64⟩
    have addr : w.addr.toNat = pc := by
      simp [w, Nat.mod_eq_of_lt (show pc < 2^64 by omega)]
    rw [readText] at got
    cases h : MMU.translate pt cache w with
    | mk opt next =>
      rw [show MMU.translate pt cache ⟨pc.toUInt64⟩ = _ from h] at got
      cases opt with
      | none => contradiction
      | some a =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at got
        obtain ⟨⟨_, t⟩, tail, eq⟩ := got
        cases eq
        rw [ih (by omega) tail]
        have stable := fill_stable pt cache w v
        rw [h] at stable
        rw [show (MMU.translate pt next v).1 = _ from stable]
        by_cases e : v = w
        · subst v
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          cases hit : cache w <;> simp [MMU.translate, hit] at h ⊢ <;> simp [← h.2, hit]
        · have diff : v.addr.toNat ≠ pc := by
            intro same
            apply e
            have eq := UInt64.toNat_inj.mp (same.trans addr.symm)
            exact congrArg CpuVA.mk eq
          have unchanged : next v = cache v := by
            cases hit : cache w <;> simp [MMU.translate, hit] at h <;> simp [← h.2, e]
          rw [unchanged]
          split <;> split <;> first | rfl | omega

theorem read_mapped (m : PhysicalMemory) {n : Nat} (h : Maps pt cache pc pa n) :
    ∃ t, readText pt m cache pc n = some ((Image.fetch m pa n).map UInt8.toBitVec, t) := by
  induction n generalizing cache pc pa with
  | zero => exact ⟨cache, rfl⟩
  | succ n ih =>
    have head := h 0 (by omega)
    let v : CpuVA := ⟨pc.toUInt64⟩
    have first : MMU.translate pt cache v = (some pa.toUInt64, (MMU.translate pt cache v).2) :=
      Prod.ext head rfl
    have next : Maps pt (MMU.translate pt cache v).2 (pc+1) (pa+1) n := by
      intro i hi
      rw [fill_stable, show pc+1+i = pc+(i+1) by omega, show pa+1+i = pa+(i+1) by omega]
      exact h (i+1) (by omega)
    obtain ⟨t, tail⟩ := ih next
    refine ⟨t, ?_⟩
    rw [readText, first]
    simp [tail, Image.fetch]

/-- A concrete cold start for every nonwrapping virtual window. -/
def mapping (pc pa n : Nat) : PageTable := fun v =>
  if pc ≤ v.addr.toNat ∧ v.addr.toNat < pc + n then some (pa + (v.addr.toNat - pc)).toUInt64
  else none

theorem cold {n : Nat} (bound : pc+n ≤ 2^64) :
    Maps (mapping pc pa n) (fun _ => none) pc pa n := by
  intro i hi
  have h : (pc+i).toUInt64.toNat = pc+i := by
    simp [Nat.mod_eq_of_lt (show pc+i < 2^64 by omega)]
  simp only [MMU.translate, MMU.walk, mapping, h]
  simp [hi]

variable {p : Platform} {i : CpuId}

def tlb (s : State p) (i : CpuId) : Tlb := fun v => (s.cpus i).tlb v.addr

def put (s : State p) (i : CpuId) (c : Cpu) (xs : Block) (t : Tlb) : State p :=
  replaceCpu s i { s.cpus i with
    arch := Arch.X86.retire (s.cpus i).arch c
    control := xs, tlb := fun a => t ⟨a⟩ }

@[simp] theorem cpu_put (s : State p) (i : CpuId) (c : Cpu) (xs : Block) (t : Tlb) :
    cpu (put s i c xs t) i = c := by simp [cpu, put, replaceCpu, Arch.X86.retire]

@[simp] theorem code_put (s : State p) (i : CpuId) (c : Cpu) (xs : Block) (t : Tlb) :
    code (put s i c xs t) i = xs := by simp [code, put, replaceCpu]

@[simp] theorem tlb_put (s : State p) (i : CpuId) (c : Cpu) (xs : Block) (t : Tlb) :
    tlb (put s i c xs t) i = t := by funext v; simp [tlb, put, replaceCpu]

def machine (p : Platform) (pt : PageTable) (i : CpuId) : MachineSemantics (platform p) where
  step s l t := l = .tau ∧ match code s i with
    | [] => False
    | x :: xs =>
      let c := cpu s i
      match readText pt s.memory (tlb s i) c.rip.toNat x.length with
      | none => True
      | some (bs, next) =>
        match LinkedBlock.decode bs with
        | none => True
        | some a =>
          let after := a.run x.length c
          after.mem = c.mem → t = put s i after xs next

def Ready (pt : PageTable) (s : State p) (i : CpuId) : Prop :=
  let c := cpu s i
  let xs := code s i
  LinkedBlock.check xs = true ∧ (xs ≠ [] → c.stopped = false ∧
    c.rip.toNat + xs.flatten.length ≤ 2^64 ∧
    ∃ t, readText pt s.memory (tlb s i) c.rip.toNat xs.flatten.length = some (xs.flatten, t))

theorem advance {s : State p} (ok : Ready pt s i) (more : code s i ≠ []) :
    ∃ t, (∀ l u, (machine p pt i).step s l u ↔ l = .tau ∧ u = t) ∧
      Ready pt t i ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
      code t i = (code s i).tail ∧
      (∀ x xs, code s i = x :: xs →
        readText pt s.memory (tlb s i) (cpu s i).rip.toNat x.length = some (x, tlb t i) ∧
        (xs ≠ [] → (cpu t i).rip.toNat = (cpu s i).rip.toNat + x.length)) ∧
      ∀ g : State p, cpu g i = cpu s i → code g i = code s i →
        ∃ u, (LinkedBlock.machine p i false).step g .tau u ∧
          cpu u i = cpu t i ∧ code u i = code t i := by
  obtain ⟨ck, ready⟩ := ok
  obtain ⟨live, bound, last, got⟩ := ready more
  cases h : code s i with
  | nil => contradiction
  | cons x xs =>
    rw [h] at ck
    obtain ⟨a, d, tail, mem, linear⟩ := LinkedBlock.checked_head ck live
    rw [h, List.flatten_cons] at got bound
    obtain ⟨mid, front, back⟩ := split_read x xs.flatten got
    have fall (ne : xs ≠ []) : (a.run x.length (cpu s i)).stopped = false ∧
        (a.run x.length (cpu s i)).rip.toNat = (cpu s i).rip.toNat + x.length := by
      obtain ⟨rip, active⟩ := linear ne
      rw [List.length_append] at bound
      have pos : 0 < xs.flatten.length := by
        cases xs with
        | nil => contradiction
        | cons y ys =>
          cases y with
          | nil => simp [LinkedBlock.check, LinkedBlock.decode, LinkedBlock.decodeWith] at tail
          | cons b bs => simp
      have pcEq : (a.run x.length (cpu s i)).rip.toNat = (cpu s i).rip.toNat + x.length := by
        rw [rip, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show x.length < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
      exact ⟨active, pcEq⟩
    refine ⟨put s i (a.run x.length (cpu s i)) xs mid, ?_, ?_, ?_, rfl, by simp, ?_, ?_⟩
    · simp [machine, h, front, d, mem]
    · simp only [Ready, code_put, cpu_put, tlb_put]
      refine ⟨tail, fun ne => ?_⟩
      obtain ⟨active, pcEq⟩ := fall ne
      rw [List.length_append] at bound
      rw [pcEq]
      exact ⟨active, by omega, last, back⟩
    · rw [cpu_put, mem]
    · intro y ys eq
      cases eq
      rw [tlb_put, cpu_put]
      exact ⟨front, fun ne => (fall ne).2⟩
    · intro g same left
      refine ⟨LinkedBlock.install g i (a.run x.length (cpu s i)) xs, ?_, by simp, by simp⟩
      simp [LinkedBlock.machine, left, same, d]

def simulation (p : Platform) (pt : PageTable) (i : CpuId) :
    ForwardSim (machine p pt i) (LinkedBlock.machine p i false) some where
  rel s g := Ready pt s i ∧ cpu g i = cpu s i ∧ code g i = code s i
  sim := by
    rintro s l t g ⟨ok, same, left⟩ step
    have ne : code s i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨_, det, next, _, _, _, _, graph⟩ := advance ok ne
    obtain ⟨rfl, rfl⟩ := (det l t).mp step
    obtain ⟨u, run, eq, rest⟩ := graph g same left
    exact ⟨u, Steps.single run, next, eq, rest⟩

def contract (p : Platform) (pt : PageTable) (i : CpuId) : Contract (platform p) where
  pre s := Ready pt s i
  post s := Ready pt s i
  rely _ _ := True
  guarantee s t := (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory
  traceSafe _ := True

theorem verified {s : State p} (ok : Ready pt s i) :
    ContractSatisfied (machine p pt i) s (contract p pt i) := by
  refine Solver.Binary.checked_execution ok (fun _ h => h) (fun _ => trivial) ?_
  intro u l t good step
  have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
  obtain ⟨_, det, next, mem, ram, _⟩ := advance good ne
  obtain ⟨_, rfl⟩ := (det l t).mp step
  exact ⟨next, mem, ram⟩

theorem complete {s : State p} (ok : Ready pt s i) :
    ∃ t, Steps (machine p pt i) s (List.replicate (code s i).length .tau) t ∧ code t i = [] := by
  apply LinkedBlock.complete_of_tail (inv := fun u => Ready pt u i) ok
  intro u good ne
  obtain ⟨t, det, next, _, _, eq, _⟩ := advance good ne
  exact ⟨t, (det _ _).mpr ⟨rfl, rfl⟩, next, eq⟩

def start (s : State p) (i : CpuId) (pc : Nat) (xs : Block) (cache : Tlb)
    (m : PhysicalMemory) : State p :=
  put { s with memory := m } i (cpu (LinkedBlock.entry s i pc xs) i) xs cache

/-- The cache after any path is the cache obtained by reading just the
retired instruction bytes. In particular the final transfer need not
leave RIP at the end of the window. -/
theorem prefix_read {s t : State p} {tr : Trace} (ok : Ready pt s i)
    (path : Steps (machine p pt i) s tr t) :
    let front := ((code s i).take tr.length).flatten
    tr.length ≤ (code s i).length ∧ code t i = (code s i).drop tr.length ∧
      Ready pt t i ∧
      readText pt s.memory (tlb s i) (cpu s i).rip.toNat front.length =
        some (front, tlb t i) := by
  induction path with
  | refl => exact ⟨Nat.zero_le _, rfl, ok, rfl⟩
  | @step s u t l tr step _ ih =>
    have more : code s i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨_, det, next, _, ram, left, fetch, _⟩ := advance ok more
    obtain ⟨_, rfl⟩ := (det l u).mp step
    obtain ⟨count, rest, ready, read⟩ := ih next
    obtain ⟨x, xs, eq⟩ := List.exists_cons_of_ne_nil more
    rw [eq, List.tail_cons] at left
    rw [left] at count rest read
    simp only [eq, List.length_cons, List.take_succ_cons, List.flatten_cons, List.drop_succ_cons]
    refine ⟨Nat.succ_le_succ count, rest, ready, ?_⟩
    obtain ⟨first, rip⟩ := fetch x xs eq
    by_cases empty : xs = []
    · rw [empty] at read ⊢
      simp [readText] at read
      simpa [read] using first
    rw [ram, rip empty] at read
    obtain ⟨_, _, last, all⟩ := ok.2 more
    rw [eq, ← List.take_append_drop tr.length xs, List.flatten_cons,
        List.flatten_append, ← List.append_assoc] at all
    obtain ⟨mid, front, _⟩ := split_read _ _ all
    obtain ⟨after, head, tail⟩ := split_read _ _ front
    rw [first] at head
    cases head
    rw [read] at tail
    cases tail
    exact front

/-- Exact instruction count, progress and cache footprint at every prefix.
Unfetched addresses retain their initial entries, even inside the symbol. -/
def Prefixes (pt : PageTable) (init : State p) (i : CpuId) (pc pa : Nat) (xs : Block) : Prop :=
  ∀ tr t, Steps (machine p pt i) init tr t →
    let n := (xs.take tr.length).flatten.length
    tr.length ≤ xs.length ∧ code t i = xs.drop tr.length ∧
    ((∃ l u, (machine p pt i).step t l u) ↔ tr.length < xs.length) ∧
    ∀ v : CpuVA, tlb t i v = if pc ≤ v.addr.toNat ∧ v.addr.toNat < pc+n then
      some (pa + (v.addr.toNat-pc)).toUInt64 else tlb init i v

theorem prefixes {s : State p} {xs : Block} (ok : Ready pt s i)
    (left : code s i = xs) (rip : (cpu s i).rip.toNat = pc)
    (fit : pc + xs.flatten.length ≤ 2^64) (maps : Maps pt (tlb s i) pc pa xs.flatten.length) :
    Prefixes pt s i pc pa xs := by
  intro tr t path n
  obtain ⟨count, rest, ready, read⟩ := prefix_read ok path
  rw [left] at count rest read
  rw [rip] at read
  refine ⟨count, rest, ?_, ?_⟩
  · have len : (code t i).length = xs.length - tr.length := by rw [rest, List.length_drop]
    constructor
    · rintro ⟨l, u, step⟩
      have ne : code t i ≠ [] := fun h => by simp [machine, h] at step
      have := List.length_pos_iff.mpr ne
      omega
    · intro short
      obtain ⟨u, det, _⟩ := advance ready (List.length_pos_iff.mp (by omega))
      exact ⟨.tau, u, (det _ _).mpr ⟨rfl, rfl⟩⟩
  · have le : n ≤ xs.flatten.length := by
      have eq := congrArg (fun ys : Block => ys.flatten.length) (List.take_append_drop tr.length xs)
      simp only [List.flatten_append, List.length_append] at eq
      exact Nat.le.intro eq
    intro v
    rw [read_cache (Nat.le_trans (Nat.add_le_add_left le pc) fit) read]
    split
    · rename_i inside
      have hit := maps (v.addr.toNat-pc) (by omega)
      rw [Nat.add_sub_of_le inside.1] at hit
      simpa using hit
    · rfl

def Runs (pc pa : Nat) (xs : Block) (m : PhysicalMemory) : Prop :=
  ∀ (pt : PageTable) (cache : Tlb), Maps pt cache pc pa xs.flatten.length →
    ∀ (p : Platform) (s : State p) (i : CpuId),
      let init := start s i pc xs cache m
      let trace := List.replicate xs.length Label.tau
      ContractSatisfied (machine p pt i) init (contract p pt i) ∧
      Prefixes pt init i pc pa xs ∧
      ∃ t u, Steps (machine p pt i) init trace t ∧
        Steps (LinkedBlock.machine p i false) (LinkedBlock.entry s i pc xs) trace u ∧
        cpu u i = cpu t i ∧ code t i = [] ∧ code u i = []

theorem runs {xs : Block} (ok : LinkedBlock.accept pc xs = true)
    (small : pc < 2^64)
    (bytes : (Image.fetch m pa xs.flatten.length).map UInt8.toBitVec = xs.flatten) :
    Runs pc pa xs m := by
  intro pt cache maps p s i
  obtain ⟨⟨_, bound⟩, ck⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨last, got⟩ := read_mapped m maps
  rw [bytes] at got
  have good : Ready pt (start s i pc xs cache m) i := by
    simp only [Ready, start, cpu_put, code_put, tlb_put, LinkedBlock.entry,
      LinkedBlock.cpu_install, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact ⟨ck, fun _ => ⟨rfl, of_decide_eq_true bound, last, got⟩⟩
  obtain ⟨t, path, done⟩ := complete good
  have left : code (start s i pc xs cache m) i = xs := code_put ..
  rw [left] at path
  have eq : cpu (start s i pc xs cache m) i = cpu (LinkedBlock.entry s i pc xs) i := cpu_put ..
  obtain ⟨u, graph, _, same, rest⟩ := Solver.Binary.replay_steps (simulation p pt i) path
    (s₂ := LinkedBlock.entry s i pc xs) ⟨good, eq.symm, by rw [left]; exact LinkedBlock.code_install ..⟩
  refine ⟨verified good, prefixes good left ?_ (of_decide_eq_true bound) ?_,
    t, u, path, graph, same, done, rest.trans done⟩
  · simp only [start, cpu_put, LinkedBlock.entry, LinkedBlock.cpu_install,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  · simpa only [start, tlb_put] using maps

open Solver.Machine.Image Solver.Machine.Relocation Solver.Binary.Artifact

def region (pa n : Nat) (a : Nat) : Bool := decide (pa ≤ a ∧ a < pa+n)

theorem relocated {img : Image} {fs : List Fix} {n : Nat}
    (valid : admissible img fs = true) (clear : avoids (region pa n) fs = true)
    (bound : pa + n ≤ 2^64) (before : PhysicalMemory) :
    fetch (load (patch img fs) before) pa n = fetch (load img before) pa n := by
  have eq (a : Nat) (hit : region pa n a = true) :
      load (patch img fs) before a.toUInt64 = load img before a.toUInt64 := by
    have same := sealedByte_untouched valid (avoids_sound clear) a
    have h : a < 2^64 := by simp [region] at hit; omega
    simp only [sealedByte, hit, ↓reduceIte] at same
    have back : (UInt64.ofNat a).toNat = a := by simp [Nat.mod_eq_of_lt h]
    unfold load
    rw [back]
    cases hp : find (patch img fs) a <;> cases hi : find img a <;> simp_all
  exact fetch_congr fun j hj => eq (pa + j) (by simp [region, hj])

/-- Exact executable symbol, two checked ELF load maps, and a common file
slice. The cold mapping is constructed. Any warm cache with the same
effective translations also works, including after disjoint fixups. -/
def Receipt (f : File) (table slot pc pa n : Nat) (xs : Block) : Prop :=
  f.function table slot pc n = true ∧ xs.flatten.length = n ∧
  Maps (mapping pc pa n) (fun _ => none) pc pa n ∧
  ∃ vi pi, parse f.bytes false = some vi ∧ parse f.bytes true = some pi ∧
    ∀ before, (fetch (load vi before) pc n).map UInt8.toBitVec = xs.flatten ∧
      (fetch (load pi before) pa n).map UInt8.toBitVec = xs.flatten ∧
      Runs pc pa xs (load pi before) ∧
      ∀ fs, admissible pi fs = true → avoids (region pa n) fs = true →
        Runs pc pa xs (load (patch pi fs) before)

/-- Fetch the entry window and the next instruction through the physical
load map. The next instruction is accounted for independently of retiring
the successor: its bytes are read from the same physical window that backs
the entry prefix, and the concatenated fetch splits exactly at the prefix
boundary. A mismatched physical window fails the byte correspondence. -/
def NextReceipt (f : File) (table slot pc pa n : Nat) (xs : Block) (next : Bytes) : Prop :=
  Receipt f table slot pc pa n xs ∧ next.length > 0 ∧ pa+n+next.length ≤ 2^64 ∧
    ∃ vi pi, parse f.bytes false = some vi ∧ parse f.bytes true = some pi ∧
      ∀ before, (fetch (load pi before) pa n).map UInt8.toBitVec = xs.flatten ∧
        (fetch (load pi before) (pa+n) next.length).map UInt8.toBitVec = next ∧
        (fetch (load pi before) pa (n+next.length)).map UInt8.toBitVec =
          xs.flatten ++ next ∧
        Runs pc pa xs (load pi before)


theorem replay {f : File} {vi pi : Image} {v r : Mapping} {table slot n : Nat} {xs : Block}
    (virt : parse f.bytes false = some vi) (phys : parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (sym : f.function table slot pc n = true)
    (ext : v.base ≤ pc ∧ pc+n ≤ v.base+v.len ∧ r.base ≤ pa ∧ pa+n ≤ r.base+r.len ∧
      v.off + (pc-v.base) = r.off + (pa-r.base) ∧ pc < 2^64 ∧ pa+n ≤ 2^64 ∧ xs.flatten.length = n)
    (slice : (f.slice (v.off + (pc-v.base)) n).map UInt8.toBitVec = xs.flatten)
    (ok : LinkedBlock.accept pc xs = true) : Receipt f table slot pc pa n xs := by
  obtain ⟨vl, vh, pl, ph, offset, small, bound, len⟩ := ext
  have fit := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  rw [len] at fit
  refine ⟨sym, len, cold fit, vi, pi, virt, phys, ?_⟩
  intro before
  have virtual := fetch_slice vv vm (load_loaded (parse_check virt) before) vl vh
  have physical := fetch_slice pv pm (load_loaded (parse_check phys) before) pl ph
  rw [← offset] at physical
  refine ⟨by rw [virtual, slice], by rw [physical, slice],
    runs ok small (by rw [len, physical, slice]), ?_⟩
  intro fs valid clear
  exact runs ok small (by rw [len, relocated valid clear bound, physical, slice])

theorem next_replay {f : File} {vi pi : Image} {v r : Mapping} {table slot n : Nat}
    {xs : Block} {next : Bytes}
    (virt : parse f.bytes false = some vi) (phys : parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (sym : f.function table slot pc n = true)
    (ext : v.base ≤ pc ∧ pc+n ≤ v.base+v.len ∧ r.base ≤ pa ∧ pa+n+next.length ≤ r.base+r.len ∧
      v.off + (pc-v.base) = r.off + (pa-r.base) ∧ pc < 2^64 ∧ pa+n+next.length ≤ 2^64 ∧
      xs.flatten.length = n ∧ next.length > 0)
    (slice : (f.slice (v.off + (pc-v.base)) n).map UInt8.toBitVec = xs.flatten)
    (nextSlice : (f.slice (v.off + (pc-v.base) + n) next.length).map UInt8.toBitVec = next)
    (ok : LinkedBlock.accept pc xs = true) : NextReceipt f table slot pc pa n xs next := by
  obtain ⟨vl, vh, pl, ph, offset, small, bound, len, pos⟩ := ext
  have physExt : v.base ≤ pc ∧ pc+n ≤ v.base+v.len ∧ r.base ≤ pa ∧ pa+n ≤ r.base+r.len ∧
      v.off + (pc-v.base) = r.off + (pa-r.base) ∧ pc < 2^64 ∧ pa+n ≤ 2^64 ∧ xs.flatten.length = n :=
    ⟨vl, vh, pl, by omega, offset, small, by omega, len⟩
  refine ⟨replay virt phys vv vm pv pm sym physExt slice ok, pos, bound, vi, pi, virt, phys, ?_⟩
  intro before
  have physical : fetch (load pi before) pa n = f.slice (r.off + (pa-r.base)) n :=
    fetch_slice pv pm (load_loaded (parse_check phys) before) pl (by omega)
  rw [← offset] at physical
  have physBytes : (fetch (load pi before) pa n).map UInt8.toBitVec = xs.flatten :=
    (congrArg (fun l : List UInt8 => l.map UInt8.toBitVec) physical).trans slice
  have nextFetch : (fetch (load pi before) (pa+n) next.length).map UInt8.toBitVec = next := by
    have h : fetch (load pi before) (pa+n) next.length =
        f.slice (r.off + (pa+n-r.base)) next.length :=
      fetch_slice pv pm (load_loaded (parse_check phys) before) (by omega) (by omega)
    have off : r.off + (pa+n-r.base) = v.off + (pc-v.base) + n := by omega
    rw [off] at h
    exact (congrArg (fun l : List UInt8 => l.map UInt8.toBitVec) h).trans nextSlice
  refine ⟨physBytes, nextFetch, ?_, runs ok small (by rw [len]; exact physBytes)⟩
  -- The combined fetch splits at the prefix boundary.
  have split : fetch (load pi before) pa (n+next.length) =
      fetch (load pi before) pa n ++ fetch (load pi before) (pa+n) next.length := by
    have tk := Solver.Machine.Image.fetch_take (load pi before) pa n (n + next.length) (by omega)
    have dr := Solver.Machine.Image.fetch_drop (load pi before) pa (n + next.length) n
    rw [show n + next.length - n = next.length from Nat.add_sub_cancel_left n next.length] at dr
    rw [← List.take_append_drop n (fetch (load pi before) pa (n+next.length)), tk, dr]
  rw [split, List.map_append, physBytes, nextFetch]

end Solver.EndToEnd.TranslatedBlock

/-! Instruction fetch under the page tables held in the same physical memory
as the code. A block must stay inside one 4 KiB page; its data and stack
operands are not translated here. -/
namespace Solver.EndToEnd.PagedBlock
open Solver.Core Solver.Machine Solver.Machine.PageWalk

theorem span_page (level : Nat) : span level = 4096 * 2 ^ (9 * level) := by
  rw [span, Nat.pow_add]

/-- A permitted leaf maps the rest of its first 4 KiB page contiguously from a
cold cache. -/
theorem maps {c : Control} {m : PhysicalMemory} {cr3 pc n : Nat} {user : Bool} {a : Access}
    {l : Leaf} (found : walk m c.nxe cr3 pc = some l) (ok : permits c user a l.rights = true)
    (page : pc % 4096 + n ≤ 4096) (fit : pc + n ≤ 2 ^ 64) :
    TranslatedBlock.Maps (table c m cr3 user a) (fun _ => none) pc
      (l.base + pc % span l.level) n := by
  intro j hj
  have addr : (pc + j).toUInt64.toNat = pc + j := by
    simp [Nat.mod_eq_of_lt (show pc + j < 2 ^ 64 by omega)]
  have same : walk m c.nxe cr3 (pc + j) = some l :=
    (walk_page (by omega)).trans found
  have off : (pc + j) % span l.level = pc % span l.level + j := by
    have split := Nat.div_add_mod (pc % span l.level) 4096
    have low : pc % span l.level % 4096 = pc % 4096 := by
      rw [span_page, Nat.mod_mul_right_mod]
    have below : pc % span l.level < span l.level := Nat.mod_lt _ (Nat.two_pow_pos _)
    have size := span_page l.level
    have inside : pc % span l.level + j < span l.level := by
      have q : pc % span l.level / 4096 < 2 ^ (9 * l.level) := by
        apply Nat.div_lt_of_lt_mul
        omega
      have := Nat.mul_le_mul_left 4096 (Nat.succ_le_of_lt q)
      omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show j < span l.level by omega), Nat.mod_eq_of_lt inside]
  simp only [MMU.translate, MMU.walk, table, addr, same, Option.bind_eq_bind, Option.bind_some,
    ok, ↓reduceIte, physical, off, Nat.add_assoc]

/-- A checked linked block runs under the tables found in the same memory that
holds its bytes. -/
theorem runs {c : Control} {m : PhysicalMemory} {cr3 pc : Nat} {user : Bool} {l : Leaf}
    {xs : LinkedBlock.Block} (found : walk m c.nxe cr3 pc = some l)
    (ok : permits c user .fetch l.rights = true)
    (page : pc % 4096 + xs.flatten.length ≤ 4096) (accepted : LinkedBlock.accept pc xs = true)
    (small : pc < 2 ^ 64)
    (bytes : (Image.fetch m (l.base + pc % span l.level) xs.flatten.length).map UInt8.toBitVec
      = xs.flatten) (p : Platform) (s : LinkedBlock.State p) (i : CpuId) :
    let pt := table c m cr3 user .fetch
    let init := TranslatedBlock.start s i pc xs (fun _ => none) m
    ContractSatisfied (TranslatedBlock.machine p pt i) init (TranslatedBlock.contract p pt i) ∧
      TranslatedBlock.Prefixes pt init i pc (l.base + pc % span l.level) xs := by
  have fit : pc + xs.flatten.length ≤ 2 ^ 64 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  have h := TranslatedBlock.runs accepted small bytes _ _ (maps found ok page fit) p s i
  exact ⟨h.1, h.2.1⟩

end Solver.EndToEnd.PagedBlock

/-! Scalar port exchanges fetched through the instruction TLB. An instruction
boundary is a proposal. Only bytes from the physical load map are decoded.
The bus observes accepted requests, independently of external delivery. -/
namespace Solver.EndToEnd.TranslatedPort
open Solver.Core Solver.Machine Solver.Machine.Image Solver.Machine.Relocation
open Solver.Machine.Arch.X86.PortIO Solver.Binary.Artifact
open Solver.Certificate.LinkedPort (System arch Ready Exchange)
open TranslatedBlock (Maps readText read_mapped mapping cold region relocated)

variable {p : Platform} {s t : System p} {i d pc pa n : Nat} {pt : PageTable}
  {op : Instruction} {cfg : DeviceConfig} {bs : List UInt8} {m : PhysicalMemory}

def cache (s : System p) (i : CpuId) : Tlb := fun v => (s.cpus i).tlb v.addr

def fill (s : System p) (i : CpuId) (c : Tlb) : System p :=
  replaceCpu s i { s.cpus i with tlb := fun a => c ⟨a⟩ }

@[simp] theorem arch_fill (s : System p) (i : CpuId) (c : Tlb) :
    arch (fill s i c) i = arch s i := by simp [fill, replaceCpu, arch]; rfl

/-- Fetch failure and unknown instructions are unconstrained. The contract
therefore needs a successful effective mapping even on a warm start. -/
def machine (p : Platform) (pt : PageTable) (cfg : DeviceConfig) (i d pc n : Nat) :
    MachineSemantics (Arch.X86.platform (Certificate.LinkedPort.base p)) where
  step s l t := Ready s i pc ∧
    match readText pt s.memory (cache s i) (arch s i).isa.rip.toNat n with
    | none => True
    | some (raw, c) =>
      match Certificate.LinkedPort.decode (raw.map UInt8.ofBitVec) with
      | none => True
      | some a => Exchange cfg i d a (fill s i c) l t

def Retires (pt : PageTable) (cfg : DeviceConfig) (i d pc n : Nat) (op : Instruction)
    (s : System p) : Prop :=
  ContractSatisfied (machine p pt cfg i d pc n) s (Certificate.LinkedPort.contract cfg i d pc op s) ∧
  ∃ c, readText pt s.memory (cache s i) pc n = some (op.bytes, c) ∧
    ∀ l t, (machine p pt cfg i d pc n).step s l t ↔ Exchange cfg i d op (fill s i c) l t

theorem verified (ready : Ready s i pc) (dec : Certificate.LinkedPort.decode bs = some op)
    (enc : op.bytes = bs.map UInt8.toBitVec)
    (size : 0 < op.bytes.length ∧ op.bytes.length < 2^64)
    (maps : Maps pt (cache s i) pc pa bs.length) (bytes : fetch s.memory pa bs.length = bs) :
    Retires pt cfg i d pc bs.length op s := by
  obtain ⟨c, read⟩ := read_mapped s.memory maps
  rw [bytes] at read
  have exactStep : ∀ l t, (machine p pt cfg i d pc bs.length).step s l t ↔
      Exchange cfg i d op (fill s i c) l t := by
    intro l t
    have back (bs : List UInt8) : (bs.map UInt8.toBitVec).map UInt8.ofBitVec = bs := by
      induction bs with
      | nil => rfl
      | cons b xs ih => exact congrArg (b :: ·) ih
    simp only [machine, ready, ready.1, read, back, dec, true_and]
  exact ⟨Certificate.LinkedPort.contract_of_exchange ready size (fun _ _ _ h => h.1.1)
    ⟨arch_fill .., rfl, rfl, rfl⟩ exactStep, c, by rw [enc, read], exactStep⟩

/-- A synchronous byte sink selected from the declared register bank.
The trace records requests. No physical delivery or progress is assumed. -/
def Sink (cfg : DeviceConfig) (port : UInt16) : Prop :=
  ∃ r, cfg.registers.find? (fun x =>
    x.address == port.toUInt64 && x.space == .pio && x.width == 1) = some r ∧
    r.width = 1 ∧ r.posted = false

def sample (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool) (m : PhysicalMemory)
    (c : Tlb) (a : Nat) : Option UInt8 := do
  guard (a < 2^64)
  let some b := (MMU.translate pt c ⟨a.toUInt64⟩).1 | none
  guard (allow a.toUInt64 b)
  return m b

/-- Snapshot of a virtual buffer. Adjacent bytes need not be physically
adjacent. The access policy checks the effective physical address. -/
def buffer (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool) (m : PhysicalMemory)
    (c : Tlb) (a n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun j => sample pt allow m c (a+j)

def output (i : CpuId) (port : UInt16) (b : UInt8) : Label :=
  .vis (.portOut i port 1 b.toUInt64)

/-- The caller presents one byte in AL and the destination in DX at each
invocation. Control transfer to the site is outside the instruction proof. -/
def enter (s : System p) (i pc : Nat) (port : UInt16) (b : UInt8) (c : Tlb) : System p :=
  let a := arch s i
  let cpu := { a.isa with rip := BitVec.ofNat 64 pc }
  let args := (cpu.setReg .w .rdx port.toUInt64.toBitVec).setReg .b .rax b.toUInt64.toBitVec
  replaceCpu s i { s.cpus i with arch := { a with isa := args }, tlb := fun v => c ⟨v⟩ }

abbrev byteOut : Instruction := ⟨.output, .byte, none⟩

variable {port : UInt16} {allow : VirtAddr → PhysAddr → Bool} {a : Nat}

private theorem args (s : System p) (i pc : Nat) (port : UInt16) (b : UInt8) (c : Tlb) :
    byteOut.port (arch (enter s i pc port b c) i) = port ∧
    ((arch (enter s i pc port b c) i).isa.getReg .b .rax).toNat.toUInt64 = b.toUInt64 := by
  simp only [enter, arch, replaceCpu, ite_true, Instruction.port]
  simp only [X86.Cpu.getReg_setReg_ne _ _ _ .rax .rdx _ (by decide), X86.Cpu.getReg_setReg_same,
    X86.Value.trunc_writeView]
  simp [X86.Value.trunc, X86.Size.mask, BitVec.toNat_and]
  constructor
  · apply UInt16.toNat_inj.mp
    change port.toNat &&& (2^16 - 1) = port.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt port.toNat_lt]
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
    change b.toNat &&& (2^8 - 1) = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt b.toNat_lt]

private theorem accept (sink : Sink cfg port) (bank : Bank) (b : UInt8) :
    ∃ next, Bus.issue cfg.spec bank [] ⟨.pio, port.toUInt64, 1, b.toUInt64, true⟩ =
      some (next, []) := by
  obtain ⟨r, reg, width, post⟩ := sink
  have fits : r.fits b.toUInt64 = true := by simp [Register.fits, width]; exact b.toNat_lt
  simp [Bus.issue, DeviceConfig.spec, reg, fits, post, guard]

/-- A sequence of invocations with one shared memory, TLB and device bank.
Each invocation is a concrete Core step. The source read and argument setup
are the interface to the caller, not a claim about its implementation. -/
def Calls (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool) (cfg : DeviceConfig)
    (i d pc : Nat) (port : UInt16) : Nat → System p → Trace → Prop
  | _, _, [] => True
  | a, s, l :: ls => ∃ b t,
    sample pt allow s.memory (cache s i) a = some b ∧
    let c := (MMU.translate pt (cache s i) ⟨a.toUInt64⟩).2
    (machine p pt cfg i d pc 1).step (enter s i pc port b c) l t ∧
    Calls pt allow cfg i d pc port (a+1) t ls

def Live (pt : PageTable) (s : System p) (i pc pa : Nat) : Prop :=
  (arch s i).mode = .kernel ∧ (arch s i).isa.stopped = false ∧ s.bus = [] ∧
    Maps pt (cache s i) pc pa 1

private theorem cached (s : System p) (i pc : Nat) (port : UInt16) (b : UInt8) (c : Tlb) :
    cache (enter s i pc port b c) i = c := by
  funext v
  simp [cache, enter, replaceCpu]

private theorem one (live : Live pt s i pc pa) (small : pc < 2^64)
    (dec : Certificate.LinkedPort.decode (fetch s.memory pa 1) = some byteOut)
    (sink : Sink cfg port) (b : UInt8) (v : CpuVA) (d : DeviceId) :
    let c := (MMU.translate pt (cache s i) v).2
    ∃ t, (∀ l u, (machine p pt cfg i d pc 1).step (enter s i pc port b c) l u ↔
      l = output i port b ∧ u = t) ∧ Live pt t i pc pa ∧ t.memory = s.memory ∧
      ∀ w, (MMU.translate pt (cache t i) w).1 = (MMU.translate pt (cache s i) w).1 := by
  intro c
  let u := enter s i pc port b c
  have ready : Ready u i pc := by
    simp only [Ready, u, enter, arch, replaceCpu, ite_true, X86.Cpu.setReg_rip,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact ⟨trivial, live.1, live.2.1⟩
  have maps : Maps pt (cache u i) pc pa 1 := by
    intro j hj
    rw [cached, TranslatedBlock.fill_stable]
    exact live.2.2.2 j hj
  obtain ⟨z, read⟩ := read_mapped u.memory maps
  have exchange : ∀ l t, (machine p pt cfg i d pc 1).step u l t ↔
      Exchange cfg i d byteOut (fill u i z) l t := by
    intro l t
    have back : ((fetch u.memory pa 1).map UInt8.toBitVec).map UInt8.ofBitVec =
        fetch s.memory pa 1 := rfl
    simp only [machine, ready, ready.1, read, back, dec, true_and]
  have stable (w) : (MMU.translate pt z w).1 = (MMU.translate pt (cache s i) w).1 := by
    have first := maps 0 (by decide)
    have hit : MMU.translate pt (cache u i) ⟨pc.toUInt64⟩ =
        (some pa.toUInt64, (MMU.translate pt (cache u i) ⟨pc.toUInt64⟩).2) := Prod.ext first rfl
    rw [readText, hit] at read
    simp only [readText, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at read
    rw [← read.2, TranslatedBlock.fill_stable, cached, TranslatedBlock.fill_stable]
  obtain ⟨bank, accepted⟩ := accept sink (s.devices d) b
  have issued (x : X86.Val) :
      Bus.issue cfg.spec ((fill u i z).devices d) (fill u i z).bus
        (Certificate.LinkedPort.request byteOut (arch (fill u i z) i) x) = some (bank, []) := by
    rw [arch_fill]
    change Bus.issue cfg.spec (s.devices d) s.bus
      ⟨.pio, (byteOut.port (arch u i)).toUInt64, 1,
        ((arch u i).isa.getReg .b .rax).toNat.toUInt64, true⟩ = _
    rw [live.2.2.1, (args s i pc port b c).1, (args s i pc port b c).2, accepted]
  have event (x : X86.Val) : Label.vis (byteOut.event i (arch (fill u i z) i) x) =
      output i port b := by
    rw [arch_fill]
    change Label.vis (.portOut i (byteOut.port (arch u i)) 1
      ((arch u i).isa.getReg .b .rax).toNat.toUInt64) = _
    rw [(args s i pc port b c).1, (args s i pc port b c).2]; rfl
  let t := Certificate.LinkedPort.finish (fill u i z) i d byteOut 0 bank []
  have same : cache t i = z := by
    funext w
    simp [cache, t, Certificate.LinkedPort.finish, replaceCpu, fill]
  refine ⟨t, ?_, ⟨?_, ?_, rfl, ?_⟩, rfl, fun w => by rw [same, stable]⟩
  · intro l y
    rw [exchange]
    constructor
    · rintro ⟨x, bank', q, issue, rfl, rfl⟩
      rw [issued] at issue
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj issue)
      exact ⟨event x, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, bank, [], issued 0, (event 0).symm, rfl⟩
  · simp only [t, Certificate.LinkedPort.finish, arch, replaceCpu, ite_true]
    change (arch (fill u i z) i).mode = .kernel
    rw [arch_fill]; exact ready.2.1
  · simp only [t, Certificate.LinkedPort.finish, arch, replaceCpu, ite_true]
    change (arch (fill u i z) i).isa.stopped = false
    rw [arch_fill]; exact ready.2.2
  · intro j hj
    rw [same, stable]
    exact live.2.2.2 j hj

/-- For every invocation count, successful traces are exactly the bytes
of the original effective mapping, in order. A missing or denied byte,
including address wrap, rules out every trace that reaches that byte. -/
theorem stream (live : Live pt s i pc pa) (small : pc < 2^64)
    (dec : Certificate.LinkedPort.decode (fetch s.memory pa 1) = some byteOut)
    (sink : Sink cfg port) (tr : Trace) :
    Calls pt allow cfg i d pc port a s tr ↔
      (buffer pt allow s.memory (cache s i) a tr.length).map (List.map (output i port)) =
        some tr := by
  induction tr generalizing a s with
  | nil => simp [Calls, buffer]
  | cons l ls ih =>
    have split : buffer pt allow s.memory (cache s i) a (l :: ls).length =
        (sample pt allow s.memory (cache s i) a).bind fun b =>
          (buffer pt allow s.memory (cache s i) (a+1) ls.length).map (b :: ·) := by
      simp [buffer, List.range_succ_eq_map, List.mapM_map, Function.comp_def,
        Nat.add_assoc, Nat.add_comm 1]
      simp [Option.map_eq_bind]
      rfl
    rw [Calls, split]
    cases h : sample pt allow s.memory (cache s i) a with
    | none => simp
    | some b =>
      obtain ⟨t, step, next, mem, stable⟩ := one live small dec sink b ⟨a.toUInt64⟩ d
      have eq : buffer pt allow t.memory (cache t i) (a+1) ls.length =
          buffer pt allow s.memory (cache s i) (a+1) ls.length := by
        simp only [buffer, sample, mem, stable]
      have tail := ih (a := a+1) next (by rw [mem, dec])
      rw [eq] at tail
      simp [step, and_assoc, tail]
      cases buffer pt allow s.memory (cache s i) (a+1) ls.length <;> simp [eq_comm]

def Closed (pc pa : Nat) (bs : List UInt8) (op : Instruction) (m : PhysicalMemory) : Prop :=
  fetch m pa bs.length = bs ∧
  ∀ (p : Platform) (s : System p) (pt : PageTable) (cfg : DeviceConfig) (i d : Nat),
    s.memory = m →
    (Ready s i pc → Maps pt (cache s i) pc pa bs.length → Retires pt cfg i d pc bs.length op s) ∧
    (op = byteOut → Live pt s i pc pa → ∀ port, Sink cfg port → ∀ allow a tr,
      Calls pt allow cfg i d pc port a s tr ↔
        (buffer pt allow m (cache s i) a tr.length).map (List.map (output i port)) = some tr)

theorem closed (small : pc < 2^64) (dec : Certificate.LinkedPort.decode bs = some op)
    (enc : op.bytes = bs.map UInt8.toBitVec) (bytes : fetch m pa bs.length = bs) :
    Closed pc pa bs op m := by
  have size : 0 < op.bytes.length ∧ op.bytes.length < 2^64 := by
    obtain ⟨dir, width, imm⟩ := op
    cases dir <;> cases width <;> cases imm <;> simp [Instruction.bytes]
  refine ⟨bytes, ?_⟩
  intro p s pt cfg i d mem
  subst m
  refine ⟨fun ready maps => verified ready dec enc size maps bytes, ?_⟩
  rintro rfl live port sink allow a tr
  have len : bs.length = 1 := by simpa [byteOut, Instruction.bytes] using
    (congrArg List.length enc).symm
  rw [len] at bytes
  exact stream live small (by rw [bytes, dec]) sink tr

def Receipt (f : File) (pc pa : Nat) (bs : List UInt8) (op : Instruction) : Prop :=
  Maps (mapping pc pa bs.length) (fun _ => none) pc pa bs.length ∧
  ∃ vi pi, parse f.bytes false = some vi ∧ parse f.bytes true = some pi ∧
    ∀ before, fetch (load vi before) pc bs.length = bs ∧
      Closed pc pa bs op (load pi before) ∧
      ∀ fs, admissible pi fs = true → avoids (region pa bs.length) fs = true →
        Closed pc pa bs op (load (patch pi fs) before)

theorem replay {f : File} {vi pi : Image} {v r : Mapping}
    (virt : parse f.bytes false = some vi) (phys : parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (ext : v.base ≤ pc ∧ pc+bs.length ≤ v.base+v.len ∧ r.base ≤ pa ∧
      pa+bs.length ≤ r.base+r.len ∧ v.off + (pc-v.base) = r.off + (pa-r.base) ∧
      pc < 2^64 ∧ pc+bs.length ≤ 2^64 ∧ pa+bs.length ≤ 2^64)
    (slice : f.slice (v.off + (pc-v.base)) bs.length = bs)
    (dec : Certificate.LinkedPort.decode bs = some op)
    (enc : op.bytes = bs.map UInt8.toBitVec) : Receipt f pc pa bs op := by
  obtain ⟨vl, vh, pl, ph, offset, small, fit, bound⟩ := ext
  refine ⟨cold fit, vi, pi, virt, phys, ?_⟩
  intro before
  have physical := fetch_slice pv pm (load_loaded (parse_check phys) before) pl ph
  rw [← offset, slice] at physical
  refine ⟨(fetch_slice vv vm (load_loaded (parse_check virt) before) vl vh).trans slice,
    closed small dec enc physical, ?_⟩
  intro fs valid clear
  exact closed small dec enc (by rw [relocated valid clear bound, physical])

end Solver.EndToEnd.TranslatedPort
