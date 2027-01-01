import Solver.EndToEnd.LinkedBlock
import Solver.Machine.MMU
import Solver.Binary.Artifact
import Solver.Machine.Relocation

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
      ∀ g : State p, cpu g i = cpu s i → code g i = code s i →
        ∃ u, (LinkedBlock.machine p i false).step g .tau u ∧
          cpu u i = cpu t i ∧ code u i = code t i := by
  obtain ⟨ck, ready⟩ := ok
  obtain ⟨live, bound, last, got⟩ := ready more
  cases h : code s i with
  | nil => contradiction
  | cons x xs =>
    rw [h, LinkedBlock.check] at ck
    cases d : LinkedBlock.decode x with
    | none => simp [d] at ck
    | some a =>
      simp only [d, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ck
      obtain ⟨⟨legal, terminal⟩, tail⟩ := ck
      rw [h, List.flatten_cons] at got bound
      obtain ⟨mid, front, back⟩ := split_read x xs.flatten got
      obtain ⟨mem, linear⟩ := a.frame x.length _ live legal
      refine ⟨put s i (a.run x.length (cpu s i)) xs mid, ?_, ?_, ?_, rfl, by simp, ?_⟩
      · simp [machine, h, front, d, mem]
      · simp only [Ready, code_put, cpu_put, tlb_put]
        refine ⟨tail, fun ne => ?_⟩
        obtain ⟨rip, active⟩ := linear (by simp [terminal, ne])
        rw [List.length_append] at bound
        have pos : 0 < xs.flatten.length := by
          cases xs with
          | nil => contradiction
          | cons y ys =>
            cases y with
            | nil => simp [LinkedBlock.check, LinkedBlock.decode] at tail
            | cons b bs => simp
        have pcEq : (a.run x.length (cpu s i)).rip.toNat = (cpu s i).rip.toNat + x.length := by
          rw [rip, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show x.length < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
        rw [pcEq]
        exact ⟨active, by omega, last, back⟩
      · rw [cpu_put, mem]
      · intro g same left
        refine ⟨LinkedBlock.install g i (a.run x.length (cpu s i)) xs, ?_, by simp, by simp⟩
        simp [LinkedBlock.machine, left, same, d]

def simulation (p : Platform) (pt : PageTable) (i : CpuId) :
    ForwardSim (machine p pt i) (LinkedBlock.machine p i false) some where
  rel s g := Ready pt s i ∧ cpu g i = cpu s i ∧ code g i = code s i
  sim := by
    rintro s l t g ⟨ok, same, left⟩ step
    have ne : code s i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨_, det, next, _, _, _, graph⟩ := advance ok ne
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
  have inv : ∀ u, Reachable (machine p pt i) s u → Ready pt u i := by
    refine Reachable.invariant_induction (Inv := fun u => Ready pt u i) ok ?_
    intro u l t good step
    have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨_, det, next, _⟩ := advance good ne
    exact (det l t |>.mp step).2.symm ▸ next
  refine ⟨ok, ?_, inv, fun _ _ _ => trivial⟩
  intro u l t reach step
  have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
  obtain ⟨_, det, _, mem, ram, _⟩ := advance (inv u reach) ne
  obtain ⟨_, rfl⟩ := (det l t).mp step
  exact ⟨mem, ram⟩

theorem complete {s : State p} (ok : Ready pt s i) :
    ∃ t, Steps (machine p pt i) s (List.replicate (code s i).length .tau) t ∧ code t i = [] := by
  generalize h : code s i = xs
  induction xs generalizing s with
  | nil => exact ⟨s, .refl _, h⟩
  | cons x xs ih =>
    obtain ⟨u, det, next, _, _, eq, _⟩ := advance ok (by simp [h])
    obtain ⟨t, path, done⟩ := ih next (by rw [eq, h]; rfl)
    rw [List.length_cons, List.replicate_succ]
    exact ⟨t, .step ((det _ _).mpr ⟨rfl, rfl⟩) path, done⟩

def start (s : State p) (i : CpuId) (pc : Nat) (xs : Block) (cache : Tlb)
    (m : PhysicalMemory) : State p :=
  put { s with memory := m } i (cpu (LinkedBlock.entry s i pc xs) i) xs cache

def Runs (pc pa : Nat) (xs : Block) (m : PhysicalMemory) : Prop :=
  ∀ (pt : PageTable) (cache : Tlb), Maps pt cache pc pa xs.flatten.length →
    ∀ (p : Platform) (s : State p) (i : CpuId),
      let init := start s i pc xs cache m
      let trace := List.replicate xs.length Label.tau
      ContractSatisfied (machine p pt i) init (contract p pt i) ∧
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
  obtain ⟨u, graph, _, same, rest⟩ := (simulation p pt i).sound_steps path
    (s₂ := LinkedBlock.entry s i pc xs) ⟨good, eq.symm, by rw [left]; exact LinkedBlock.code_install ..⟩
  have idTrace : ∀ tr, mapTrace some tr = tr := by
    intro tr
    induction tr <;> simp_all only [mapTrace]
  rw [idTrace] at graph
  exact ⟨verified good, t, u, path, graph, same, done, rest.trans done⟩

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
  suffices ∀ a k, pa ≤ a → a+k ≤ pa+n →
      fetch (load (patch img fs) before) a k = fetch (load img before) a k from
    this pa n (by omega) (by omega)
  intro a k
  induction k generalizing a with
  | zero => intros; rfl
  | succ k ih =>
    intro lo hi
    rw [fetch, fetch, eq a (by simp [region]; omega), ih _ (by omega) (by omega)]

/-- Exact executable symbol, two checked ELF load maps, and a common file
slice. The cold mapping is constructed. Any warm cache with the same
effective translations also works, including after disjoint fixups. -/
def ImageReceipt (run : PhysicalMemory → Prop) (f : File) (table slot pc pa n : Nat) (xs : Block) : Prop :=
  f.function table slot pc n = true ∧ xs.flatten.length = n ∧
  Maps (mapping pc pa n) (fun _ => none) pc pa n ∧
  ∃ vi pi, parse f.bytes false = some vi ∧ parse f.bytes true = some pi ∧
    ∀ before, (fetch (load vi before) pc n).map UInt8.toBitVec = xs.flatten ∧
      (fetch (load pi before) pa n).map UInt8.toBitVec = xs.flatten ∧
      run (load pi before) ∧
      ∀ fs, admissible pi fs = true → avoids (region pa n) fs = true →
        run (load (patch pi fs) before)

theorem replayImage {run : PhysicalMemory → Prop} {f : File} {vi pi : Image} {v r : Mapping} {table slot n : Nat} {xs : Block}
    (virt : parse f.bytes false = some vi) (phys : parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (sym : f.function table slot pc n = true)
    (ext : v.base ≤ pc ∧ pc+n ≤ v.base+v.len ∧ r.base ≤ pa ∧ pa+n ≤ r.base+r.len ∧
      v.off + (pc-v.base) = r.off + (pa-r.base) ∧ pc < 2^64 ∧ pa+n ≤ 2^64 ∧ xs.flatten.length = n)
    (slice : (f.slice (v.off + (pc-v.base)) n).map UInt8.toBitVec = xs.flatten)
    (fit : pc + xs.flatten.length ≤ 2^64)
    (prove : ∀ m, pc < 2^64 → (fetch m pa xs.flatten.length).map UInt8.toBitVec = xs.flatten →
      run m) : ImageReceipt run f table slot pc pa n xs := by
  obtain ⟨vl, vh, pl, ph, offset, small, bound, len⟩ := ext
  rw [len] at fit
  refine ⟨sym, len, cold fit, vi, pi, virt, phys, ?_⟩
  intro before
  have virtual := fetch_slice vv vm (load_loaded (parse_check virt) before) vl vh
  have physical := fetch_slice pv pm (load_loaded (parse_check phys) before) pl ph
  rw [← offset] at physical
  refine ⟨by rw [virtual, slice], by rw [physical, slice],
    prove _ small (by rw [len, physical, slice]), ?_⟩
  intro fs valid clear
  exact prove _ small (by rw [len, relocated valid clear bound, physical, slice])

def Receipt (f : File) (table slot pc pa n : Nat) (xs : Block) : Prop :=
  ImageReceipt (Runs pc pa xs) f table slot pc pa n xs

theorem replay {f : File} {vi pi : Image} {v r : Mapping} {table slot n : Nat} {xs : Block}
    (virt : parse f.bytes false = some vi) (phys : parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (sym : f.function table slot pc n = true)
    (ext : v.base ≤ pc ∧ pc+n ≤ v.base+v.len ∧ r.base ≤ pa ∧ pa+n ≤ r.base+r.len ∧
      v.off + (pc-v.base) = r.off + (pa-r.base) ∧ pc < 2^64 ∧ pa+n ≤ 2^64 ∧ xs.flatten.length = n)
    (slice : (f.slice (v.off + (pc-v.base)) n).map UInt8.toBitVec = xs.flatten)
    (ok : LinkedBlock.accept pc xs = true) : Receipt f table slot pc pa n xs := by
  exact replayImage virt phys vv vm pv pm sym ext slice
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2)
    (fun _ => runs ok)

end Solver.EndToEnd.TranslatedBlock
