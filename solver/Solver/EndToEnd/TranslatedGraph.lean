import Solver.EndToEnd.LinkedGraph
import Solver.EndToEnd.TranslatedBlock

/-! Translated fetch at each live RIP, including repeated visits to a node.
Only instruction fetch uses physical memory. Data and stack accesses retain
the same total virtual store as the flat graph. -/
namespace Solver.EndToEnd.TranslatedGraph
open Solver.Core Solver.Machine Solver.Isa.Jit X86
open LinkedBlock (Block State cpu code platform)
open LinkedGraph (Table layout boundary boundary_iff decodeNode checkTable)
open TranslatedBlock (Maps readText tlb put start)

variable {p : Platform} {i : CpuId} {pt : PageTable} {g : Table}
  {cache last : Tlb} {m : PhysicalMemory} {pc pa : Nat}

/-- A span follows the same byte addresses as readText. -/
def span (pc : Nat) : Nat → CpuVA → Prop
  | 0, _ => False
  | n+1, v => v = ⟨pc.toUInt64⟩ ∨ span (pc+1) n v

/-- A visited byte holds its original effective translation, including a
warm hit. A skipped byte keeps its original entry, even on a cold miss. -/
def Filled (pt : PageTable) (cache last : Tlb) (seen : CpuVA → Prop) : Prop :=
  ∀ v, (seen v → last v = (MMU.translate pt cache v).1 ∧ last v ≠ none) ∧
    (¬ seen v → last v = cache v)

theorem Filled.stable {seen : CpuVA → Prop} (h : Filled pt cache last seen) (v : CpuVA) :
    (MMU.translate pt last v).1 = (MMU.translate pt cache v).1 := by
  by_cases hit : seen v
  · obtain ⟨eq, nonempty⟩ := (h v).1 hit
    rw [← eq]
    cases e : last v with
    | none => contradiction
    | some pa => simp [MMU.translate, e]
  · cases e : cache v <;> simp [MMU.translate, (h v).2 hit, e]

theorem Filled.union {mid : Tlb} {a b : CpuVA → Prop}
    (first : Filled pt cache mid a) (rest : Filled pt mid last b) :
    Filled pt cache last (fun v => a v ∨ b v) := by
  intro v
  constructor
  · intro hit
    by_cases h : b v
    · rw [← first.stable]
      exact (rest v).1 h
    · rw [(rest v).2 h]
      exact (first v).1 (hit.resolve_right h)
  · intro miss
    exact ((rest v).2 (fun h => miss (.inr h))).trans ((first v).2 (fun h => miss (.inl h)))

theorem read_filled {n : Nat} {bs : Bytes}
    (read : readText pt m cache pc n = some (bs, last)) :
    Filled pt cache last (span pc n) := by
  induction n generalizing pc cache bs with
  | zero => simp [readText] at read; simp [Filled, span, read.2]
  | succ n ih =>
    rw [readText] at read
    cases eq : MMU.translate pt cache ⟨pc.toUInt64⟩ with
    | mk opt next =>
      rw [eq] at read
      cases opt with
      | none => contradiction
      | some addr =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at read
        obtain ⟨⟨tail, t⟩, got, e⟩ := read
        cases e
        let w : CpuVA := ⟨pc.toUInt64⟩
        have one : Filled pt cache next (fun v => v = w) := by
          intro v
          change MMU.translate pt cache w = _ at eq
          cases h : cache w <;> simp [MMU.translate, h] at eq <;> rw [← eq.2]
          · constructor
            · rintro rfl
              simp [MMU.translate, h, eq.1]
            · intro ne; simp [ne]
          · constructor
            · rintro rfl
              simp [MMU.translate, h]
            · exact fun _ => rfl
        exact one.union (ih got)

/-- Filling the cache during a fetch preserves every effective translation.
In particular a subsequent jump can revisit an earlier instruction. -/
theorem stable {n : Nat} {bs : Bytes}
    (read : readText pt m cache pc n = some (bs, last)) (v : CpuVA) :
    (MMU.translate pt last v).1 = (MMU.translate pt cache v).1 := by
  exact (read_filled read).stable v

def Windows (pt : PageTable) (m : PhysicalMemory) (cache : Tlb) (g : Table) : Prop :=
  ∀ addr b, (addr, b) ∈ g → ∃ base, Maps pt cache addr.toNat base b.length ∧
    (Image.fetch m base b.length).map UInt8.toBitVec = b

theorem split_fetch (x y : Bytes)
    (hit : (Image.fetch m pa (x ++ y).length).map UInt8.toBitVec = x ++ y) :
    (Image.fetch m pa x.length).map UInt8.toBitVec = x ∧
    (Image.fetch m (pa+x.length) y.length).map UInt8.toBitVec = y := by
  induction x generalizing pa with
  | nil => exact ⟨rfl, hit⟩
  | cons b xs ih =>
    simp only [List.cons_append, List.length_cons, Image.fetch, List.map_cons,
      List.cons.injEq] at hit ⊢
    obtain ⟨front, back⟩ := ih hit.2
    exact ⟨⟨hit.1, front⟩, by rw [show pa+(xs.length+1) = pa+1+xs.length by omega]; exact back⟩

theorem windows {xs : Block} (bound : pc + xs.flatten.length ≤ 2^64)
    (maps : Maps pt cache pc pa xs.flatten.length)
    (hit : (Image.fetch m pa xs.flatten.length).map UInt8.toBitVec = xs.flatten) :
    Windows pt m cache (layout (BitVec.ofNat 64 pc) xs) := by
  induction xs generalizing pc pa with
  | nil => simp [Windows, layout]
  | cons x xs ih =>
    rw [List.flatten_cons] at hit
    rw [List.flatten_cons, List.length_append] at maps bound
    obtain ⟨front, back⟩ := split_fetch x xs.flatten hit
    intro addr b mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      refine ⟨pa, ?_, front⟩
      intro j hj
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pc < 2^64 by omega)]
      exact maps j (by omega)
    · rw [← BitVec.ofNat_add] at tail
      refine ih (by omega) ?_ back _ _ tail
      intro j hj
      rw [Nat.add_assoc, Nat.add_assoc]
      exact maps (x.length+j) (by omega)

def Ready (pt : PageTable) (g : Table) (s : State p) (i : CpuId) : Prop :=
  checkTable g = true ∧ Windows pt s.memory (tlb s i) g ∧
  (code s i ≠ [] → (cpu s i).stopped = false ∧ boundary g (cpu s i).rip = true)

/-- The proposed node supplies a width only. A failed fetch, failed decode
or unexpected write leaves the successor unconstrained. -/
def machine (p : Platform) (pt : PageTable) (i : CpuId) (g : Table) :
    MachineSemantics (platform p) where
  step s l t := l = .tau ∧ code s i ≠ [] ∧
    ∃ b, ((cpu s i).rip, b) ∈ g ∧
      match readText pt s.memory (tlb s i) (cpu s i).rip.toNat b.length with
      | none => True
      | some (bs, next) =>
        match decodeNode bs with
        | none => True
        | some a =>
          let after := a.run b.length (cpu s i)
          after.mem = (cpu s i).mem →
            t = put s i after (if a.done then [] else code s i) next

theorem advance {s t : State p} {l : Label} (ok : Ready pt g s i)
    (step : (machine p pt i g).step s l t) :
    Ready pt g t i ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
    (∃ b, ((cpu s i).rip, b) ∈ g ∧
      readText pt s.memory (tlb s i) (cpu s i).rip.toNat b.length = some (b, tlb t i)) ∧
    ∀ u : State p, cpu u i = cpu s i → code u i = code s i →
      ∃ v, (LinkedGraph.machine p i g false).step u l v ∧
        cpu v i = cpu t i ∧ code v i = code t i := by
  obtain ⟨ck, bytes, ready⟩ := ok
  obtain ⟨rfl, more, b, mem, run⟩ := step
  obtain ⟨base, maps, hit⟩ := bytes _ _ mem
  obtain ⟨next, got⟩ := TranslatedBlock.read_mapped s.memory maps
  rw [hit] at got
  rw [got] at run
  have here := List.all_eq_true.mp ck _ mem
  cases h : decodeNode b with
  | none => simp [h] at here
  | some a =>
    simp only [h] at here run
    obtain ⟨same, edge⟩ := LinkedGraph.Node.frame (ready more).1 here
    specialize run same
    subst t
    refine ⟨?_, by simp [same], rfl, ⟨b, mem, by simpa only [TranslatedBlock.tlb_put]⟩, ?_⟩
    · simp only [Ready, TranslatedBlock.cpu_put, TranslatedBlock.code_put, TranslatedBlock.tlb_put]
      refine ⟨ck, ?_, fun ne => edge ?_⟩
      · intro addr x hx
        obtain ⟨pa, mapped, eq⟩ := bytes _ _ hx
        refine ⟨pa, ?_, eq⟩
        intro j hj
        rw [stable got]
        exact mapped j hj
      · cases hd : a.done
        · rfl
        · simp [hd] at ne
    · intro u hc hx
      refine ⟨LinkedBlock.install u i (a.run b.length (cpu s i))
        (if a.done then [] else code s i), ?_, by simp, by simp⟩
      refine ⟨rfl, by rwa [hx], b, by rwa [hc], ?_⟩
      simp [hc, hx, h]

theorem progress {s : State p} (ok : Ready pt g s i) (more : code s i ≠ []) :
    ∃ t, (machine p pt i g).step s .tau t := by
  obtain ⟨b, mem⟩ := boundary_iff.mp (ok.2.2 more).2
  obtain ⟨base, maps, hit⟩ := ok.2.1 _ _ mem
  obtain ⟨next, got⟩ := TranslatedBlock.read_mapped s.memory maps
  rw [hit] at got
  have here := List.all_eq_true.mp ok.1 _ mem
  cases h : decodeNode b with
  | none => simp [h] at here
  | some a =>
    refine ⟨put s i (a.run b.length (cpu s i)) (if a.done then [] else code s i) next,
      rfl, more, b, mem, ?_⟩
    simp [got, h]

def simulation (p : Platform) (pt : PageTable) (i : CpuId) (g : Table) :
    ForwardSim (machine p pt i g) (LinkedGraph.machine p i g false) some where
  rel s u := Ready pt g s i ∧ cpu u i = cpu s i ∧ code u i = code s i
  sim := by
    rintro s l t u ⟨ok, hc, hx⟩ step
    obtain ⟨next, _, _, _, sim⟩ := advance ok step
    obtain ⟨v, run, same, left⟩ := sim u hc hx
    exact ⟨v, Steps.single run, next, same, left⟩

def contract (p : Platform) (pt : PageTable) (i : CpuId) (g : Table) : Contract (platform p) where
  pre s := Ready pt g s i
  post s := Ready pt g s i ∧ (code s i ≠ [] → ∃ t, (machine p pt i g).step s .tau t)
  rely _ _ := True
  guarantee s t := (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory
  traceSafe _ := True

theorem verified {s : State p} (ok : Ready pt g s i) :
    ContractSatisfied (machine p pt i g) s (contract p pt i g) := by
  have inv : ∀ u, Reachable (machine p pt i g) s u → Ready pt g u i :=
    Reachable.invariant_induction (Inv := fun u => Ready pt g u i) ok
      (fun _ _ _ good step => (advance good step).1)
  refine ⟨ok, ?_, fun u h => ⟨inv u h, progress (inv u h)⟩, fun _ _ _ => trivial⟩
  intro u l t reach step
  obtain ⟨_, mem, ram, _⟩ := advance (inv u reach) step
  exact ⟨mem, ram⟩

/-- Record only the spans actually fetched on a finite execution. The
trace labels alone are silent and do not identify the branch taken. -/
inductive Fetches (pt : PageTable) (i : CpuId) (g : Table) :
    State p → Trace → State p → (CpuVA → Prop) → Prop where
  | refl (s) : Fetches pt i g s [] s (fun _ => False)
  | step {s u t : State p} {l tr b seen}
      (run : (machine p pt i g).step s l u)
      (node : ((cpu s i).rip, b) ∈ g)
      (read : readText pt s.memory (tlb s i) (cpu s i).rip.toNat b.length = some (b, tlb u i))
      (tail : Fetches pt i g u tr t seen) :
      Fetches pt i g s (l :: tr) t (fun v => span (cpu s i).rip.toNat b.length v ∨ seen v)

theorem Fetches.filled {s t : State p} {tr seen} (path : Fetches pt i g s tr t seen) :
    Filled pt (tlb s i) (tlb t i) seen := by
  induction path with
  | refl => simp [Filled]
  | step _ _ read _ ih => exact (read_filled read).union ih

theorem fetches {s t : State p} {tr} (ok : Ready pt g s i)
    (path : Steps (machine p pt i g) s tr t) :
    ∃ seen, Fetches pt i g s tr t seen := by
  induction path with
  | refl => exact ⟨_, .refl _⟩
  | step run _ ih =>
    obtain ⟨next, _, _, ⟨b, node, read⟩, _⟩ := advance ok run
    obtain ⟨seen, tail⟩ := ih next
    exact ⟨_, .step run node read tail⟩

/-- A graph may cycle. Each finite execution has a matching graph path from
the same entry and agrees on the entire ISA state and exit status. -/
def Runs (pc pa : Nat) (xs : Block) (m : PhysicalMemory) : Prop :=
  ∀ (pt : PageTable) (cache : Tlb), Maps pt cache pc pa xs.flatten.length →
    ∀ (p : Platform) (s : State p) (i : CpuId),
      let init := start s i pc xs cache m
      let g := layout (BitVec.ofNat 64 pc) xs
      ContractSatisfied (machine p pt i g) init (contract p pt i g) ∧
      ∀ tr t, Steps (machine p pt i g) init tr t →
        (∃ seen, Fetches pt i g init tr t seen ∧ Filled pt cache (tlb t i) seen) ∧
        ∃ u, Steps (LinkedGraph.machine p i g false) (LinkedBlock.entry s i pc xs) tr u ∧
          cpu u i = cpu t i ∧ code u i = code t i

theorem runs {xs : Block} (ok : LinkedGraph.accept pc xs = true)
    (bytes : (Image.fetch m pa xs.flatten.length).map UInt8.toBitVec = xs.flatten) :
    Runs pc pa xs m := by
  intro pt cache maps p s i init g
  simp only [LinkedGraph.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  have good : Ready pt g init i := by
    simp only [Ready, init, start, TranslatedBlock.cpu_put, TranslatedBlock.code_put,
      TranslatedBlock.tlb_put, LinkedBlock.entry, LinkedBlock.cpu_install]
    refine ⟨ok.2, windows ok.1.2 maps bytes, fun ne => ?_⟩
    unfold g
    cases xs with
    | nil => contradiction
    | cons x tail => exact ⟨rfl, boundary_iff.mpr ⟨x, List.mem_cons_self ..⟩⟩
  refine ⟨verified good, fun tr t path => ?_⟩
  have eq : cpu init i = cpu (LinkedBlock.entry s i pc xs) i := TranslatedBlock.cpu_put ..
  have left : code init i = xs := TranslatedBlock.code_put ..
  obtain ⟨u, graph, _, same, rest⟩ := (simulation p pt i g).sound_steps path
    (s₂ := LinkedBlock.entry s i pc xs) ⟨good, eq.symm, by rw [left]; exact LinkedBlock.code_install ..⟩
  have idTrace : ∀ tr, mapTrace some tr = tr := by
    intro tr
    induction tr <;> simp_all only [mapTrace]
  rw [idTrace] at graph
  obtain ⟨seen, visits⟩ := fetches good path
  have initial : tlb init i = cache := TranslatedBlock.tlb_put ..
  exact ⟨⟨seen, visits, initial ▸ visits.filled⟩, u, graph, same, rest⟩

open Solver.Machine.Image Solver.Binary.Artifact

def Receipt (f : File) (table slot pc pa n : Nat) (xs : Block) : Prop :=
  TranslatedBlock.ImageReceipt (Runs pc pa xs) f table slot pc pa n xs

theorem replay {f : File} {vi pi : Image} {v r : Mapping} {table slot n : Nat} {xs : Block}
    (virt : parse f.bytes false = some vi) (phys : parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (sym : f.function table slot pc n = true)
    (ext : v.base ≤ pc ∧ pc+n ≤ v.base+v.len ∧ r.base ≤ pa ∧ pa+n ≤ r.base+r.len ∧
      v.off + (pc-v.base) = r.off + (pa-r.base) ∧ pc < 2^64 ∧ pa+n ≤ 2^64 ∧ xs.flatten.length = n)
    (slice : (f.slice (v.off + (pc-v.base)) n).map UInt8.toBitVec = xs.flatten)
    (ok : LinkedGraph.accept pc xs = true) : Receipt f table slot pc pa n xs := by
  exact TranslatedBlock.replayImage virt phys vv vm pv pm sym ext slice
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2)
    (fun _ _ => runs ok)

end Solver.EndToEnd.TranslatedGraph
