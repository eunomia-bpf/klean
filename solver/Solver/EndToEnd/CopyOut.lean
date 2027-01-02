import Solver.EndToEnd.UserCopy
import Solver.EndToEnd.TranslatedPort

/-! A buffer copied from a source window and then sent byte by byte to a port.
The copy and the port exchanges run in separate machines which are linked by
equal physical memory. Control transfer between the two sites, the system call
entry and return, and interference from other agents are not covered. -/
namespace Solver.EndToEnd.CopyOut
open Solver.Core Solver.Machine Solver.Machine.Image Solver.Binary.Artifact
open Solver.Machine.Arch.X86.PortIO
open Solver.Certificate.LinkedPort (System)
open TranslatedPort (byteOut cache output Live Sink Calls buffer sample)

/-- The bytes of the source window, through its effective translations. -/
def source (q : UserCopy.Request) (m : PhysicalMemory) (n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun j => (q.src.resolve j).map m

/-- The sender reads at `a` the physical bytes which the copy wrote. Its
tables, cache and access policy may differ from those of the copy. -/
def Alias (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool) (c : Machine.Tlb) (a : Nat)
    (w : UserCopy.Window) (n : Nat) : Prop :=
  a + n ≤ 2^64 ∧ ∀ j < n, ∀ b, w.resolve j = some b →
    (MMU.translate pt c ⟨(a+j).toUInt64⟩).1 = some b ∧ allow (a+j).toUInt64 b = true

private theorem mapM_congr {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem mapM_total {α β : Type} {f : α → Option β} {l : List α}
    (h : ∀ x ∈ l, (f x).isSome) : ∃ ys, l.mapM f = some ys ∧ ys.length = l.length := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys, len⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys], by simp [len]⟩

/-- A successful iteration witnesses a readable source byte, including
when the copy stops early. No sender translation is needed here. -/
theorem completed_prefix {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}
    (ok : UserCopy.Exact q m n r) :
    ∃ bs, source q m r.done = some bs ∧ bs.length = r.done := by
  obtain ⟨bs, read, size⟩ := mapM_total (l := List.range r.done)
    (f := fun j => (q.src.resolve j).map m) fun j hj => by
      obtain ⟨_, _, hit, _⟩ := ok.copied j (List.mem_range.mp hj)
      simp [hit]
  exact ⟨bs, read, size.trans (List.length_range ..)⟩

/-- Even on a fault, a sender aliasing just the completed part reads the
original source prefix. No mapping for the denied byte is required. -/
theorem buffered_prefix {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}
    (ok : UserCopy.Exact q m n r)
    {pt : PageTable} {allow : VirtAddr → PhysAddr → Bool} {c : Machine.Tlb} {a : Nat}
    (alias : Alias pt allow c a q.dst r.done) :
    buffer pt allow r.ram c a r.done = source q m r.done := by
  refine mapM_congr fun j hj => ?_
  have lt := List.mem_range.mp hj
  obtain ⟨u, v, hu, hv, byte⟩ := ok.copied j lt
  obtain ⟨hit, permit⟩ := alias.2 j lt v hv
  have small : a + j < 2^64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt a) alias.1
  simp only [sample, hit, permit, hu, Option.map_some]
  simp [small, byte, guard]

/-- A complete copy makes the sender's buffer equal to the original source. -/
theorem buffered {q : UserCopy.Request} {m : PhysicalMemory} {n : Nat} {r : UserCopy.Result}
    (ok : UserCopy.Exact q m n r)
    (mapped : ∀ j < n, (q.src.resolve j).isSome ∧ (q.dst.resolve j).isSome)
    {pt : PageTable} {allow : VirtAddr → PhysAddr → Bool} {c : Machine.Tlb} {a : Nat}
    (alias : Alias pt allow c a q.dst n) :
    buffer pt allow r.ram c a n = source q m n := by
  have done := (ok.complete mapped).2
  rw [← done] at alias ⊢
  exact buffered_prefix ok alias

/-- For a loaded image `m`: a copy which avoids the checked instructions and
the exception record completes, and the port then observes exactly the source
bytes of the memory before the copy, in order. -/
def Certified (site : UserCopy.Site) (pc pa : Nat) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : Memory.State p .sc) (i : CpuId) (q : UserCopy.Request) (n : Nat),
    s.memory = m → n < 2^64 → UserCopy.Safe q n →
    (∀ j < n, (q.src.resolve j).isSome ∧ (q.dst.resolve j).isSome) →
    UserCopy.Protected q n site.text 2 → UserCopy.Protected q n site.record 12 →
    UserCopy.Protected q n pa 1 →
    let r := UserCopy.run q m n
    ∃ bs, source q m n = some bs ∧ bs.length = n ∧
      (∃ tr, Steps (Memory.semantics p .sc) s tr { s with memory := r.ram } ∧
        tr.length = 2 * n) ∧
      ∀ (P : Platform) (z : System P) (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool)
        (cfg : DeviceConfig) (d : Nat) (port : UInt16) (a : Nat),
        z.memory = r.ram → Live pt z i pc pa → Sink cfg port →
        Alias pt allow (cache z i) a q.dst n →
        ∀ out : Trace, out.length = n →
          (Calls pt allow cfg i d pc port a z out ↔ out = bs.map (output i port))

theorem certified {site : UserCopy.Site} {pc pa : Nat} {m : PhysicalMemory}
    (copy : UserCopy.Verified site m) (small : pc < 2^64) (out : fetch m pa 1 = [0xee]) :
    Certified site pc pa m := by
  intro p s i q n mem fit safe mapped text table sender r
  obtain ⟨ok, ⟨tr, path, len⟩, _⟩ := copy p s i q n mem fit safe text table
  obtain ⟨bs, read, size⟩ := completed_prefix ok
  rw [(ok.complete mapped).2] at read size
  refine ⟨bs, read, size, ⟨tr, path, by rw [len, (ok.complete mapped).2]⟩, ?_⟩
  intro P z pt allow cfg d port a same live sink alias trace count
  have dec : Certificate.LinkedPort.decode (fetch z.memory pa 1) = some byteOut := by
    rw [same, UserCopy.preserved ok sender, out]
    rfl
  rw [TranslatedPort.stream live small dec sink, count, same, buffered ok mapped alias,
    read, Option.map_some, Option.some.injEq, eq_comm]

/-- Compose the two receipts of one ELF file. Both are read from its single
physical load image. The data of the source buffer is arbitrary. -/
theorem replay {f : File} {site : UserCopy.Site} {pc pa : Nat}
    (copy : UserCopy.Receipt f site)
    (out : TranslatedPort.Receipt f pc pa [0xee] byteOut) (small : pc < 2^64) :
    ∃ img, parse f.bytes true = some img ∧ ∀ prior, Certified site pc pa (load img prior) := by
  obtain ⟨_, _, img, _, parsed, copied⟩ := copy
  obtain ⟨_, _, img', _, parsed', sent⟩ := out
  obtain rfl : img = img' := Option.some.inj (parsed.symm.trans parsed')
  exact ⟨img, parsed, fun prior =>
    certified (copied prior).2.2.2 small (sent prior).2.1.1⟩

end Solver.EndToEnd.CopyOut
