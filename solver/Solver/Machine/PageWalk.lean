import Solver.Machine.Privilege

/-! Four-level long-mode page walk over concrete physical memory. The walk
produces the `PageTable` views that the translation cache and the privilege
projection consume, so a page-table store changes what a later miss returns.

Physical addresses are at most 52 bits wide; narrower implementations reserve
further bits which are not checked here. Five-level paging, protection keys,
shadow-stack pages and accessed/dirty updates are not modeled. -/
namespace Solver.Machine.PageWalk
open Solver.Core

/-- Little-endian table entry at a physical address. -/
def read64 (m : PhysicalMemory) (a : Nat) : Nat :=
  (List.range 8).foldr (fun i n => (m (a + i).toUInt64).toNat + 256 * n) 0

theorem read64_congr {m m' : PhysicalMemory} {a : Nat}
    (same : ∀ i < 8, m' (a + i).toUInt64 = m (a + i).toUInt64) :
    read64 m' a = read64 m a := by
  have h : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  simp only [read64, h, List.foldr_cons, List.foldr_nil]
  rw [same 0 (by omega), same 1 (by omega), same 2 (by omega), same 3 (by omega),
    same 4 (by omega), same 5 (by omega), same 6 (by omega), same 7 (by omega)]

def bit (e k : Nat) : Bool := e / 2 ^ k % 2 == 1

/-- Bits 12 through 51 of an entry or of CR3. -/
def frame (e : Nat) : Nat := e / 4096 % 2 ^ 40 * 4096

/-- Bytes covered by a leaf at a level: 4 KiB, 2 MiB or 1 GiB. -/
def span (level : Nat) : Nat := 2 ^ (12 + 9 * level)

/-- Rights are the conjunction over every level of the walk. -/
structure Rights where
  write : Bool
  user : Bool
  exec : Bool
  deriving DecidableEq, Repr

def Rights.narrow (r : Rights) (e : Nat) : Rights :=
  ⟨r.write && bit e 1, r.user && bit e 2, r.exec && !bit e 63⟩

inductive Entry where
  | fault
  | table (base : Nat)
  | leaf (base : Nat)
  deriving DecidableEq, Repr

/-- Level 3 is the root. A clear present bit or a set reserved bit faults. -/
def decode (nxe : Bool) (level e : Nat) : Entry :=
  if !bit e 0 || (!nxe && bit e 63) then .fault
  else if level = 0 then .leaf (frame e)
  else if !bit e 7 then .table (frame e)
  else if level < 3 ∧ e / 2 ^ 13 % 2 ^ (9 * level - 1) = 0 then
    .leaf (frame e / span level * span level)
  else .fault

structure Leaf where
  base : Nat
  level : Nat
  rights : Rights
  deriving DecidableEq, Repr

def slot (va level base : Nat) : Nat := base + 8 * (va / span level % 512)

def descend (m : PhysicalMemory) (nxe : Bool) (va : Nat) :
    Nat → Nat → Rights → Option Leaf
  | 0, base, r =>
    let e := read64 m (slot va 0 base)
    match decode nxe 0 e with
    | .leaf b => some ⟨b, 0, r.narrow e⟩
    | _ => none
  | level + 1, base, r =>
    let e := read64 m (slot va (level + 1) base)
    match decode nxe (level + 1) e with
    | .leaf b => some ⟨b, level + 1, r.narrow e⟩
    | .table b => descend m nxe va level b (r.narrow e)
    | .fault => none

/-- Physical addresses of the entries a walk reads, including a faulting one. -/
def visited (m : PhysicalMemory) (nxe : Bool) (va : Nat) : Nat → Nat → List Nat
  | 0, base => [slot va 0 base]
  | level + 1, base =>
    let a := slot va (level + 1) base
    a :: match decode nxe (level + 1) (read64 m a) with
      | .table b => visited m nxe va level b
      | _ => []

def canonical (va : Nat) : Bool := va / 2 ^ 47 == 0 || va / 2 ^ 47 == 2 ^ 17 - 1

def walk (m : PhysicalMemory) (nxe : Bool) (cr3 va : Nat) : Option Leaf :=
  if canonical va then descend m nxe va 3 (frame cr3) ⟨true, true, true⟩ else none

structure Control where
  wp : Bool
  nxe : Bool
  smep : Bool
  smap : Bool
  ac : Bool

inductive Access where
  | read | write | fetch
  deriving DecidableEq, Repr

def permits (c : Control) (user : Bool) (a : Access) (r : Rights) : Bool :=
  if user then
    r.user && match a with
      | .read => true
      | .write => r.write
      | .fetch => r.exec
  else match a with
    | .read => !(c.smap && r.user && !c.ac)
    | .write => (r.write || !c.wp) && !(c.smap && r.user && !c.ac)
    | .fetch => r.exec && !(c.smep && r.user)

def physical (l : Leaf) (va : Nat) : PhysAddr := (l.base + va % span l.level).toUInt64

/-- The byte-granular translation one class of access observes. A cache must
not be shared between classes with different rights. -/
def table (c : Control) (m : PhysicalMemory) (cr3 : Nat) (user : Bool) (a : Access) :
    PageTable := fun v => do
  let l ← walk m c.nxe cr3 v.addr.toNat
  if permits c user a l.rights then some (physical l v.addr.toNat) else none

theorem descend_congr {m m' : PhysicalMemory} {nxe : Bool} {va level base : Nat} {r : Rights}
    (same : ∀ a ∈ visited m nxe va level base, read64 m' a = read64 m a) :
    descend m' nxe va level base r = descend m nxe va level base r := by
  induction level generalizing base r with
  | zero =>
    have h := same (slot va 0 base) (by simp [visited])
    simp only [descend, h]
  | succ level ih =>
    have h := same (slot va (level + 1) base) (by simp [visited])
    simp only [descend, h]
    cases d : decode nxe (level + 1) (read64 m (slot va (level + 1) base)) with
    | fault => rfl
    | leaf b => rfl
    | table b => exact ih fun a mem => same a (by simp [visited, d, mem])

/-- Stores that miss every consulted entry leave the translation unchanged. -/
theorem table_frame {c : Control} {m m' : PhysicalMemory} {cr3 : Nat} {user : Bool}
    {a : Access} {v : CpuVA}
    (same : ∀ e ∈ visited m c.nxe v.addr.toNat 3 (frame cr3), ∀ i < 8,
      m' (e + i).toUInt64 = m (e + i).toUInt64) :
    table c m' cr3 user a v = table c m cr3 user a v := by
  have h : walk m' c.nxe cr3 v.addr.toNat = walk m c.nxe cr3 v.addr.toNat := by
    unfold walk
    rw [descend_congr fun e mem => read64_congr (same e mem)]
  simp only [table, h]

/-- A root entry that is not present unmaps the address for every access. -/
theorem table_unmapped {c : Control} {m : PhysicalMemory} {cr3 : Nat} {v : CpuVA}
    (absent : bit (read64 m (slot v.addr.toNat 3 (frame cr3))) 0 = false)
    (user : Bool) (a : Access) : table c m cr3 user a v = none := by
  have h : walk m c.nxe cr3 v.addr.toNat = none := by
    simp [walk, descend, decode, absent]
  simp [table, h]

/-- After the root entry is cleared in memory, acknowledged shootdowns of all
holders leave no CPU with a translation. -/
theorem unmap_shootdown {c : Control} {m : PhysicalMemory} {cr3 : Nat} {v : CpuVA}
    (absent : bit (read64 m (slot v.addr.toNat 3 (frame cr3))) 0 = false)
    (user : Bool) (a : Access) (cache : CpuId → Tlb) (ack : CpuId → Bool)
    (covered : ∀ i, cache i v ≠ none → ack i = true) (i : CpuId) :
    (MMU.translate (table c m cr3 user a) (MMU.shootdown cache ack v i) v).1 = none :=
  MMU.no_stale_translation_after_reclaim (table c m cr3 user a) cache ack v
    (show MMU.walk (table c m cr3 user a) v = none from table_unmapped absent user a) covered i

/-- The privilege projection built from one concrete root. -/
def space (c : Control) (m : PhysicalMemory) (cr3 : Nat) : Privilege.Space where
  kernel v := (walk m c.nxe cr3 v.addr.toNat).map (physical · v.addr.toNat)
  permitted v := (table c m cr3 true .read v).isSome

theorem space_user (c : Control) (m : PhysicalMemory) (cr3 : Nat) :
    (space c m cr3).user = table c m cr3 true .read := by
  funext v
  cases h : walk m c.nxe cr3 v.addr.toNat with
  | none => simp [Privilege.Space.user, Privilege.Space.restrict, space, table, h]
  | some l =>
    cases p : permits c true .read l.rights <;>
      simp [Privilege.Space.user, Privilege.Space.restrict, space, table, h, p]

/-- All addresses of one 4 KiB page take the same walk. -/
theorem walk_page {m : PhysicalMemory} {nxe : Bool} {cr3 va va' : Nat}
    (page : va' / 4096 = va / 4096) : walk m nxe cr3 va' = walk m nxe cr3 va := by
  have high (k : Nat) : va' / 2 ^ (12 + k) = va / 2 ^ (12 + k) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      show 2 ^ 12 = 4096 from rfl, page]
  have slots (level base : Nat) : slot va' level base = slot va level base := by
    simp only [slot, span, high]
  have same (level base : Nat) (r : Rights) :
      descend m nxe va' level base r = descend m nxe va level base r := by
    induction level generalizing base r with
    | zero => simp only [descend, slots]
    | succ level ih => simp only [descend, slots, ih]
  have top : va' / 2 ^ 47 = va / 2 ^ 47 := high 35
  simp only [walk, canonical, top, same]
  rfl

end Solver.Machine.PageWalk
