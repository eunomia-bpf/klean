import Solver.Machine.Relocation

/-! Text installed by a boot-time x86 alternative table.

A table in the image lists, per code site, replacement instructions guarded by
processor features. The patcher rewrites every listed site once: it copies the
last eligible replacement (or keeps the linked bytes), pads with `0x90`, adjusts
a relative branch, and merges trailing one-byte NOPs. The record layout, the
inversion bit and the NOP table are inputs. Replacements that are not one of the
recognized instruction forms are refused. -/
namespace Solver.Machine.Alternative

open Solver.Core
open Solver.Machine.Image Solver.Machine.Relocation

/-- Field offsets of one record and the padding convention of the patcher. Both
    address fields are signed 32-bit offsets from the field itself. -/
structure Layout where
  stride : Nat
  siteAt : Nat
  replAt : Nat
  featureAt : Nat
  flagsAt : Nat
  siteLenAt : Nat
  replLenAt : Nat
  invert : Nat
  /-- The entry at index `n` is the `n + 1` byte NOP. -/
  nops : List (List UInt8)

structure Record where
  site : Nat
  repl : Nat
  feature : Nat
  flags : Nat
  siteLen : Nat
  replLen : Nat
  deriving Repr, DecidableEq

def signed (bits v : Nat) : Int :=
  if v < 2 ^ (bits - 1) then v else (v : Int) - 2 ^ bits

private def field (img : Image) (a n : Nat) : Option Nat :=
  (window img (fun _ => true) a n).map number

private def target (img : Image) (a : Nat) : Option Nat :=
  (field img a 4).bind fun v =>
    let t := (a : Int) + signed 32 v
    if 0 ≤ t then some t.toNat else none

def record (l : Layout) (img : Image) (at_ : Nat) : Option Record := do
  let site ← target img (at_ + l.siteAt)
  let repl ← target img (at_ + l.replAt)
  let feature ← field img (at_ + l.featureAt) 2
  let flags ← field img (at_ + l.flagsAt) 2
  let siteLen ← field img (at_ + l.siteLenAt) 1
  let replLen ← field img (at_ + l.replLenAt) 1
  some ⟨site, repl, feature, flags, siteLen, replLen⟩

/-- The `count` records of the table at `table`. -/
def read (l : Layout) (img : Image) (table count : Nat) : Option (List Record) :=
  (List.range count).mapM fun i => record l img (table + i * l.stride)

/-- Consecutive records for one address are patched together. -/
structure Group where
  site : Nat
  len : Nat
  records : List Record
  deriving Repr

def group : List Record → List Group
  | [] => []
  | r :: rest =>
    match group rest with
    | g :: gs =>
      if r.site = g.site then ⟨g.site, max r.siteLen g.len, r :: g.records⟩ :: gs
      else ⟨r.site, r.siteLen, [r]⟩ :: g :: gs
    | [] => [⟨r.site, r.siteLen, [r]⟩]

/-- The patcher keeps the last record whose feature test passes. -/
def selected (l : Layout) (features : Nat → Bool) (g : Group) : Option Record :=
  g.records.reverse.find? fun r => features r.feature != (r.flags &&& l.invert != 0)

/-! ### Recognized instructions -/

private def rex (b : UInt8) : Bool := 0x40 ≤ b && b ≤ 0x4f

private def registerForm (m : UInt8) : Bool := 0xc0 ≤ m

/-- Length of a leading instruction without any instruction-relative operand. -/
def fixedLength : List UInt8 → Option Nat
  | 0x0f :: 0x31 :: _ => some 2
  | 0x0f :: op :: m :: _ =>
    if (op == 0x01 || op == 0xae) && registerForm m then some 3 else none
  | 0xf3 :: p :: a :: b :: rest =>
    if rex p then
      match rest with
      | m :: _ => if a == 0x0f && b == 0xb8 && registerForm m then some 5 else none
      | [] => none
    else if p == 0x0f && a == 0xb8 && registerForm b then some 4 else none
  | p :: op :: rest =>
    if (p == 0x48 || p == 0x49) && 0xb8 ≤ op && op ≤ 0xbf then
      if 8 ≤ rest.length then some 10 else none
    else if rex p then
      match rest with
      | m :: _ => if (op == 0xf6 || op == 0xf7) && 0xd0 ≤ m then some 3 else none
      | [] => none
    else if (p == 0xf6 || p == 0xf7) && 0xd0 ≤ op then some 2 else none
  | _ => none

/-- Length of a leading instruction that may stay at its linked address. A jump
    to the next instruction counts as a NOP to the patcher and is refused. -/
def headLength : List UInt8 → Option Nat
  | 0xe8 :: rest => if 4 ≤ rest.length then some 5 else none
  | 0xe9 :: rest =>
    if 4 ≤ rest.length && (rest.take 4).any (· != 0) then some 5 else none
  | 0xeb :: d :: _ => if d != 0 then some 2 else none
  | bs => fixedLength bs

/-- One NOP of `n` bytes from the table; longer runs are refused. -/
def nop (l : Layout) : Nat → Option (List UInt8)
  | 0 => some []
  | n + 1 => (l.nops[n]?).bind fun bs => if bs.length = n + 1 then some bs else none

/-- Merge the one-byte padding after at most one recognized instruction. -/
def tidy (l : Layout) (bs : List UInt8) : Option (List UInt8) :=
  if bs.all (· == 0x90) then nop l bs.length
  else (headLength bs).bind fun n =>
    let rest := bs.drop n
    if rest.all (· == 0x90) then (nop l rest.length).map (bs.take n ++ ·) else none

private def le32 (v : Int) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofNat ((v % 2 ^ 32).toNat / 256 ^ i)

private def fits (bits : Nat) (v : Int) : Bool :=
  decide (-(2 ^ (bits - 1) : Int) ≤ v) && decide (v < 2 ^ (bits - 1))

/-- Move one replacement instruction from `repl` to `site`. A near call or jump
    must leave the replacement; a near jump shrinks when the new offset allows. -/
def moved (site repl : Nat) (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | [] => some []
  | [op, a, b, c, d] =>
    if op == 0xe8 || op == 0xe9 then
      let rel := signed 32 (number [a, b, c, d])
      let dest := (repl : Int) + 5 + rel
      let new := rel + repl - site
      if (decide (dest < repl) || decide ((repl : Int) + 5 < dest)) && fits 32 new then
        if op == 0xe9 && new + 3 == 0 then none
        else if op == 0xe9 && fits 8 (new + 3) then
          some [0xeb, UInt8.ofNat ((new + 3) % 256).toNat, 0xcc, 0xcc, 0xcc]
        else some (op :: le32 new)
      else none
    else if fixedLength bs == some bs.length then some bs else none
  | bs => if fixedLength bs == some bs.length then some bs else none

/-! ### Installing a table -/

/-- The bytes the patcher leaves at a group's site. -/
def installed (l : Layout) (features : Nat → Bool) (img : Image) (g : Group) :
    Option (List UInt8) :=
  match selected l features g with
  | none => (window img (fun _ => true) g.site g.len).bind (tidy l)
  | some r =>
    if r.flags &&& l.invert == r.flags && decide (r.replLen ≤ g.len) then
      (window img (fun _ => true) r.repl r.replLen).bind fun code =>
        (moved g.site r.repl code).bind fun code =>
          let pad := g.len - code.length
          (nop l pad).map (code ++ ·)
    else none

def overlaps (a n b m : Nat) : Bool := decide (a < b + m) && decide (b < a + n)

/-- No other group writes the site or the selected replacement of `g`. -/
def alone (l : Layout) (features : Nat → Bool) (gs : List Group) (g : Group) : Bool :=
  (gs.filter fun h => overlaps h.site h.len g.site g.len).length == 1 &&
  match selected l features g with
  | none => true
  | some r => gs.all fun h => !overlaps h.site h.len r.repl r.replLen

def fix? (l : Layout) (features : Nat → Bool) (img : Image) (gs : List Group) (g : Group) :
    Option Fix :=
  if alone l features gs g then
    (installed l features img g).bind fun bs =>
      if bs.length = g.len then some ⟨g.site, bs⟩ else none
  else none

/-- The groups that can write into one of the windows `(address, length)`. -/
def relevant (windows : List (Nat × Nat)) (gs : List Group) : List Group :=
  gs.filter fun g => windows.any fun w => overlaps g.site g.len w.1 w.2

/-- Resolve every group that touches a window. Other groups stay unresolved. -/
def install (l : Layout) (features : Nat → Bool) (img : Image) (rs : List Record)
    (windows : List (Nat × Nat)) : Option (List Fix) :=
  let gs := group rs
  ((relevant windows gs).mapM (fix? l features img gs)).bind fun fs =>
    if admissible img fs then some fs else none

theorem install_admissible {l : Layout} {features : Nat → Bool} {img : Image}
    {rs : List Record} {windows : List (Nat × Nat)} {fs : List Fix}
    (h : install l features img rs windows = some fs) : admissible img fs = true := by
  unfold install at h
  obtain ⟨xs, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; assumption
  · contradiction

/-- Writes elsewhere in the table do not change a byte that none of them covers. -/
theorem touched_frame (fs rest : List Fix) (a : Nat) (miss : ∀ f ∈ rest, f.at a = none) :
    touched (fs ++ rest) a = touched fs a := by
  have none_ : rest.findSome? (·.at a) = none := List.findSome?_eq_none_iff.mpr miss
  simp [touched, List.findSome?_append, none_]

/-! ### Replayed text -/

/-- Each cut `(address, bytes)` reads back from the patched image. -/
def holds (img : Image) (fs : List Fix) (cuts : List (Nat × List UInt8)) : Bool :=
  admissible img fs && cuts.all fun c =>
    window (patch img fs) (fun _ => true) c.1 c.2.length == some c.2

private theorem fetch_window {img : Image} {m : PhysicalMemory} (loaded : Loaded img m) :
    ∀ (bs : List UInt8) (a : Nat), window img (fun _ => true) a bs.length = some bs →
      fetch m a bs.length = bs := by
  intro bs
  induction bs with
  | nil => intros; rfl
  | cons b rest ih =>
    intro a h
    simp only [List.length_cons, window] at h
    obtain ⟨x, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, later, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have byte := loaded.sealed (fun _ => true) a b first
    simp only [List.length_cons, fetch, byte, ih (a + 1) later]

/-- Loading the patched image establishes every checked cut. -/
theorem holds_loaded {img : Image} {fs : List Fix} {cuts : List (Nat × List UInt8)}
    (h : holds img fs cuts = true) (before : PhysicalMemory) :
    ∀ c ∈ cuts, fetch (load (patch img fs) before) c.1 c.2.length = c.2 := by
  intro c member
  obtain ⟨ok, all⟩ := Bool.and_eq_true_iff.mp h
  have image := ok
  simp only [admissible, Bool.and_eq_true] at image
  exact fetch_window (load_loaded (patch_check image.1.1 fs) before) c.2 c.1
    (eq_of_beq (List.all_eq_true.mp all c member))

end Solver.Machine.Alternative
