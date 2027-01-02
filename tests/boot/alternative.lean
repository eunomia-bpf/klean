import Solver.Machine.Alternative

/-! Boot-selected text from a small alternative table: replacement, relocation,
NOP merging, unchanged selections and the refused cases. -/
namespace AlternativeCheck
open Solver.Core Solver.Machine Solver.Machine.Alternative Solver.Machine.Image

def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

def layout : Layout := ⟨14, 0, 4, 8, 10, 12, 13, 1,
  [[0x90], [0x66, 0x90], [0x0f, 0x1f, 0x00], [0x0f, 0x1f, 0x40, 0x00],
   [0x0f, 0x1f, 0x44, 0x00, 0x00]]⟩

/-- A record stored at `at_`. -/
def entry (at_ site repl feature flags siteLen replLen : Nat) : List UInt8 :=
  word 4 ((site + 2 ^ 32 - at_) % 2 ^ 32) ++ word 4 ((repl + 2 ^ 32 - at_ - 4) % 2 ^ 32) ++
  word 2 feature ++ word 2 flags ++ word 1 siteLen ++ word 1 replLen

/-- Sites at `0x1000`, replacements at `0x1020`, the table at `0x1030`. -/
def code (flags : Nat) : List UInt8 :=
  [0x90, 0x90, 0x90, 0x90, 0x90] ++ [0x90, 0x90] ++ [0xe9, 0x54, 0, 0, 0] ++
  [0x90, 0x90, 0x90, 0x90, 0x90] ++ List.replicate 15 0xcc ++
  [0xe8, 0x5b, 0, 0, 0] ++ [0xf7, 0xf6] ++ [0xe9, 0x34, 0, 0, 0] ++ List.replicate 4 0xcc ++
  entry 0x1030 0x1000 0x1020 1 flags 5 5 ++ entry 0x103e 0x1005 0x1025 2 0 2 2 ++
  entry 0x104c 0x1007 0x1025 3 0 5 0 ++ entry 0x105a 0x100c 0x1027 4 0 5 5

def elf (flags : Nat) : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 0 ++ word 4 1 ++ word 8 0x1000 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 5 ++ word 8 120 ++ word 8 0x1000 ++ word 8 0x1000 ++
    word 8 (code flags).length ++ word 8 (code flags).length ++ word 8 1 ++
    code flags : List UInt8).toArray⟩

def img (flags : Nat := 0) : Image := (parse (elf flags) false).getD ⟨0, []⟩

def records (flags : Nat := 0) : List Record := (read layout (img flags) 0x1030 4).getD []

def run (on : List Nat) (flags : Nat := 0) : Option (List (List UInt8)) :=
  (install layout (on.contains ·) (img flags) (records flags) [(0x1000, 17)]).map
    (·.map (·.bytes))

example : (records).map (·.site) = [0x1000, 0x1005, 0x1007, 0x100c] := by decide +kernel

/-- Unselected sites are still rewritten: one-byte padding becomes one NOP. -/
example : run [] = some [[0x0f, 0x1f, 0x44, 0, 0], [0x66, 0x90], [0xe9, 0x54, 0, 0, 0],
    [0x0f, 0x1f, 0x44, 0, 0]] := by decide +kernel

/-- A call is relocated, a register instruction copied, an empty replacement
    erases a jump and a near jump is shortened. -/
example : run [1, 2, 3, 4] = some [[0xe8, 0x7b, 0, 0, 0], [0xf7, 0xf6],
    [0x0f, 0x1f, 0x44, 0, 0], [0xeb, 0x52, 0xcc, 0xcc, 0xcc]] := by decide +kernel

/-- `invert` selects when the feature is absent. -/
example : run [2] 1 = some [[0xe8, 0x7b, 0, 0, 0], [0xf7, 0xf6], [0xe9, 0x54, 0, 0, 0],
    [0x0f, 0x1f, 0x44, 0, 0]] := by decide +kernel

/-- An unmodelled flag on the selected record is refused. -/
example : run [1] 2 = none := by decide +kernel

/-- A window away from the refused site still resolves. -/
example : ((install layout ([1].contains ·) (img 2) (records 2) [(0x1005, 2)]).map
    (·.map (·.site))) = some [0x1005] := by decide +kernel

/-- Two records writing the same bytes are refused. -/
example : install layout (fun _ => false) img
    [⟨0x1000, 0x1020, 1, 0, 5, 5⟩, ⟨0x1002, 0x1025, 2, 0, 2, 2⟩] [(0x1000, 5)] = none := by
  decide +kernel

def selectedFixes : List Relocation.Fix :=
  (install layout ([2].contains ·) img records [(0x1005, 2)]).getD []

def installedCuts : List (Nat × List UInt8) := [(0x1005, [0xf7, 0xf6])]

/-- The selected text holds after loading the patched image. -/
example (before : PhysicalMemory) :
    fetch (load (Relocation.patch img selectedFixes) before) 0x1005 2 = [0xf7, 0xf6] :=
  holds_loaded (cuts := installedCuts) (by decide +kernel) before (0x1005, [0xf7, 0xf6])
    (List.mem_singleton_self _)

/-- Linked bytes are stale once the selection replaces them. -/
example : holds img selectedFixes [(0x1005, [0x90, 0x90])] = false := by decide +kernel

/-- A jump to the next instruction is a NOP to the patcher: not modelled. -/
example : tidy layout [0xeb, 0, 0x90] = none := by decide +kernel
example : tidy layout [0xe9, 0, 0, 0, 0] = none := by decide +kernel
example : moved 0x1000 0x1020 [0xe9, 0xdd, 0xff, 0xff, 0xff] = none := by decide +kernel

/-- An unknown instruction and a branch into its own replacement are refused. -/
example : tidy layout [0xcc, 0x90] = none := by decide +kernel
example : moved 0x1000 0x1020 [0xe8, 0xfd, 0xff, 0xff, 0xff] = none := by decide +kernel

end AlternativeCheck
