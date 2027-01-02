import Solver.Certificate.CounterSchedule
import Solver.EndToEnd.LinkedCounter

/-! Instantiate the schedule proof with the guarded x86 counter checks. -/
namespace CounterReplay
open Solver.Binary Solver.Certificate.CounterSchedule Solver.Machine.Arch.X86 X86
open Solver.EndToEnd.LinkedCounter.Fast

def classifyStep (slot base : Val) (b : Slice) (x : Arch) : Option Change := do
  if writes slot base .inc b x then return .up
  if writes slot base .dec b x then return .down
  if b.bytes == [0x9c] then
    guard (apart (base + slot) .q (x.isa.regs.get .rsp - 8))
    return .same
  if b.bytes == [0xfa] || b.bytes == [0xfb] then return .same
  let act ← decodeAs classify Action.op b.bytes
  guard (safe (base + slot) x.isa b.bytes.length act)
  return .same

def step (slot base : Val) (b : Slice) (x : Arch) : Option (Change × Arch) := do
  guard (atPC x b)
  let k ← classifyStep slot base b x
  let y ← tick b.bytes x
  return (k, y)

private theorem user_tick {bs : List UInt8} {x : Arch} {ins : Instr}
    (live : x.isa.stopped = false) (dec : decode bs = some (.user ins)) :
    tick bs x = some (retire x (X86.step ins x.isa)) := by
  have noPush : bs ≠ [0x9c] := by rintro rfl; change none = some _ at dec; contradiction
  have noCli : bs ≠ [0xfa] := by rintro rfl; change none = some _ at dec; contradiction
  have noSti : bs ≠ [0xfb] := by rintro rfl; change none = some _ at dec; contradiction
  simp [tick, live, noPush, noCli, noSti, dec, guard]

private theorem update_tick {slot base b x k y} (ok : writes slot base k b x = true)
    (kind : k = .inc ∨ k = .dec) (run : tick b.bytes x = some y) :
    y = retire x (adjust k b.bytes.length (base + slot) x.isa) := by
  simp only [writes, atPC, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨live, pc⟩, gs⟩, dec⟩ := ok
  have eq : x.isa.rip + BitVec.ofNat 64 b.bytes.length + dest b slot = slot := by
    rw [dest, ← pc, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [user_tick live dec, unit_step _ live _ _ kind, eq, gs] at run
  exact (Option.some.inj run).symm

private theorem sound {slot base b x k y} (ok : step slot base b x = some (k, y)) :
    x.isa.rip.toNat = b.pc ∧ tick b.bytes x = some y ∧ Change.effect (base + slot) x y k := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_, here, _, tag, _, run, rfl, rfl⟩ := ok
  have atpc := guarded here
  simp [atPC] at atpc
  refine ⟨atpc.2, run, ?_⟩
  unfold classifyStep at tag
  split at tag
  · next inc =>
    cases tag
    rw [update_tick inc (.inl rfl) run]
    exact rise _ _ _
  split at tag
  · next dec =>
    cases tag
    rw [update_tick dec (.inr rfl) run]
    refine ⟨fall_word _ _ _, ?_⟩
    change Value.isZero .q (Flags.subResult .q (word (base + slot) x) 1) =
      decide (Solver.EndToEnd.LinkedCounter.word (base + slot)
        (adjust .dec b.bytes.length (base + slot) x.isa) = 0)
    rw [fall_word]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.subResult, Value.isZero, word, Solver.EndToEnd.LinkedCounter.word]
    exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  split at tag
  · next push =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at tag
    obtain ⟨_, sep, rfl⟩ := tag
    simp [tick, beq_iff_eq.mp push, atpc.1] at run
    cases run
    exact frame _ _ (guarded sep)
  split at tag
  · next irq =>
    cases tag
    rcases Bool.or_eq_true_iff.mp irq with off | on
    · simp [tick, beq_iff_eq.mp off, atpc.1, guard] at run
      split at run
      · cases run; rfl
      · contradiction
    · simp [tick, beq_iff_eq.mp on, atpc.1, guard] at run
      split at run
      · cases run; rfl
      · contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at tag
  obtain ⟨act, dec, _, sep, rfl⟩ := tag
  obtain ⟨instr, legal⟩ := decodeAs_exact dec
  rw [user_tick atpc.1 instr] at run
  cases run
  exact safe_word atpc.1 legal (guarded sep)

def checked : Checker := ⟨step, sound⟩

end CounterReplay

/-! Small independent replays on the unmodified Linux 7.4 minimal image.
The sweep also discharges the image, symbol and fetch premises from the ELF.
Each example covers arbitrary admitted invocations and constructs the two
overlapping returns, including both ownership transfers. -/
namespace CounterExamples
open CounterReplay Solver.Binary Solver.Certificate.CounterSchedule
open Solver.Certificate.LinkedArray (Symbol)
open Solver.Machine.Image Klean.Flow X86

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def slot : Val := 0xffffffff8187d010

private def entry (pc : Val) (n : Val := 1) : Arch :=
  ⟨{ rip := pc, regs := { rsp := 65536, rdi := 0x100000, rsi := 0x200000, rdx := 0x300000,
                          rcx := 0x400000, r8 := 0x500000, r9 := 0x600000 },
     mem := Mem.empty.writeSize .q slot n }, .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩

namespace bp_constraints_unlock

private def fn : Symbol := ⟨"bp_constraints_unlock".toUTF8.data.toList, 57, 7126, 0xffffffff8118ada0, 88⟩
private def plan : Plan where
  front := layout 0xffffffff8118ada0
      [[0x48, 0x85, 0xff],
       [0x74, 0x32],
       [0x53],
       [0x48, 0x89, 0xfb]]
  inc := ⟨0xffffffff8118ada9, [0x65, 0x48, 0xff, 0x05, 0x5f, 0x22, 0x6f, 0x00]⟩
  body := layout 0xffffffff8118adb1
      [[0x83, 0x3d, 0x28, 0xa7, 0x50, 0x00, 0x00],
       [0x75, 0x29],
       [0x48, 0x8b, 0x05, 0x4f, 0xa7, 0x50, 0x00],
       [0x65, 0xff, 0x08]]
  dec := ⟨0xffffffff8118adc4, [0x65, 0x48, 0xff, 0x0d, 0x44, 0x22, 0x6f, 0x00]⟩
  test := ⟨0xffffffff8118adcc, [0x74, 0x23]⟩
  tail := layout 0xffffffff8118adce
      [[0x48, 0x89, 0xdf],
       [0x5b],
       [0xe9, 0x39, 0x7f, 0x17, 0x00]] ++
    layout 0xffffffff81302d10
      [[0xf3, 0x0f, 0x1e, 0xfa],
       [0x65, 0x48, 0x8b, 0x04, 0x25, 0x08, 0xd0, 0x87, 0x81],
       [0x31, 0xc9],
       [0xf0, 0x48, 0x0f, 0xb1, 0x0f],
       [0x75, 0x0a]]
  ret := ⟨0xffffffff81302d26, [0xc3]⟩
  targets := [⟨"mutex_unlock".toUTF8.data.toList, 57, 13761, 0xffffffff81302d10, 23⟩]

private def cfg : Cfg where
  n := 9
  entry := 0
  edges := [(0, 1), (0, 7), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5), (4, 6), (5, 6), (6, 8),
    (7, 8)]
  actions := [(1, "ban:pinned"), (1, "acq:pinned"), (4, "rel:pinned"), (8, "ret")]

private def inv : Inv := #[some [], some [], some ["pinned"], some ["pinned"], some ["pinned"],
    some [], some [], some [], some []]

example : names plan.code fn [] plan.targets = true := by decide +kernel

example {img : Image} (valid : check img = true)
    (fetch : ∀ m, Loaded img m → Bound plan.code m) :
    Interleaved img 0xffffffff8118ada0 slot checked plan cfg ⟨[0, 1, 2, 4], [6, 8]⟩ "pinned" :=
  interleaved (inv := inv) (witness := entry 0xffffffff8118ada0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) valid fetch

-- Jumping into an unnamed extent, or into the middle of the target, fails.
example : names plan.code fn [] [] = false := by decide +kernel
example : names plan.code fn [] [{ fn with addr := 0xffffffff81302d11 }] = false :=
  by decide +kernel
example : domain checked { plan with test := ⟨plan.test.pc, [0x75, 0x23]⟩ }
    0xffffffff8118ada0 slot (entry 0xffffffff8118ada0) = false := by decide +kernel

end bp_constraints_unlock

namespace perf_lock_task_context

private def fn : Symbol := ⟨"perf_lock_task_context".toUTF8.data.toList, 57, 6892, 0xffffffff81183be0, 236⟩
private def plan : Plan where
  front := layout 0xffffffff81183be0
      [[0x41, 0x57],
       [0x41, 0x56],
       [0x53],
       [0x48, 0x89, 0xf3],
       [0x9c],
       [0x58],
       [0xfa],
       [0x48, 0x89, 0x06]]
  inc := ⟨0xffffffff81183bee, [0x65, 0x48, 0xff, 0x05, 0x1a, 0x94, 0x6f, 0x00]⟩
  body := layout 0xffffffff81183bf6
      [[0x4c, 0x8b, 0xb7, 0x28, 0x07, 0x00, 0x00],
       [0x4d, 0x85, 0xf6],
       [0x0f, 0x84, 0x94, 0x00, 0x00, 0x00]] ++
    layout 0xffffffff81183c9a
      [[0x45, 0x31, 0xf6]]
  dec := ⟨0xffffffff81183c9d, [0x65, 0x48, 0xff, 0x0d, 0x6b, 0x93, 0x6f, 0x00]⟩
  test := ⟨0xffffffff81183ca5, [0x74, 0x15]⟩
  tail := layout 0xffffffff81183ca7
      [[0x4d, 0x85, 0xf6],
       [0x75, 0x07],
       [0xf6, 0x43, 0x01, 0x02],
       [0x74, 0x01]] ++
    layout 0xffffffff81183cb3
      [[0x4c, 0x89, 0xf0],
       [0x5b],
       [0x41, 0x5e],
       [0x41, 0x5f]]
  ret := ⟨0xffffffff81183cbb, [0xc3]⟩
  targets := []

private def cfg : Cfg where
  n := 21
  entry := 0
  edges := [(0, 1), (0, 15), (1, 2), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6), (5, 6),
    (6, 1), (6, 15), (7, 8), (7, 14), (8, 9), (8, 11), (9, 10), (9, 11), (10, 9), (10, 11),
    (11, 12), (11, 13), (12, 13), (13, 14), (13, 15), (14, 15), (15, 16), (15, 17), (16, 17),
    (17, 18), (17, 20), (18, 19), (18, 20), (19, 20)]
  actions := [(0, "ban:pinned"), (0, "acq:pinned"), (2, "rel:pinned"), (6, "ban:pinned"),
    (6, "acq:pinned"), (15, "rel:pinned"), (20, "ret")]

private def inv : Inv := #[some [], some ["pinned"], some ["pinned"], some [], some [], some [],
    some [], some ["pinned"], some ["pinned"], some ["pinned"], some ["pinned"], some
    ["pinned"], some ["pinned"], some ["pinned"], some ["pinned"], some ["pinned"], some [],
    some [], some [], some [], some []]

example : names plan.code fn [] plan.targets = true := by decide +kernel

example {img : Image} (valid : check img = true)
    (fetch : ∀ m, Loaded img m → Bound plan.code m) :
    Interleaved img 0xffffffff81183be0 slot checked plan cfg ⟨[0, 15], [17, 18, 20]⟩ "pinned" :=
  interleaved (inv := inv) (witness := entry 0xffffffff81183be0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) valid fetch

-- The flag save touches eight bytes. Even a one-byte overlap with the
-- counter invalidates this step. CLI is unavailable outside kernel mode.
private def pushAt (sp : Val) : Arch :=
  let x := entry 0xffffffff81183be8
  { x with isa := { x.isa with regs := { x.isa.regs with rsp := sp } } }

example : (checked.step slot 0 ⟨0xffffffff81183be8, [0x9c]⟩ (pushAt (slot + 15))).isNone = true :=
  by decide +kernel
example : (checked.step slot 0 ⟨0xffffffff81183be8, [0x9c]⟩ (pushAt (slot + 16))).isSome = true :=
  by decide +kernel
example : (tick [0xfa] { entry 0xffffffff81183bea with mode := .user }).isNone = true :=
  by decide +kernel

end perf_lock_task_context

namespace irq_has_action

private def fn : Symbol := ⟨"irq_has_action".toUTF8.data.toList, 57, 17343, 0xffffffff8109adc0, 51⟩
private def plan : Plan where
  front := layout 0xffffffff8109adc0
      [[0xf3, 0x0f, 0x1e, 0xfa]]
  inc := ⟨0xffffffff8109adc4, [0x65, 0x48, 0xff, 0x05, 0x44, 0x22, 0x7e, 0x00]⟩
  body := layout 0xffffffff8109adcc
      [[0xe8, 0xaf, 0xc7, 0xff, 0xff]] ++
    layout 0xffffffff81097580
      [[0xf3, 0x0f, 0x1e, 0xfa],
       [0x89, 0xfe],
       [0x48, 0xc7, 0xc7, 0x10, 0x29, 0x69, 0x81],
       [0xe9, 0x9e, 0x55, 0x25, 0x00]] ++
    layout 0xffffffff812ecb30
      [[0xf3, 0x0f, 0x1e, 0xfa],
       [0x53],
       [0x65, 0x48, 0xff, 0x05, 0xd3, 0x04, 0x59, 0x00],
       [0x48, 0xc7, 0xc0, 0x00, 0xff, 0xff, 0xff],
       [0x4c, 0x8b, 0x47, 0x08],
       [0x49, 0x81, 0xf8, 0x01, 0x10, 0x00, 0x00],
       [0x0f, 0x82, 0x01, 0x01, 0x00, 0x00]] ++
    layout 0xffffffff812ecc56
      [[0x4d, 0x85, 0xc0],
       [0x74, 0x12]] ++
    layout 0xffffffff812ecc6d
      [[0x45, 0x31, 0xc0],
       [0xeb, 0xcb]] ++
    layout 0xffffffff812ecc3d
      [[0x65, 0x48, 0xff, 0x0d, 0xcb, 0x03, 0x59, 0x00],
       [0x74, 0x1f],
       [0x31, 0xc0],
       [0x49, 0x81, 0xf8, 0x06, 0x04, 0x00, 0x00],
       [0x49, 0x0f, 0x45, 0xc0],
       [0x5b],
       [0xc3]] ++
    layout 0xffffffff8109add1
      [[0x48, 0x85, 0xc0],
       [0x74, 0x0a]] ++
    layout 0xffffffff8109ade0
      [[0x31, 0xc0]]
  dec := ⟨0xffffffff8109ade2, [0x65, 0x48, 0xff, 0x0d, 0x26, 0x22, 0x7e, 0x00]⟩
  test := ⟨0xffffffff8109adea, [0x74, 0x01]⟩
  tail := []
  ret := ⟨0xffffffff8109adec, [0xc3]⟩
  targets := [⟨"irq_to_desc".toUTF8.data.toList, 57, 14432, 0xffffffff81097580, 18⟩,
              ⟨"mtree_load".toUTF8.data.toList, 57, 17292, 0xffffffff812ecb30, 322⟩]

private def cfg : Cfg where
  n := 5
  entry := 0
  edges := [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4)]
  actions := [(0, "ban:pinned"), (0, "acq:pinned"), (2, "rel:pinned"), (4, "ret")]

private def inv : Inv := #[some [], some ["pinned"], some ["pinned"], some [], some []]

example : names plan.code fn [] plan.targets = true := by decide +kernel

example {img : Image} (valid : check img = true)
    (fetch : ∀ m, Loaded img m → Bound plan.code m) :
    Interleaved img 0xffffffff8109adc0 slot checked plan cfg ⟨[0, 2], [4]⟩ "pinned" :=
  interleaved (inv := inv) (witness := entry 0xffffffff8109adc0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) valid fetch

-- The outer acquisition fits, but the nested one would wrap.
example : domain checked plan 0xffffffff8109adc0 slot
    (entry 0xffffffff8109adc0 0xfffffffffffffffe) = false := by decide +kernel
example : domain checked plan 0xffffffff8109adc0 slot
    (entry 0xffffffff8109adc0 0) = false := by decide +kernel
example : names plan.code fn [] plan.targets.reverse = false := by decide +kernel
example : domain checked { plan with body := plan.body.drop 1 }
    0xffffffff8109adc0 slot (entry 0xffffffff8109adc0) = false := by decide +kernel

end irq_has_action

end CounterExamples

-- No sequence of outside steps can forge an acquisition for this CPU.
open Solver.Certificate.CounterSchedule in
example {p : Solver.Core.Platform} {s t : World p} {i : Solver.Core.CpuId} {a : X86.Val}
    (changed : count i a t ≠ count i a s) : ¬ Runs i [] s t := by
  intro steps
  have same : ∀ {bs : List Solver.Binary.Slice} {u v : World p}, Runs i bs u v →
      bs = [] → cpu v i = cpu u i := by
    intro bs u v path
    induction path with
    | done => exact fun _ => rfl
    | outside _ eq _ ih => exact fun nil => (ih nil).trans eq
    | own => simp
  apply changed
  unfold count
  rw [same steps rfl]
