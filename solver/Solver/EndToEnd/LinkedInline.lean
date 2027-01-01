import Solver.Binary.Control
import Solver.Isa.PlatformRegister

/-! Concrete inline instructions on the sequential byte machine and the
store-buffer machine. Keep compiler markers separate from hardware fences. -/
namespace Solver.EndToEnd.LinkedInline
open Solver.Core Solver.Binary Solver.Machine.Arch.X86 _root_.X86
open Solver.Machine.Image

/-- Use the same executable-window predicate for whole entries and single
sites. Physical text is immutable in Binary.machine. -/
def Window (pc : Val) (bytes : List UInt8) (mem : PhysicalMemory) : Prop :=
  ∃ file img before, parse file false = some img ∧ mem = load img before ∧
    Solver.Isa.Jit.Elf.backed img pc bytes.length = true ∧
    window img (fun _ => true) pc.toNat bytes.length = some bytes

theorem Window.fetched {pc bytes mem} (bind : Window pc bytes mem) :
    fetch mem pc.toNat bytes.length = bytes := by
  obtain ⟨_, _, _, parsed, rfl, _, agree⟩ := bind
  exact ((load_loaded (parse_check parsed) _).sealed _).fetch_eq agree

abbrev Arch := Solver.Machine.Arch.X86.State

/-- One exact instruction and the complete resulting architecture state. -/
def Issued (pc : Val) (bs : List UInt8) (f : Cpu → Cpu) : Prop :=
  ∀ {p : Platform} (s : MachineState (platform p)) (i : CpuId) (u : Arch),
    (s.cpus i).arch = u → Window pc bs s.memory →
    u.isa.rip = pc → u.isa.stopped = false →
    ∃ t, Steps (machine p (fromBytes (layout pc.toNat [bs]))) s [.tau] t ∧
      (t.cpus i).arch = retire u (f u.isa)

theorem issue {pc : Val} {bs : List UInt8} (op : Instr) {f : Cpu → Cpu}
    (dec : decode bs = some (.user op)) (room : pc.toNat + bs.length ≤ 2^64)
    (law : ∀ c : Cpu, c.rip = pc → c.stopped = false → X86.step op c = f c) :
    Issued pc bs f := by
  intro p s i u cpu bind rip live
  have decoded : lift (layout pc.toNat [bs]) = some [(pc.toNat, .user op)] := by
    change lift [⟨pc.toNat, bs⟩] = _
    simp [lift, room, dec, guard]
  have run : Path [(pc.toNat, .user op)] i u [.tau] (retire u (f u.isa)) := by
    refine .next (op := .user op) (by simp [rip]) ⟨live, by simp⟩ ?_ (.done _)
    simp [effect, law _ rip live]
  exact run.steps decoded s (Control.bound_chunks (by simpa using bind.fetched)) cpu

def loadReg (seg : Seg) (z : Size) (d : Val) (r : GPR) (len : Nat) (c : Cpu) :=
  (c.setReg z r (c.readMem z (c.segBase (some seg) + d))).advance len

theorem segment {pc : Val} {bs : List UInt8} (seg : Seg) (z : Size) (d : Val) (r : GPR)
    (dec : decode bs = some (.user ⟨.mov z (.reg r)
      (.mem { seg := some seg, disp := d }), bs.length⟩))
    (room : pc.toNat + bs.length ≤ 2^64) :
    Issued pc bs (loadReg seg z d r bs.length) :=
  issue _ dec room fun c _ live =>
    (Klean.Isa.IsaDischarge.segmentRead seg z d r bs.length c live).1

open Solver.Isa Solver.Isa.Retirement Solver.Isa.Serialization
open Solver.Machine.Arch.X86.PlatformRegister

/-- SERIALIZE has no external response or register allocation. Its own
execution rule still requires an empty issuer queue and a live CPU. -/
def Serialized (pc : Val) (bs : List UInt8) : Prop :=
  ∀ {p : Platform} (site : EnvSpec.Asm.Site) (i : CpuId) (s : Solver.Isa.Retirement.State (tso p)),
    let u : Arch := (s.cpus i).arch
    Window pc bs s.memory → u.isa.rip = pc → u.isa.stopped = false →
    pending s i = false → s.memorySys.stores i = [] →
    (fetch s.memory u.isa.rip.toNat bs.length).map UInt8.toBitVec = PlatformRegister.Op.serialize.bytes ∧
    ∃ t, Steps (Solver.Isa.Retirement.machine site i
          (Solver.Isa.PlatformRegister.action p (fun _ _ _ _ => False) i .serialize))
        s (siteTrace site i (.vis (.fence i .hwFence))) t ∧
      Result .serialize u (t.cpus i).arch none ∧ pending t i = false ∧
      t.memory = s.memory ∧ t.memorySys = s.memorySys

theorem serialize {pc : Val} {bs : List UInt8}
    (bytes : bs.map UInt8.toBitVec = PlatformRegister.Op.serialize.bytes) : Serialized pc bs := by
  intro p site i s u bind rip live start empty
  have got : (fetch s.memory u.isa.rip.toNat bs.length).map UInt8.toBitVec =
      PlatformRegister.Op.serialize.bytes := by rw [rip, bind.fetched, bytes]
  have ok : accepts (fun _ _ _ _ => False) i .serialize u none :=
    ⟨by simp [Solver.Machine.Arch.X86.PlatformRegister.ready, live], rfl⟩
  obtain ⟨t, run, post, free, _, _, mem, sys, _⟩ :=
    (Solver.Isa.PlatformRegister.effect .serialize got.symm).2 site i _ s none start
      (fun _ => empty) ok
  exact ⟨got, t, run, post, free, mem, sys⟩

end Solver.EndToEnd.LinkedInline
