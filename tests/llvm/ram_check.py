"""Check translated byte programs and deferred poison against Clang."""
import ctypes
from io import StringIO
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / p) for p in ("extractor/llvm", "solver/flow", "solver/isa")]
import extract as K

work = Path(sys.argv[1])
work.mkdir(parents=True, exist_ok=True)
out = StringIO()
out.write("""import Solver.Llvm.Symbolic.Ram
import EnvSpec.Asm
import EnvSpec.Hardware
open Klean.Llvm Solver.Core Solver.Machine Klean.Llvm.Effect.Hardware
open Klean.Llvm.Symbolic.Ram
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : Platform} {d : DeviceSpec}
def routes : Binding where
  locate _ ptr _ := if ptr == ptrOf 1 1 then some ⟨17⟩ else if ptr == ptrOf 2 0 then some ⟨32⟩ else none
  decode _ := none

def ioRoutes : Binding := {routes with decode := fun a => if a == 80 then some 3 else none}

abbrev ioConfig (nd : Bool) : DeviceConfig :=
  ⟨"test", [⟨.mmio,80,1,0,false,false,true,nd⟩], 0,0,false,false,0,true,false,false⟩

def tables (v : CpuVA) : Option PhysAddr :=
  if 17 ≤ v.addr && v.addr < 25 || 32 ≤ v.addr && v.addr < 36 then some (v.addr + 48) else none

abbrev beginRam (s : System p d) (f : Fn) (op arg : Word) (data : Word) : System p d :=
  let args := [op, ptrOf 1 0, ptrOf 2 0, arg]
  { s with
    cpus := fun c => { s.cpus c with
      control := (Effect.enter f args {mem := Mem.empty, choices := fun _ => 123}).getD (.faulted "entry")
      tlb := fun _ => none }
    memory := fun a => if a < 65 then 0 else (data / 2 ^ (8 * (a.toNat - 65))).toUInt8
    memorySys := {s.memorySys with tables := fun _ => tables, poison := fun _ => false } }
""")


def emit(ir):
    for fn in K.parse_ll(ir):
        K.emit_lean_fn(out, fn)


cases = [(3, "^", "^^^"), (17, "&", "&&&"), (251, "|", "|||"), (1021, "^", "^^^")]
observations = []
readbacks = []
for w, ty, ext in [(32, "unsigned", "c"), (64, "unsigned long long", "cpp")]:
    arms = "".join(f"case {k}: *dst = byte {op} arg; break;\n" for k, op, _ in cases)
    source = work / f"buffer{w}.{ext}"
    linkage = 'extern "C"' if ext == "cpp" else ""
    source.write_text(f"""
{linkage}
void buffer{w}({ty} op, unsigned char *src, unsigned char *dst, unsigned char arg) {{
    unsigned char byte = src[1];
    switch (op) {{ {arms} default: *dst = byte; break; }}
}}

{linkage}
unsigned char mixed{w}({ty} op, unsigned char *src, volatile unsigned char *dst, unsigned char arg) {{
    unsigned char byte = src[1];
    *dst = arg;
    switch (op) {{ {arms} default: *dst = byte; break; }}
    return *dst;
}}
""")
    emit(subprocess.check_output(["clang", "-O1", "-S", "-emit-llvm", source, "-o", "-"], text=True))
    expected = "".join(f"if op.toNat = {k} then x {op} y else " for k, _, op in cases)
    out.write(f"""example (s : System p d) (op : BitVec {w}) (x y : BitVec 8) :
    Returns p d routes 0 24 (beginRam (p := p) (d := d) s fn_buffer{w} op.toNat y.toNat x.toNat)
      (fun _ t _ => (t.memory 80).toNat = ({expected}x).toNat) := by llvm_ram
example (s : System p (ioConfig false).spec) (op : BitVec {w}) (x y : BitVec 8) :
    Returns p (ioConfig false).spec ioRoutes 0 32
      (beginRam (p := p) (d := (ioConfig false).spec) {{s with bus := fun _ => []}}
        fn_mixed{w} op.toNat y.toNat x.toNat)
      (fun _ t v => v = .word ({expected}x).toNat ∧ t.bus 3 = [])
      (some (bankSamples (ioConfig false) (fun _ _ _ => none))) := by llvm_ram
""")
    for opt in ("-O0", "-O2"):
        so = work / f"buffer{w}{opt}.so"
        subprocess.run(["clang", opt, "-shared", "-fPIC", source, "-o", so], check=True)
        call = getattr(ctypes.CDLL(str(so)), f"buffer{w}")
        byte = ctypes.c_uint8
        call.argtypes = [getattr(ctypes, f"c_uint{w}"), ctypes.POINTER(byte), ctypes.POINTER(byte), byte]
        call.restype = None
        mixed = getattr(ctypes.CDLL(str(so)), f"mixed{w}")
        mixed.argtypes, mixed.restype = call.argtypes, byte
        for op in [k for k, _, _ in cases] + [0, 2**w - 1]:
            for x, y in [(0, 255), (165, 93), (255, 1)]:
                dst = byte()
                call(op, (byte * 2)(0, x), ctypes.byref(dst), y)
                observations.append(f"(fn_buffer{w}, {op}, {y}, {x}, {dst.value})")
                result = mixed(op, (byte * 2)(0, x), ctypes.byref(dst), y)
                readbacks.append(f"(fn_mixed{w}, {op}, {y}, {x}, {result})")

# Repeated reads must consume independent samples only after successful issue.
emit("""define i8 @sample(i32 %op, ptr %src, ptr %dst, i8 %arg) {
entry:
  store volatile i8 %arg, ptr %dst
  %a = load volatile i8, ptr %dst
  %b = load volatile i8, ptr %dst
  %x = xor i8 %a, %b
  ret i8 %x
}
define i8 @flagged(i32 %op, ptr %src, ptr %dst, i8 %arg) {
entry:
  %v = add nuw i8 %arg, 1
  store volatile i8 %v, ptr %dst
  ret i8 %v
}
define i16 @clear(i32 %op, ptr %src, ptr %dst, i8 %arg) {
entry:
  %v = trunc i32 %op to i16
  store volatile i16 %v, ptr %dst
  %x = load volatile i16, ptr %dst
  ret i16 %x
}
""")
out.write("""example (s : System p (ioConfig true).spec) (a b x : BitVec 8) :
    Returns p (ioConfig true).spec ioRoutes 0 16
      (beginRam (p := p) (d := (ioConfig true).spec) {s with bus := fun _ => []}
        fn_sample 0 x.toNat 0)
      (fun _ _ v => v = .word (a ^^^ b).toNat)
      (some (bankSamples (ioConfig true) (fun i _ _ => [a.toNat.toUInt64,b.toNat.toUInt64][i]?))) :=
  by llvm_ram
""")

# Exercise a conditional edge even when the C optimizer prefers select.
emit("""define void @choose(i32 %op, ptr %src, ptr %dst, i8 %arg) {
entry:
  %test = icmp ult i32 %op, 8
  br i1 %test, label %yes, label %no
yes:
  store i8 %arg, ptr %dst
  ret void
no:
  %p = getelementptr i8, ptr %src, i64 1
  %v = load i8, ptr %p
  store i8 %v, ptr %dst
  ret void
}
""")
out.write("""example (s : System p d) (op : BitVec 32) (x y : BitVec 8) :
    Returns p d routes 0 16 (beginRam (p := p) (d := d) s fn_choose op.toNat y.toNat x.toNat)
      (fun _ t _ => (t.memory 80).toNat = (if op.toNat < 8 then y else x).toNat) := by llvm_ram
""")

# Reconstruct every bit of a symbolic unaligned load after a walk per byte.
for w in (16, 32, 64):
    emit(f"""define i{w} @wide{w}(i32 %op, ptr %src, ptr %dst, i8 %arg) {{
entry:
  %p = getelementptr i8, ptr %src, i64 1
  %v = load i{w}, ptr %p, align 1
  ret i{w} %v
}}
""")
    out.write(f"""example (s : System p d) (x : BitVec {w}) :
    Returns p d routes 0 16 (beginRam (p := p) (d := d) s fn_wide{w} 0 0 x.toNat)
      (fun _ _ v => v = .word x.toNat) := by llvm_ram
""")

# A partial overwrite must not clear the high poison bytes. Compare only
# defined results, using two references to the same frozen value on overflow.
spills = ""
for flag, limit in [("nsw", 2**31 - 1), ("nuw", 2**32 - 1)]:
    spills += f"""define i32 @spill_{flag}(i32 %x, ptr %src, ptr %dst, i8 %arg) {{
entry:
  %a = add {flag} i32 %x, 1
  store i32 %a, ptr %dst, align 1
  store i8 %arg, ptr %dst
  %v = load i32, ptr %dst, align 1
  %f = freeze i32 %v
  %same = xor i32 %f, %f
  %overflow = icmp eq i32 %x, {limit}
  %result = select i1 %overflow, i32 %same, i32 %f
  ret i32 %result
}}
"""
emit(spills)
for flag in ("nsw", "nuw"):
    out.write(f"""example (s : System p d) (op : BitVec 32) (arg : BitVec 8) :
    Returns p d routes 0 24 (beginRam (p := p) (d := d) s fn_spill_{flag} op.toNat arg.toNat 0)
      (fun _ t _ => t.memorySys.poison 80 = false ∧
        t.memorySys.poison 83 = (evalBinop .add {{{flag} := true}} 32 op.toNat 1).isNone) := by llvm_ram
""")
path = work / "spill.ll"
path.write_text(spills)
returns = []
for opt in ("-O0", "-O2"):
    so = work / f"spill{opt}.so"
    subprocess.run(["clang", opt, "-shared", "-fPIC", path, "-o", so], check=True)
    for flag, limit in [("nsw", 2**31 - 1), ("nuw", 2**32 - 1)]:
        call = getattr(ctypes.CDLL(str(so)), f"spill_{flag}")
        call.restype = ctypes.c_uint32
        call.argtypes = [ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint8]
        for x in [0, 255, limit - 1, limit, 2**32 - 1]:
            value = call(x, None, ctypes.create_string_buffer(4), 23)
            returns.append(f"(fn_spill_{flag}, {x}, {value}, {str(x == limit).lower()})")

out.write("""
def base : Platform := ⟨.custom "test", .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
def initial (d : DeviceSpec) : System base d where
  cpus := fun _ => ⟨(), .halted (.word 0), fun _ => none, ()⟩
  memory := fun _ => 0
  memorySys := ⟨fun _ _ => none, fun _ => [], fun _ => false, fun _ => false⟩
  devices := fun _ => d.init
  irq := []
  iommu := ⟨fun _ => none, fun _ _ => none, fun _ _ => none, []⟩
  bus := fun _ => []

def main : IO Unit := do
  let d := (← EnvSpec.Hardware.load "tests/llvm/device.toml").spec
  let start := beginRam (p := base) (d := d) (initial d)
  let replay := run base d routes 0 24
  let writes : List (Fn × Word × Word × UInt8 × UInt8) := [""" + ",\n    ".join(observations) + """]
  for (f, op, arg, byte, expected) in writes do
    let some (_, t) := replay (start f op arg byte.toNat) | throw (IO.userError "missing write")
    unless t.memory 80 == expected && !t.memorySys.poison 80 do throw (IO.userError "byte mismatch")
  let cfg := ioConfig false
  let samples := some (bankSamples cfg (fun _ _ _ => none))
  let mixed : List (Fn × Word × Word × UInt8 × UInt8) := [""" + ",\n    ".join(readbacks) + """]
  for (f, op, arg, byte, expected) in mixed do
    let s := beginRam (p := base) (d := cfg.spec) (initial cfg.spec) f op arg byte.toNat
    let some (tr, t) := run base cfg.spec ioRoutes 0 32 s samples | throw (IO.userError "missing readback")
    let .halted (.word v) := (t.cpus 0).control | throw (IO.userError "missing result")
    let events := tr.filterMap fun l => match l with
      | .vis (.mmioWrite _ _ _ _ x) => some (true, x)
      | .vis (.mmioRead _ _ _ _ x) => some (false, x)
      | _ => none
    unless v == expected.toNat && t.memory 80 == s.memory 80 && (t.bus 3).isEmpty &&
        events == [(true,arg.toUInt64), (true,expected.toUInt64), (false,expected.toUInt64)] &&
        (run base cfg.spec ioRoutes 0 32 s).isNone &&
        (run base cfg.spec ioRoutes 0 (tr.length - 1) s samples).isNone do
      throw (IO.userError "MMIO mismatch")
  let nd := ioConfig true
  let read := beginRam (p := base) (d := nd.spec) (initial nd.spec) fn_sample 0 12 0
  let invalid := some (bankSamples nd (fun _ _ _ => some 256))
  let short := some (bankSamples nd (fun i _ _ => [7][i]?))
  unless (run base nd.spec ioRoutes 0 16 read invalid).isNone &&
      (run base nd.spec ioRoutes 0 16 read short).isNone do throw (IO.userError "invalid sample")
  let flagged := beginRam (p := base) (d := cfg.spec) (initial cfg.spec) fn_flagged 0
  let wrongWidth := beginRam (p := base) (d := cfg.spec) (initial cfg.spec) fn_clear 12 0 0
  let wide := {ioRoutes with decode := fun _ => some 3}
  unless (run base cfg.spec ioRoutes 0 16 (flagged 254 0) samples).isSome &&
      (run base cfg.spec ioRoutes 0 16 (flagged 255 0) samples).isNone &&
      (run base cfg.spec wide 0 16 wrongWidth samples).isNone do throw (IO.userError "invalid write")
  let device ← EnvSpec.Hardware.load "tests/llvm/device.toml"
  let bank := some (bankSamples device (fun _ _ _ => none))
  let status := {routes with decode := fun a => if a == 64 || a == 65 then some 3 else none}
  let request := beginRam (p := base) (d := device.spec) (initial device.spec) fn_clear 15 0 0
  let mapped := {request with memorySys := {request.memorySys with
    tables := fun _ v => some (v.addr + 32)}}
  let some (_, t) := run base device.spec status 0 16 mapped bank | throw (IO.userError "status read")
  let .halted (.word v) := (t.cpus 0).control | throw (IO.userError "status return")
  let split := {status with decode := fun a => if a == 64 then some 3 else none}
  unless v == 240 && (t.devices 3 : Bank).value .mmio 64 == 0 &&
      (run base device.spec split 0 16 mapped bank).isNone &&
      (run base device.spec status 0 16 {mapped with cpus := fun c => { (mapped.cpus c) with
        tlb := fun v => if v.addr == 33 then some 66 else none}} bank).isNone do
    throw (IO.userError "status route or clearing")
  let spills : List (Fn × Word × Word × Bool) := [""" + ",\n    ".join(returns) + """]
  for (f, x, expected, poisoned) in spills do
    let s := start f x 23 0
    let some (tr, t) := replay s | throw (IO.userError "missing return")
    let .halted (.word v) := (t.cpus 0).control | throw (IO.userError "missing word")
    unless v == expected && !t.memorySys.poison 80 && t.memorySys.poison 83 == poisoned &&
        (tr.countP fun l => match l with | .vis (.pageWalk ..) => true | _ => false) == 4 do
      throw (IO.userError "spill mismatch")
    let hole := {s with memorySys := {s.memorySys with tables := fun _ => MMU.invlpg tables ⟨34⟩}}
    let stale := {hole with cpus := fun c => {hole.cpus c with
      tlb := fun v => if v.addr == 34 then some 82 else none}}
    let split := {routes with decode := fun a => if a == 82 then some 1 else none}
    unless (replay hole).isNone && (replay stale).isSome && (run base d split 0 24 s).isNone &&
        (run base d routes 0 (tr.length - 1) s).isNone do throw (IO.userError "invalid route or fuel")
""")
proof = work / "Ram.lean"
proof.write_text(out.getvalue())
subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", proof], cwd=ROOT, check=True)
subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                "tests/llvm/RamLoop.lean"], cwd=ROOT, check=True)
print(f"11 universal translated specifications, {len(observations)} byte, "
      f"{len(readbacks)} readback and {len(returns)} spill observations passed")
