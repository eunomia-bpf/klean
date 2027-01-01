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
out.write("""import Solver.Llvm.Symbolic.Receive
import EnvSpec.Asm
import EnvSpec.Hardware
open Klean.Llvm Solver.Core Solver.Machine Klean.Llvm.Effect.Hardware
open Klean.Llvm.Symbolic.Ram Klean.Llvm.Symbolic.Receive
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : Platform} {d : DeviceSpec}
def routes : Binding where
  locate _ ptr _ := if ptr == ptrOf 1 1 then some ⟨17⟩ else if ptr == ptrOf 2 0 then some ⟨32⟩ else none
  decode _ := none

def ioRoutes : Binding := {routes with decode := fun a => if a == 80 then some 3 else none}

abbrev ioConfig (nd : Bool) : DeviceConfig :=
  ⟨"test", [⟨.mmio,80,1,0,false,false,true,nd⟩], 16,31,false,true,0,true,false,false⟩

def tables (v : CpuVA) : Option PhysAddr :=
  if 17 ≤ v.addr && v.addr < 25 || 32 ≤ v.addr && v.addr < 36 then some (v.addr + 48) else none

abbrev beginArgs (s : System p d) (f : Fn) (args : List Word) (data : Word) : System p d :=
  { s with
    cpus := fun c => { s.cpus c with
      control := (Effect.enter f args {mem := Mem.empty, choices := fun _ => 123}).getD (.faulted "entry")
      tlb := fun _ => none }
    memory := fun a => if a < 65 then 0 else (data / 2 ^ (8 * (a.toNat - 65))).toUInt8
    memorySys := {s.memorySys with tables := fun _ => tables, poison := fun _ => false } }

abbrev beginRam (s : System p d) (f : Fn) (op arg : Word) (data : Word) : System p d :=
  beginArgs (p := p) (d := d) s f [op, ptrOf 1 0, ptrOf 2 0, arg] data

def buffer : Region := fun a => 65 ≤ a && a < 73

def snapshot (s : System p d) (xs : List Transfer) : System p d :=
  { s with iommu := { s.iommu with outstanding := xs }
           memorySys := { s.memorySys with poison := buffer } }

abbrev consumer (t : System p d) (f : Fn) (op arg choice : Word) : System p d :=
  { t with
    cpus := fun c => { t.cpus c with
      control := (Effect.enter f [op, ptrOf 1 0, ptrOf 2 0, arg]
        { mem := Mem.empty, choices := fun _ => choice }).getD (.faulted "entry")
      tlb := fun _ => none }
    memorySys := { t.memorySys with tables := fun _ => tables } }

def pair (x y : UInt8) : List Transfer :=
  [⟨0, 7, ⟨17⟩, 65, some x⟩, ⟨1, 7, ⟨19⟩, 65, some y⟩]

def window (first last : DeviceId) : Trace :=
  [.vis (.iommuInvalidate first none), .vis (.dmaCompletion first 7),
   .vis (.dmaCompletion last 7)]

-- A read cannot define a byte or release the reference it still pins.
#guard (DMA.Receive.check buffer [⟨0, 7, ⟨17⟩, 65, none⟩] []).isSome
#guard !(DMA.Drain.check buffer [⟨0, 7, ⟨17⟩, 65, none⟩] [])
#guard (DMA.Receive.check buffer (pair 1 2) (window 0 0)).isNone
#guard (DMA.Receive.check buffer (pair 1 2) (window 0 1 ++
  [.vis (.memWrite 0 .normal 63 4 0 .none)])).isNone
#guard (DMA.Receive.check buffer (pair 1 2) (window 1 0 ++
  [.vis (.dmaWrite 0 17 65 1)])).isNone
#guard (DMA.Receive.check buffer (pair 1 2) (window 0 1 ++
  [.vis (.dmaWrite 0 17 91 1), .vis (.dmaCompletion 0 7)])).bind (·[(65 : PhysAddr)]?) == some 2
#guard (DMA.Receive.check buffer (pair 1 2) (window 1 0)).bind (·[(65 : PhysAddr)]?) == some 1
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
    # Two devices share an ID and target one physical byte. The later
    # completion supplies the switch input, regardless of the stale tables.
    out.write(f"""example (s t : System p d) (op : BitVec {w}) (x y : BitVec 8) (other : UInt8) :
    Consumes p d routes 0 buffer
      (snapshot (p := p) (d := d) s (pair other x.toNat.toUInt8)) (window 0 1)
      (consumer (p := p) (d := d) t fn_buffer{w} op.toNat y.toNat 0)
      (fun _ u _ => (u.memory 80).toNat = ({expected}x).toNat) := by llvm_receive 24
example (s t : System p (ioConfig false).spec) (op : BitVec {w}) (x y : BitVec 8) (other : UInt8) :
    Consumes p (ioConfig false).spec ioRoutes 0 buffer
      (snapshot (p := p) (d := (ioConfig false).spec) s (pair other x.toNat.toUInt8)) (window 0 1)
      (consumer (p := p) (d := (ioConfig false).spec) {{t with bus := fun _ => []}}
        fn_mixed{w} op.toNat y.toNat 0)
      (fun _ u v => v = .word ({expected}x).toNat ∧ u.bus 3 = [])
      (some (bankSamples (ioConfig false) (fun _ _ _ => none))) := by llvm_receive 32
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

# Check the return and the posted queue on both edges of a checked write.
checked = []
for sign, ty, ext in [("u", "unsigned char", "c"), ("s", "signed char", "cpp")]:
    source = work / f"checked.{ext}"
    linkage = 'extern "C"' if ext == "cpp" else ""
    ops = [("add", "+"), ("sub", "-"), ("mul", "*")]
    source.write_text("".join(f"""
{linkage}
int checked_{sign}{op}({ty} x, {ty} y, volatile {ty} *dst) {{
    {ty} result;
    if (__builtin_{op}_overflow(x, y, &result)) return 0;
    *dst = result;
    return 1;
}}
""" for op, _ in ops))
    emit(subprocess.check_output(["clang", "-O1", "-S", "-emit-llvm", source, "-o", "-"], text=True))
    for op, symbol in ops:
        out.write(f"""example (s : System p (ioConfig false).spec) (x y : BitVec 8) :
    Returns p (ioConfig false).spec ioRoutes 0 16
      (beginArgs (p := p) (d := (ioConfig false).spec) {{s with bus := fun _ => []}}
        fn_checked_{sign}{op} [x.toNat, y.toNat, ptrOf 2 0] 0)
      (fun tr t v => if x.{sign}{op}Overflow y then
        v = .word 0 ∧ t.bus 3 = [] ∧ tr.all (fun l => match l with
          | .vis (.mmioWrite ..) => false
          | _ => true) = true
        else v = .word 1 ∧ (match t.bus 3 with
          | [(_, a)] => a.toNat = (x {symbol} y).toNat
          | _ => False))
      (some (bankSamples (ioConfig false) (fun _ _ _ => none))) := by llvm_ram
""")
    for opt in ("-O0", "-O2"):
        so = work / f"checked{sign}{opt}.so"
        subprocess.run(["clang", opt, "-shared", "-fPIC", source, "-o", so], check=True)
        for op, _ in ops:
            name = f"checked_{sign}{op}"
            call = getattr(ctypes.CDLL(str(so)), name)
            byte = ctypes.c_uint8 if sign == "u" else ctypes.c_int8
            call.argtypes = [byte, byte, ctypes.POINTER(byte)]
            call.restype = ctypes.c_int
            for x, y in [(0, 1), (127, 1), (128, 1), (128, 255), (255, 1), (17, 16), (3, 2)]:
                dst = byte(42)
                result = call(x, y, ctypes.byref(dst))
                if not result and dst.value != 42:
                    raise AssertionError("unexpected write on overflow")
                checked.append(f"(fn_{name}, {x}, {y}, {result}, {dst.value % 256})")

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

    # An inbound write to the low byte cannot define an entire wider
    # load. Freeze must consume the supplied arbitrary choice.
    emit(f"""define i{w} @partial{w}(i32 %op, ptr %src, ptr %dst, i8 %arg) {{
entry:
  %p = getelementptr i8, ptr %src, i64 1
  %v = load i{w}, ptr %p, align 1
  %f = freeze i{w} %v
  ret i{w} %f
}}
""")
    out.write(f"""example (s t : System p d) (x y : UInt8) (choice : BitVec {w}) :
    Consumes p d routes 0 buffer
      (snapshot (p := p) (d := d) s (pair x y)) (window 0 1)
      (consumer (p := p) (d := d) t fn_partial{w} 0 0 choice.toNat)
      (fun _ u v => v = .word choice.toNat ∧ u.memory 65 = y ∧
        u.memorySys.poison 65 = false ∧ u.memorySys.poison 66 = true) := by llvm_receive 16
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
  let config ← EnvSpec.Hardware.load "tests/llvm/device.toml"
  let d := config.spec
  let start := beginRam (p := base) (d := d) (initial d)
  let replay := run base d routes 0 24
  let writes : List (Fn × Word × Word × UInt8 × UInt8) := [""" + ",\n    ".join(observations) + """]
  for (f, op, arg, byte, expected) in writes do
    let some (_, t) := replay (start f op arg byte.toNat) | throw (IO.userError "missing write")
    -- One table walk and one stale hit pin the same destination.
    let idle := snapshot (p := base) (d := d) (start f op arg 0) []
    let io : IommuState := {
      domains := fun dev => some dev
      translations := fun dom _ => some ⟨if dom == 0 then 65 else 66, false, true⟩
      iotlb := fun dev va => if dev == 1 && va.addr == 19 then some ⟨65,false,true⟩ else none
      outstanding := [] }
    let submit := DMA.Receive.submit (Effect.platform base) d
    let some ⟨one, _⟩ := submit {idle with iommu := io} 1 7 ⟨19⟩ byte
      | throw (IO.userError "stale hit rejected")
    let some ⟨src, _⟩ := submit one 0 7 ⟨17⟩ (~~~byte) | throw (IO.userError "table walk rejected")
    unless src.iommu.outstanding == pair (~~~byte) byte && (submit one 1 7 ⟨19⟩ byte).isNone &&
        (submit one 0 7 ⟨32⟩ byte).isNone do throw (IO.userError "invalid pin, key or extent")
    let raise := Label.vis (.irqRaise 1 config.vector)
    let schedule : Trace := [.vis (.iommuInvalidate 1 (some 19))] ++ window 0 1 ++ [raise]
    let bank := DMA.Receive.bankRun (Effect.platform base) config src
    unless (bank [raise]).isNone && (bank (window 0 0)).isNone do
      throw (IO.userError "invalid credit or duplicate completion")
    let some ⟨ready, _⟩ := bank schedule | throw (IO.userError "invalid schedule")
    let some out := DMA.Receive.check buffer src.iommu.outstanding schedule
      | throw (IO.userError "missing completion")
    let rx := overlay (p := base) (d := d) buffer src ready out
    for input in [ready, rx] do
      let some (_, rxEnd) := replay input | throw (IO.userError "missing consumer")
      unless rxEnd.memory 80 == expected && !rxEnd.memorySys.poison 80 &&
          rxEnd.memorySys.poison 66 && rxEnd.irq == [(1, config.vector)] do
        throw (IO.userError "DMA byte mismatch")
    unless t.memory 80 == expected && !t.memorySys.poison 80 do throw (IO.userError "byte mismatch")
  let cfg := ioConfig false
  let samples := some (bankSamples cfg (fun _ _ _ => none))
  let checked : List (Fn × Word × Word × Word × Word) := [""" + ",\n    ".join(checked) + """]
  for (f, x, y, result, expected) in checked do
    let s := beginArgs (p := base) (d := cfg.spec) (initial cfg.spec) f [x, y, ptrOf 2 0] 0
    let some (tr, t) := run base cfg.spec ioRoutes 0 16 s samples | throw (IO.userError "missing check")
    let .halted (.word v) := (t.cpus 0).control | throw (IO.userError "missing status")
    let writes := tr.filterMap fun l => match l with
      | .vis (.mmioWrite _ _ _ _ a) => some a.toNat
      | _ => none
    unless v == result && writes == (if result == 0 then [] else [expected]) &&
        writes == (t.bus 3).map (fun a => a.2.toNat) do throw (IO.userError "checked write")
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
print(f"24 universal translated specifications, {len(checked)} checked writes, {len(observations)} byte, "
      f"{len(observations)} inbound DMA, {len(readbacks)} readback and {len(returns)} spill observations passed")
