#!/usr/bin/env python3
"""Check deferred poison separately from division and memory faults."""
import ctypes
from io import StringIO
import json, os, subprocess, sys
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "extractor", "llvm"))
sys.path.insert(0, os.path.join(ROOT, "solver", "flow"))
sys.path.insert(0, os.path.join(ROOT, "solver", "isa"))
import extract as K
work = sys.argv[1] if len(sys.argv) > 1 else "/tmp/klean-llvm-ub"
os.makedirs(work, exist_ok=True)
ir = os.path.join(work, "ub.ll")
subprocess.run(["clang", "-O1", "-S", "-emit-llvm", "-o", ir,
                os.path.join(ROOT, "tests/llvm/ub.c")], check=True)
fns = {f["name"]: f for f in K.parse_ll(open(ir).read())}
lines = ["""import Solver.Llvm.Effect
import EnvSpec.Asm
open Klean.Llvm
open Solver.Core Solver.Machine Klean.Llvm.Effect.Hardware

-- Map one local allocation into contiguous RAM. Each byte has its own TLB entry.
def binding : Binding where
  locate _ ptr w := if ptr == ptrOf 1 0 && (w == 4 || w == 1) then some ⟨16⟩ else none
  decode _ := none

variable {p : Platform} {d : DeviceSpec}

def start (s : System p d) (f : Fn) (x : Word) : System p d :=
  let r : Rt := { mem := Mem.empty, choices := fun _ => 123 }
  { s with
    cpus := fun c => { s.cpus c with
      control := (Effect.enter f [x] r).getD (.faulted "entry")
      tlb := fun v => if 16 ≤ v.addr && v.addr < 20 then some (v.addr + 48) else none }
    memory := fun _ => 37
    memorySys := { s.memorySys with tables := fun _ _ => none, poison := fun _ => false } }

def accesses : Label → List (Bool × PhysAddr × Nat)
  | .vis (.memWrite _ _ pa w ..) => [(true, pa, w)]
  | .vis (.memRead _ _ pa w ..) => [(false, pa, w)]
  | _ => []

def Returns (s : System p d) (x : Word) (io : List (Bool × PhysAddr × Nat)) : Prop :=
  ∃ tr t, Steps (machine p d binding) s tr t ∧ tr.flatMap accesses = io ∧
    (t.cpus 0).control = .halted (.word x)

theorem advance {s t : System p d} {l x io}
    (step : Interleave p d binding s l t) (tail : Returns t x io) :
    Returns s x (accesses l ++ io) := by
  obtain ⟨tr, u, run, rfl, done⟩ := tail
  exact ⟨_, u, .step step run, rfl, done⟩

-- Replay the extracted body through the same handler as the isolation proof.
macro "replay" : tactic => `(tactic|
  repeat' first
    | refine advance (.cpu 0 (fun _ _ _ _ _ _ => rfl) (.ret _ _ _ rfl rfl)) ⟨[], _, .refl _, rfl, ?_⟩
      simp only [Effect.setControl, DMA.store, ite_true, eq_self, start]
      rfl
    | refine advance (.cpu 0 (fun _ _ _ _ _ _ => rfl) (.tau _ _ _ rfl rfl)) ?_
    | refine advance (.cpu 0 (fun _ _ _ _ _ _ => rfl)
        (.vis _ _ _ _ _ _ _ rfl rfl (.write _ _ _ _ _ rfl (by decide)))) ?_
    | refine advance (.cpu 0 (fun _ _ _ _ _ _ => rfl)
        (.vis _ _ _ _ _ _ _ rfl rfl (.writePoison _ _ _ _ 19 rfl (by decide)))) ?_
    | refine advance (.cpu 0 (fun _ _ _ _ _ _ => rfl)
        (.vis _ _ _ _ _ _ _ rfl rfl (.read _ _ _ _ rfl))) ?_)
"""]
for name in ("ov", "nv"):
    fn = fns[name]
    blocks = ", ".join(K.emit_block(b, fn) for b in fn["blocks"])
    ps = ", ".join(f"({json.dumps(pn[1:])}, {K.lean_ty(pt)})" for pt, pn in zip(fn["ptypes"], fn["pnames"]))
    lines.append(f"def fn_{name} : Fn := {{ name := {json.dumps(name)}, params := [{ps}], "
                 f"ret := {K.lean_ty(fn['ret'])}, blocks := [{blocks}] }}")
lines += ["#guard runEntryValue fn_ov 20 [2147483647, 1] == some .poison",
          "#guard runEntryValue fn_nv 20 [4294967295, 1] == some (.word 0)"]

# Only compare defined observations. A frozen poison word may differ across
# runs, but two uses of the same frozen value must agree.
fixture = """
declare i32 @llvm.ctlz.i32(i32, i1 immarg)
declare i32 @llvm.cttz.i32(i32, i1 immarg)
declare i32 @llvm.ctpop.i32(i32)

define i32 @counts(i32 %x) {
entry:
  %a = call i32 @llvm.ctlz.i32(i32 %x, i1 false)
  %b = call i32 @llvm.cttz.i32(i32 %x, i1 false)
  %c = call i32 @llvm.ctpop.i32(i32 %x)
  %hi = shl i32 %a, 16
  %mid = shl i32 %b, 8
  %pair = or i32 %hi, %mid
  %result = or i32 %pair, %c
  ret i32 %result
}
define i32 @frozen_count(i32 %x) {
entry:
  %a = add nuw i32 %x, 1
  %b = call i32 @llvm.cttz.i32(i32 %a, i1 true)
  %c = call i32 @llvm.ctpop.i32(i32 %b)
  %d = freeze i32 %c
  %same = xor i32 %d, %d
  %overflow = icmp eq i32 %x, -1
  %result = select i1 %overflow, i32 %same, i32 %d
  ret i32 %result
}
define i32 @zero_count(i32 %x) {
entry:
  %a = call i32 @llvm.ctlz.i32(i32 %x, i1 true)
  %b = freeze i32 %a
  %zero = icmp eq i32 %x, 0
  %result = select i1 %zero, i32 17, i32 %b
  ret i32 %result
}
define i32 @stable(i32 %x) {
entry:
  %a = add nsw i32 %x, 1
  %b = mul i32 %a, 2
  %c = freeze i32 %b
  %d = xor i32 %c, %c
  ret i32 %d
}
define i32 @masked(i32 %x) {
entry:
  %a = add nuw i32 %x, 1
  %b = icmp eq i32 %x, -1
  %c = select i1 %b, i32 17, i32 %a
  ret i32 %c
}
define i32 @roundtrip(i32 %x) {
entry:
  %p = alloca i32, align 4
  %a = add nsw i32 %x, 1
  %b = freeze i32 %a
  store i32 %b, ptr %p, align 4
  %r = load i32, ptr %p, align 4
  %diff = xor i32 %b, %r
  %overflow = icmp eq i32 %x, 2147483647
  %result = select i1 %overflow, i32 %diff, i32 %r
  ret i32 %result
}
define i32 @spill(i32 %x) {
entry:
  %p = alloca i32, align 4
  %a = add nuw i32 %x, 1
  store i32 %a, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  %f = freeze i32 %v
  %diff = xor i32 %f, %f
  %overflow = icmp eq i32 %x, -1
  %result = select i1 %overflow, i32 %diff, i32 %f
  ret i32 %result
}
define i32 @partial_spill(i32 %x) {
entry:
  %p = alloca i32, align 4
  %a = sub nsw i32 %x, 1
  store i32 %a, ptr %p, align 4
  store i8 23, ptr %p, align 1
  %v = load i32, ptr %p, align 4
  %f = freeze i32 %v
  %diff = xor i32 %f, %f
  %overflow = icmp eq i32 %x, -2147483648
  %result = select i1 %overflow, i32 %diff, i32 %f
  ret i32 %result
}
define i32 @unchanged(i32 %x) {
entry:
  %a = freeze i32 %x
  ret i32 %a
}
"""
# Every back edge swaps two live values. One of them may be poison.
# Return the original x after zero to three swaps, never the other value.
loops = """
define i32 @swap(i32 %x) {
entry:
  %maybe = add nuw i32 %x, 1
  %count = and i32 %x, 3
  br label %loop
loop:
  %a = phi i32 [ %x, %entry ], [ %b, %loop ]
  %b = phi i32 [ %maybe, %entry ], [ %a, %loop ]
  %i = phi i32 [ 0, %entry ], [ %next, %loop ]
  %next = add i32 %i, 1
  %more = icmp ult i32 %i, %count
  br i1 %more, label %loop, label %exit
exit:
  %odd = trunc i32 %count to i1
  %saved = select i1 %odd, i32 %b, i32 %a
  %result = freeze i32 %saved
  ret i32 %result
}

define i32 @choices(i32 %x) {
entry:
  %sum = add nsw i32 %x, 1
  br label %loop
loop:
  %last = phi i32 [ poison, %entry ], [ %fresh, %loop ]
  %first = phi i1 [ true, %entry ], [ false, %loop ]
  %fresh = freeze i32 %sum
  br i1 %first, label %loop, label %exit
exit:
  %delta = sub i32 %fresh, %last
  ret i32 %delta
}
"""
# Keep a fixed native ABI while varying the intrinsic overload, including
# a non-byte integer. Compare only defined results after an overflow.
reversals = """
declare i32 @llvm.bitreverse.i32(i32)
declare i32 @llvm.bswap.i32(i32)
define i32 @frozen_reverse(i32 %x) {
entry:
  %a = add nsw i32 %x, 1
  %b = call i32 @llvm.bitreverse.i32(i32 %a)
  %c = call i32 @llvm.bswap.i32(i32 %b)
  %d = freeze i32 %c
  %same = xor i32 %d, %d
  %overflow = icmp eq i32 %x, 2147483647
  %result = select i1 %overflow, i32 %same, i32 %d
  ret i32 %result
}
"""
for op, bits in (("bitreverse", 13), ("bswap", 16), ("bitreverse", 32),
                 ("bswap", 32), ("bswap", 64), ("bitreverse", 64)):
    if bits != 32:
        reversals += f"declare i{bits} @llvm.{op}.i{bits}(i{bits})\n"
    arg = "%n" if bits < 64 else "%x"
    cast = f"%n = trunc i64 %x to i{bits}" if bits < 64 else ""
    result = "%z" if bits < 64 else "%r"
    extend = f"%z = zext i{bits} %r to i64" if bits < 64 else ""
    reversals += f"""
define i64 @{op}{bits}(i64 %x) {{
entry:
  {cast}
  %r = call i{bits} @llvm.{op}.i{bits}(i{bits} {arg})
  {extend}
  ret i64 {result}
}}
"""
reverse_fns = K.parse_ll(reversals)
assert len(reverse_fns) == 7
for fn in reverse_fns:
    blocks = ", ".join(K.emit_block(b, fn) for b in fn["blocks"])
    ty = K.lean_ty(fn["ret"])
    lines.append(f'def fn_{fn["name"]} : Fn := {{ name := "{fn["name"]}", '
                 f'params := [("x", {ty})], ret := {ty}, blocks := [{blocks}] }}')
# Prove the same source-level specifications for arbitrary inputs. The
# compiler chooses the SSA names, instruction sequence and overloads.
families = []
specs = {}
for width, base in ((8, "char"), (16, "short"), (32, "int"), (64, "long long")):
    for op in ("rotl", "rotr", "umin", "umax", "smin", "smax"):
        name = f"family_{op}{width}"
        signed = op.startswith("s")
        ty = ("signed " if signed else "unsigned ") + base
        if op.startswith("rot"):
            side = "left" if op == "rotl" else "right"
            expr = f"__builtin_rotate{side}{width}(x, y)"
            result = f"(x.rotate{side.capitalize()} y.toNat).toNat"
        else:
            cmp = "<" if op.endswith("min") else ">"
            expr = f"x {cmp} y ? x : y"
            proj = "toInt" if signed else "toNat"
            result = f"(if x.{proj} {cmp} y.{proj} then x.toNat else y.toNat)"
        families.append(f"{ty} {name}({ty} x, {ty} y) {{ return {expr}; }}")
        specs[name] = width, result
compiled = subprocess.check_output(["clang", "-O2", "-S", "-emit-llvm", "-xc", "-", "-o", "-"],
                                   input="\n".join(families), text=True)
emitted = StringIO()
emitted.write("""
theorem privateResult {f : Fn} {args a b}
    (run : Effect.runLocal f 1 (entryState f args {mem := Mem.empty}) = some (.word a))
    (eq : a = b) :
    Effect.runLocal f 1 (entryState f args {mem := Mem.empty}) = some (.word b) := eq ▸ run
""")
parsed = K.parse_ll(compiled)
assert {fn["name"] for fn in parsed} == set(specs)
for fn in parsed:
    K.emit_lean_fn(emitted, fn)
    name = fn["name"]
    width, result = specs[name]
    emitted.write(f"""example (x y : BitVec {width}) :
    Effect.runLocal fn_{name} 1 (entryState fn_{name} [x.toNat,y.toNat] {{mem := Mem.empty}}) =
      some (.word {result}) := by
  refine privateResult (by rfl) ?_
  simp
""")
lines.append(emitted.getvalue())

# Exercise both halves of a funnel, signed and unsigned extrema and both
# absolute value modes. Keep a fixed ABI even for a non-byte operand width.
overloads = {}
probes = {}
for width in (8, 13, 32, 64):
    ty = f"i{width}"
    sign = 1 << (width - 1)
    for op in ("fshl", "fshr", "smin", "smax", "umin", "umax", "abs",
               "uadd.sat", "usub.sat", "sadd.sat", "ssub.sat"):
        funnel = op in ("fshl", "fshr")
        params = f"{ty}, i1 immarg" if op == "abs" else ", ".join([ty] * (3 if funnel else 2))
        symbol = f"llvm.{op}.{ty}"
        overloads[symbol] = f"declare {ty} @{symbol}({params})"
        for flag in ([False, True] if op == "abs" else [False]):
            name = f"{op.replace('.', '_')}{width}" + ("_checked" if flag else "")
            prefix = "" if width == 64 else "\n".join(
                f"  %{a} = trunc i64 %{a}0 to {ty}" for a in "abn")
            a, b, n = (f"%{x}0" if width == 64 else f"%{x}" for x in "abn")
            args = f"{ty} {a}, {ty} {b}"
            if funnel:
                args += f", {ty} {n}"
            elif op == "abs":
                args = f"{ty} {a}, i1 {str(flag).lower()}"
            # At the signed minimum observe only equality of repeated uses.
            freeze = f"""  %f = freeze {ty} %r
  %same = xor {ty} %f, %f
  %overflow = icmp eq {ty} {a}, -{sign}
  %v = select i1 %overflow, {ty} %same, {ty} %f""" if flag else ""
            v = "%v" if flag else "%r"
            ret = f"ret i64 {v}" if width == 64 else f"%z = zext {ty} {v} to i64\n  ret i64 %z"
            overloads[name] = f"""define i64 @{name}(i64 %a0, i64 %b0, i64 %n0) {{
entry:
{prefix}
  %r = call {ty} @{symbol}({args})
{freeze}
  {ret}
}}
"""
            probes[name] = [(sign, sign - 1, 0), (0, 2*sign - 1, width), (1, sign, width + 1),
                            (2*sign - 1, 3, width - 1), (0x123456789abcdef, 0xbad, 2**64 - 1)]
scalar_ir = "\n".join(overloads.values())
scalar_fns = K.parse_ll(scalar_ir)
assert {f["name"] for f in scalar_fns} == set(probes)
for fn in scalar_fns:
    block = K.emit_block(fn["blocks"][0], fn)
    lines.append(f'def fn_{fn["name"]} : Fn := {{ name := "{fn["name"]}", '
                 f'params := [("a0", .i 64), ("b0", .i 64), ("n0", .i 64)], '
                 f'ret := .i 64, blocks := [{block}] }}')
lines.append("""def agrees (f : Fn) (args : List Word) (v : Word) : Bool :=
  let init : Rt := { mem := Mem.empty }
  runEntryValue f 1 args init == some (.word v) &&
    Effect.runLocal f 1 (entryState f args init) == some (.word v)
""")
scalar_checks = 0
reverse_checks = 0
fixture_path = os.path.join(work, "defined.ll")
open(fixture_path, "w").write(fixture + loops + reversals + scalar_ir)
functions = K.parse_ll(fixture)
assert {f["name"] for f in functions} == {
    "spill", "partial_spill", "stable", "masked", "roundtrip", "unchanged",
    "counts", "frozen_count", "zero_count"}
for fn in functions:
    blocks = ", ".join(K.emit_block(b, fn) for b in fn["blocks"])
    lines.append(f'def fn_{fn["name"]} : Fn := {{ name := "{fn["name"]}", '
                 f'params := [("x", .i 32)], ret := .i 32, blocks := [{blocks}] }}')
for fn in K.parse_ll(loops):
    blocks = ", ".join(K.emit_block(b, fn) for b in fn["blocks"])
    lines.append(f'def {fn["name"]} : Fn := {{ name := "{fn["name"]}", '
                 f'params := [("x", .i 32)], ret := .i 32, blocks := [{blocks}] }}')
lines.append("""
def replayRt : Rt := { mem := Mem.empty, choices := fun _ => 123 }

theorem swap_returns (s : System p d) (x y : Word)
    (h : Effect.runLocal swap 6 (entryState swap [x] replayRt) = some (.word y)) :
    Returns (p := p) (d := d) (start (p := p) (d := d) s swap x) y [] := by
  let init := start (p := p) (d := d) s swap x
  have pc : Effect.enter swap [x] replayRt = some (init.cpus 0).control := by rfl
  obtain ⟨_, n, _, path⟩ := local_commutes (p := p) (d := d) binding 0 swap [x] replayRt
    pc h (Steps.single (M := DMA.machine (Effect.platform p) d)
      (DMA.Step.invlpg (base := Effect.platform p) (d := d) init 0 ⟨16⟩))
  refine ⟨_, _, path, ?_, by simp [Effect.setControl]⟩
  simp [accesses]

-- Freeze choices are per dynamic instruction. The second iteration reads
-- the previous frozen result through a phi. No native choice is assumed.
def varying : Rt := { replayRt with choices := fun i => 9 + 7 * i }
#guard Effect.runLocal choices 4 (entryState choices [2147483647] varying) == some (.word 7)
#guard runEntry choices 4 [2147483647] varying == some 7
#guard Effect.runLocal choices 4 (entryState choices [0] varying) == some (.word 0)

-- Missing fuel and shared stores cannot be certified as private computation.
#guard Effect.runLocal swap 5 (entryState swap [3] replayRt) == none
#guard Effect.runLocal fn_spill 4 (entryState fn_spill [3] replayRt) == none
""")
# Check the entire private body with the same prefix checker used by
# Hardware.internal_steps. No external memory response is available here.
lines.append("""def privateReturn (x : Word) : Option Scalar := do
  let r : Rt := { mem := Mem.empty, privateBlocks := [1], choices := fun _ => 123 }
  let .running f ← Effect.enter fn_spill [x] r | none
  let t ← Effect.runInternal f.rt f.block.body
  let .running done := Effect.resume f [] t | none
  let .ret v := Effect.next (fun _ _ _ => none) done | none
  return v
""")
observations = 0
for opt in ("-O0", "-O2"):
    library = os.path.join(work, f"defined{opt}.so")
    subprocess.run(["clang", opt, "-shared", "-fPIC", fixture_path, "-o", library], check=True)
    native = ctypes.CDLL(library)
    for name, cases in probes.items():
        call = getattr(native, name)
        call.argtypes = [ctypes.c_uint64] * 3
        call.restype = ctypes.c_uint64
        for args in cases:
            lines.append(f"#guard agrees fn_{name} {list(args)} {call(*args)}")
            scalar_checks += 1
    for fn in reverse_fns:
        name = fn["name"]
        call = getattr(native, name)
        ty = ctypes.c_uint32 if name == "frozen_reverse" else ctypes.c_uint64
        call.argtypes = [ty]
        call.restype = ty
        for x in (0, 1, 0x7fffffff, 0x0123456789abcdef, 0xffffffffffffffff):
            x = ty(x).value
            expected = call(x)
            lines.append(f"#guard runEntry fn_{name} 4 [{x}] == some {expected}")
            lines.append(f"#guard Effect.runLocal fn_{name} 4 (entryState fn_{name} [{x}] "
                         f"replayRt) == some (.word {expected})")
            reverse_checks += 1
    native.swap.argtypes = [ctypes.c_uint32]
    native.swap.restype = ctypes.c_uint32
    for x in (0, 1, 2, 7, 2147483647, 4294967295):
        expected = native.swap(x)
        assert expected == x
        lines.append(f"#guard runEntry swap 6 [{x}] == some {expected}")
        lines.append(f"example (s : System p d) := swap_returns (p := p) (d := d) "
                     f"s {x} {expected} rfl")
    spill = native.spill
    spill.argtypes = [ctypes.c_uint32]
    spill.restype = ctypes.c_uint32
    for x in (0, 7, 0x12345678, 4294967295):
        expected = spill(x)
        lines.append(f"#guard runEntry fn_spill 4 [{x}] == some {expected}")
        lines.append(f"#guard privateReturn {x} == some (.word {expected})")
    for fn in functions:
        name = fn["name"]
        call = getattr(native, name)
        call.argtypes = [ctypes.c_uint32]
        call.restype = ctypes.c_uint32
        io = "[]"
        if name in ("roundtrip", "spill"):
            io = "[(true, 64, 4), (false, 64, 4)]"
        elif name == "partial_spill":
            io = "[(true, 64, 4), (true, 64, 1), (false, 64, 4)]"
        for x in (0, 7, 0x12345678, 2147483647, 2147483648, 4294967295):
            expected = call(x)
            observations += 1
            lines.append(f"#guard runEntry fn_{name} 4 [{x}] == some {expected}")
            lines.append(f"example (s : System p d) : Returns (p := p) (d := d) "
                         f"(start (p := p) (d := d) s fn_{name} {x}) {expected} {io} := by replay")
# Compare defined uses of freeze. On overflow, observe only the equality
# of two uses. Separately check the actual pre-freeze register in Lean.
casts = {"signed": ("nsw", -128, 127), "unsigned": ("nuw", 0, 255),
         "both": ("nuw nsw", 0, 127)}
narrow_ir = ""
for name, (flags, low, high) in casts.items():
    narrow_ir += f"""
define i32 @narrow_{name}(i32 %x) {{
entry:
  %lo = icmp sge i32 %x, {low}
  %hi = icmp sle i32 %x, {high}
  %ok = and i1 %lo, %hi
  %byte = trunc {flags} i32 %x to i8
  %f = freeze i8 %byte
  %diff = xor i8 %f, %f
  %result = select i1 %ok, i8 %f, i8 %diff
  %out = zext i8 %result to i32
  ret i32 %out
}}
"""
narrow = K.parse_ll(narrow_ir)
assert len(narrow) == len(casts)


def canonical(flags):
    return K.canon_insn(K.parse_one_insn(f"%v = trunc {flags} i32 %x to i8"), str)


assert len({canonical(f) for f in ("", "nsw", "nuw", "nuw nsw")}) == 4
assert canonical("nsw nuw") == canonical("nuw nsw")
lines.append("""def beforeFreeze (f : Fn) (x : Word) : Option Scalar := do
  let .running frame ← Effect.enter f [x] { mem := Mem.empty } | none
  let r ← Effect.runInternal frame.rt (frame.block.body.takeWhile fun s =>
    match s.body with | .freeze .. => false | _ => true)
  r.get "byte"
""")
inputs = (-2147483648, -129, -128, -1, 0, 1, 127, 128, 255, 256, 2147483647)
for fn in narrow:
    name = fn["name"]
    _, low, high = casts[name.removeprefix("narrow_")]
    block = K.emit_block(fn["blocks"][0], fn)
    lines.append(f'def {name} : Fn := {{ name := "{name}", params := [("x", .i 32)], '
                 f'ret := .i 32, blocks := [{block}] }}')
    for x in inputs:
        raw = f"(.word {x % 256})" if low <= x <= high else ".poison"
        lines.append(f"#guard beforeFreeze {name} {x % 2**32} == some {raw}")

# Older Clang releases need the equivalent explicit poison selection.
version = subprocess.check_output(["clang", "-dumpversion"], text=True)
if int(version.split(".")[0]) < 19:
    for flags, _, _ in casts.values():
        narrow_ir = narrow_ir.replace(f"%byte = trunc {flags} i32 %x to i8",
            "%raw = trunc i32 %x to i8\n  %byte = select i1 %ok, i8 %raw, i8 poison")
narrow_path = os.path.join(work, "narrow.ll")
with open(narrow_path, "w") as out:
    out.write(narrow_ir)
for opt in ("-O0", "-O2"):
    library = os.path.join(work, f"narrow{opt}.so")
    subprocess.run(["clang", opt, "-shared", "-fPIC", narrow_path, "-o", library], check=True)
    native = ctypes.CDLL(library)
    for fn in narrow:
        name = fn["name"]
        call = getattr(native, name)
        call.argtypes = [ctypes.c_int32]
        call.restype = ctypes.c_uint32
        for x in inputs:
            expected = call(x)
            lines.append(f"#guard runEntry {name} 4 [{x % 2**32}] == some {expected}")
            lines.append(f"example (s : System p d) : Returns (p := p) (d := d) "
                         f"(start (p := p) (d := d) s {name} {x % 2**32}) {expected} [] := by replay")
open(os.path.join(work, "UB.lean"), "w").write("\n".join(lines) + "\n")
r = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", os.path.join(work, "UB.lean")],
                   cwd=ROOT, capture_output=True, text=True)
print(r.stdout.strip())
if r.returncode != 0:
    print(r.stderr)
    sys.exit(1)
print(f"{2 * len(inputs) * len(narrow)} narrowing observations agree with Clang")
print("8 private spill observations agree with Clang")
print(f"{len(specs)} universal scalar specifications passed")
print(f"{scalar_checks} scalar and private intrinsic observations agree with Clang")
print(f"{reverse_checks} scalar and local reversal observations agree with Clang")
print("12 loop observations agree with Clang and hardware replay")
# Deeper UB surface: shift range, div/rem by zero, INT_MIN / -1, GEP out of
# block bounds, null deref and uninitialised stack reads.
sem = r"""import Klean.Llvm.Summary
open Klean.Llvm
-- Check the rule itself, without picking a convenient dividend.
#guard instrSafe [] (.binop .udiv {} 32 (.reg "x") (.int 32 8))
#guard instrSafe [] (.binop .urem {} 32 (.reg "x") (.int 32 8))
#guard instrSafe [("d", 257)] (.binop .udiv {} 8 (.reg "x") (.reg "d"))
#guard !binopSafe .urem {} 8 none (some 256)
#guard !instrSafe [] (.binop .udiv {} 8 (.reg "x") (.int 8 0))
#guard !instrSafe [] (.binop .urem {} 8 (.reg "x") (.int 8 256))
#guard !instrSafe [] (.binop .udiv {} 32 (.reg "x") (.reg "d"))
#guard !instrSafe [] (.binop .urem {} 32 (.reg "x") .poison)
#guard !instrSafe [] (.binop .udiv {} 32 (.reg "x") .undef)
#guard !instrSafe [] (.binop .udiv {exact := true} 32 (.reg "x") (.int 32 8))
#guard instrSafe [] (.binop .udiv {exact := true} 32 (.int 32 16) (.int 32 8))
#guard !instrSafe [] (.binop .udiv {exact := true} 32 (.int 32 17) (.int 32 8))
#guard instrSafe [] (.trunc 32 8 (.int 32 (-128)) { nsw := true })
#guard !instrSafe [] (.trunc 32 8 (.int 32 128) { nsw := true })
#guard !instrSafe [] (.trunc 32 8 .undef { nuw := true })
#guard !instrSafe [] (.trunc 32 8 (.reg "x") { nuw := true })
#guard instrSafe [("x", 255)] (.trunc 32 8 (.reg "x") { nuw := true })
#guard evalTrunc 8 1 { nsw := true } (.word 255) == .word 1
#guard evalTrunc 8 1 { nsw := true } (.word 1) == .poison
#guard evalTrunc 8 1 { nuw := true } (.word 1) == .word 1
#guard evalTrunc 8 1 { nuw := true } .poison == .poison
def retFn (name : String) (instr : Instr) : Fn :=
  { name := name, params := [], ret := (Ty.i 64),
    blocks := [{ label := "entry", body := [{ result := some "r", body := instr }], term := Term.ret (some (Val.reg "r")) }] }
def binFn (op : BinOp) (fl : Flags) (a b : Val) : Fn :=
  retFn "f" (Instr.binop op fl 32 a b)
#eval (
  runEntry (binFn .shl {} (.int 32 1) (.int 32 33)) 4 [],
  runEntry (binFn .udiv {} (.int 32 5) (.int 32 0)) 4 [],
  runEntry (binFn .srem {} (.int 32 5) (.int 32 0)) 4 [],
  runEntry (binFn .sdiv {} (.int 32 (-2147483648)) (.int 32 (-1))) 4 [],
  runEntry (binFn .shl {} (.int 32 1) (.int 32 31)) 4 [],
  runEntry (binFn .sdiv {} (.int 32 (-6)) (.int 32 2)) 4 [])
def loadFn (ptr : Val) : Fn :=
  { name := "g", params := [], ret := (Ty.i 32),
    blocks := [{ label := "entry", body := [{ result := some "r", body := Instr.load (Ty.i 32) ptr 0 }], term := Term.ret (some (Val.reg "r")) }] }
def allocaFn (storeFirst : Bool) : Fn :=
  { name := "h", params := [], ret := (Ty.i 32),
    blocks := [{ label := "entry", body := [{ result := some "p", body := Instr.alloca (Ty.i 32) none }] ++ (if storeFirst then [{ result := none, body := Instr.store (Ty.i 32) (Val.reg "p") (Val.int 32 42) 0 }] else []) ++ [{ result := some "r", body := Instr.load (Ty.i 32) (Val.reg "p") 0 }], term := Term.ret (some (Val.reg "r")) }] }
def gepFn (idx : Int) : Fn :=
  { name := "k", params := [], ret := (Ty.i 32),
    blocks := [{ label := "entry", body := [{ result := some "p", body := Instr.alloca (Ty.i 32) none }, { result := none, body := Instr.store (Ty.i 32) (Val.reg "p") (Val.int 32 42) 0 }, { result := some "q", body := Instr.gep (Ty.i 32) (Val.reg "p") [{ ty := (Ty.i 64), value := (Val.int 64 idx) }] }, { result := some "r", body := Instr.load (Ty.i 32) (Val.reg "q") 0 }], term := Term.ret (some (Val.reg "r")) }] }
#eval (
  runEntry (loadFn (Val.int 64 0)) 4 [],
  runEntry (loadFn (Val.int 64 8)) 4 [],
  runEntry (allocaFn false) 4 [],
  runEntry (allocaFn true) 4 [],
  runEntry (gepFn 1) 8 [],
  runEntry (gepFn 0) 8 [])
-- Bottom-up summary: callee gets lower rank, safe flags propagate.
def leaf : Fn := { name := "leaf", params := [], ret := (Ty.i 32), blocks := [{ label := "entry", body := [], term := .ret (some (.int 32 1)) }] }
def caller : Fn := { name := "caller", params := [], ret := (Ty.i 32), blocks := [{ label := "entry", body := [{ result := some "x", body := .call { callee := .fn "leaf", args := [], ret := some (Ty.i 32) } }], term := .ret (some (.reg "x")) }] }
#eval (summarize ⟨"m", [caller, leaf], [], []⟩).map (fun s => (s.name, s.rank, s.callees))
#guard (summarize ⟨"m", [caller, leaf], [], []⟩ |>.map (fun s => s.rank)) = [0, 1]
"""
# replace the final `open(..., "UB.lean")` exec section: run a second file
open(os.path.join(work, "Sem.lean"), "w").write(sem)
r2 = subprocess.run(["lake", "env", "lean", os.path.join(work, "Sem.lean")],
                    cwd=ROOT, capture_output=True, text=True)
out2 = r2.stdout.strip()
print(out2)
if r2.returncode != 0 or "(none, none, none, none, some 2147483648, some 4294967293)" not in out2:
    print(r2.stderr)
    sys.exit(1)
if "(none, none, none, some 42, none, some 42)" not in out2:
    print("memory UB mismatch")
    sys.exit(1)
print(f"poison, immediate faults and {observations} Clang observations agree with scalar and hardware replay")
subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                "tests/llvm/Hardware.lean"], cwd=ROOT, check=True)
subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                "tests/llvm/Loop.lean"], cwd=ROOT, check=True)
