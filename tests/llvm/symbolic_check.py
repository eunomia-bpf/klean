"""Compile input families and replay universally quantified specifications."""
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
out.write("""import Solver.Llvm.Symbolic
import EnvSpec.Asm
open Klean.Llvm Klean.Llvm.Symbolic
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
""")


def emit(text):
    for fn in K.parse_ll(text):
        K.emit_lean_fn(out, fn)


def check(name, args, post, init="(fun _ => {mem := Mem.empty})"):
    out.write(f"example : Valid (Symbolic.summarize fn_{name} fn_{name}.blocks.length "
              f"{args} {init}) (fun _ => True) ({post}) := by llvm_paths\n")


# Each table supplies C and BitVec operations. No SSA names, block labels or
# manual stepping enter the specifications.
operations = [(3, "^", "^^^"), (17, "&", "&&&"), (251, "|", "|||"), (1021, "^", "^^^")]
observations = 0
for w, ty in [(32, "unsigned"), (64, "unsigned long long")]:
    cases = "".join(f"case {key}: return a {op} b;\n" for key, op, _ in operations)
    extension = "c" if w == 32 else "cpp"
    source = work / f"family{w}.{extension}"
    linkage = 'extern "C"' if extension == "cpp" else ""
    source.write_text(f"""
{linkage}
{ty} dispatch{w}({ty} op, {ty} a, {ty} b) {{
    switch (op) {{ {cases} default: return a + b; }}
}}
{linkage}
int widen{w}({ty} op, signed char a, unsigned char b) {{
    return op < 19 ? a : b;
}}
""")
    ir = subprocess.check_output(["clang", "-O1", "-S", "-emit-llvm", source, "-o", "-"], text=True)
    emit(ir)
    expected = "".join(f"if i.1.toNat = {k} then (i.2.2 {op} i.2.1).toNat else "
                       for k, _, op in operations)
    args = f"(fun i : BitVec {w} × BitVec {w} × BitVec {w} => [i.1.toNat,i.2.1.toNat,i.2.2.toNat])"
    check(f"dispatch{w}", args, f"fun i _ x => x = .word ({expected}(i.2.2 + i.2.1).toNat)")
    check(f"widen{w}", f"(fun i : BitVec {w} × BitVec 8 × BitVec 8 => "
          "[i.1.toNat,i.2.1.toNat,i.2.2.toNat])",
          "fun i _ x => x = .word (if i.1.toNat < 19 then (i.2.1.signExtend 32).toNat "
          "else (i.2.2.zeroExtend 32).toNat)")
    # Force both conditional edges even when the C compiler prefers select.
    emit(f"""define i{w} @choose{w}(i{w} %op, i{w} %x, i{w} %y) {{
entry:
  %c = icmp ult i{w} %op, 19
  br i1 %c, label %yes, label %no
yes:
  ret i{w} %x
no:
  ret i{w} %y
}}
""")
    check(f"choose{w}", args, "fun i _ x => x = .word "
          "(if i.1.toNat < 19 then i.2.1.toNat else i.2.2.toNat)")
    for flag in ("nsw", "nuw"):
        name = f"freeze_{flag}{w}"
        emit(f"""define i{w} @{name}(i{w} %a, i{w} %b) {{
entry:
  %x = add {flag} i{w} %a, %b
  %y = freeze i{w} %x
  %r = xor i{w} %y, %y
  ret i{w} %r
}}
""")
        check(name, args, "fun _ _ x => x = .word 0",
              "(fun i => {mem := Mem.empty, choices := fun _ => i.1.toNat})")

    so = work / f"family{w}.so"
    subprocess.run(["clang", "-shared", "-fPIC", "-O2", source, "-o", so], check=True)
    native = getattr(ctypes.CDLL(str(so)), f"dispatch{w}")
    native.restype = getattr(ctypes, f"c_uint{w}")
    native.argtypes = [native.restype] * 3
    for op in [k for k, _, _ in operations] + [0, 2**w - 1]:
        for a, b in [(0, 1), (2**w - 1, 2), (12345, 65432)]:
            out.write(f"""#guard (((Symbolic.summarize fn_dispatch{w} 8
  (fun _ => [{op},{a},{b}]) (fun _ => {{mem := Mem.empty}})).eval ()).map Prod.snd)
  == some (.word {native(op, a, b)})
""")
            observations += 1

# Lookalikes and non-scalar overloads must stay outside local execution.
call = "%r = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %x, i32 %y)"
for invalid in [call.replace("i32(", "i16("), call.replace("@llvm", "@other"),
                call.replace("i32 %y", "i16 %y"), call.replace("i32", "<2 x i32>"),
                call + ' [ "deopt"(i32 0) ]']:
    assert "Instr.checked" not in K.emit_insn(K.parse_one_insn(invalid))
fields = [K.parse_one_insn(f"%v = extractvalue {{ i32, i1 }} %r, {idx}") for idx in (0, 1, 2)]
assert K.canon_insn(fields[0], str) != K.canon_insn(fields[1], str)
assert "Instr.extram" in K.emit_insn(fields[2])

# Overflow is a defined bit even when the wrapped field is used on that
# edge. Freeze a poisoned projection with an arbitrary dynamic choice.
for w in (7, 32, 64):
    ty = f"{{ i{w}, i1 }}"
    for signed in ("s", "u"):
        for op, symbol in [("add", "+"), ("sub", "-"), ("mul", "*")]:
            name = f"wrap_{signed}{op}{w}"
            emit(f"""define i{w} @{name}(i{w} %x, i{w} %y) {{
entry:
  %pair = call {ty} @llvm.{signed}{op}.with.overflow.i{w}(i{w} %x, i{w} %y)
  %failed = extractvalue {ty} %pair, 1
  br i1 %failed, label %wrap, label %ok
wrap:
  %value = extractvalue {ty} %pair, 0
  ret i{w} %value
ok:
  ret i{w} 0
}}
""")
            check(name, f"(fun i : BitVec {w} × BitVec {w} => [i.1.toNat,i.2.toNat])",
                  f"fun i _ x => x = .word (if i.1.{signed}{op}Overflow i.2 "
                  f"then (i.1 {symbol} i.2).toNat else 0)")
    for idx, bits in enumerate((w, 1)):
        name = f"freeze_field{idx}_{w}"
        emit(f"""define i{bits} @{name}(i{w} %x) {{
entry:
  %pair = call {ty} @llvm.uadd.with.overflow.i{w}(i{w} %x, i{w} poison)
  %value = extractvalue {ty} %pair, {idx}
  %frozen = freeze i{bits} %value
  ret i{bits} %frozen
}}
""")
        check(name, f"(fun i : BitVec {w} × BitVec {bits} => [i.1.toNat])",
              "fun i _ x => x = .word i.2.toNat",
              "(fun i => {mem := Mem.empty, choices := fun _ => i.2.toNat})")

# Exercise typed aggregate GEP even on compilers that emit byte GEPs.
layout = 'target datalayout = "e-i64:64"\n'
for tag, fields, pad in [("natural", "{ i8, i32, i8 }", 3), ("packed", "<{ i8, i32, i8 }>", 0)]:
    name = f"copy_{tag}"
    emit(layout + f"""%S = type {fields}
define void @{name}(ptr %src, ptr %dst) {{
entry:
  %p = getelementptr %S, ptr %src, i64 0, i32 2
  %a = load i8, ptr %p, align 1
  %q = getelementptr %S, ptr %src, i64 0, i32 1
  %b = load i32, ptr %q, align 1
  %lo = trunc i32 %b to i8
  store i8 %a, ptr %dst, align 1
  %next = getelementptr i8, ptr %dst, i64 1
  store i8 %lo, ptr %next, align 1
  ret void
}}
""")
    out.write(f"""def init_{tag} (i : UInt8 × UInt8) : Rt :=
  let bytes := List.replicate {1 + pad} (0 : UInt8) ++ [i.1,0,0,0,i.2] ++ List.replicate {pad} 0
  let src : Data := ⟨bytes, List.replicate bytes.length true, List.replicate bytes.length false⟩
  {{mem := ((Mem.mk 2 [(1,src)]).alloc 2).1, privateBlocks := [1,2]}}
""")
    check(name, "(fun _ => [ptrOf 1 0, ptrOf 2 0])",
          "fun i r _ => r.mem.readByte 2 0 = some i.2 ∧ r.mem.readByte 2 1 = some i.1 ∧ "
          "r.mem.hasPoison 2 0 2 = false",
          f"init_{tag}")
    for addr, private in [(0, "[1]"), (1, "[1,2]")]:
        out.write(f"""#guard ((Symbolic.summarize fn_{name} 1 (fun _ => [ptrOf 1 0, ptrOf 2 {addr}])
  (fun i => {{init_{tag} i with privateBlocks := {private}}})).eval (1,2)).isNone
""")

out.write("""#guard ((dispatch (fun _ : Unit => none)
  (fun _ => .leaf (fun _ => some (⟨fn_dispatch32, fn_dispatch32.blocks.head!,
    {mem := Mem.empty}⟩, .word 0))) "entry" []).eval ()).isNone
#guard ((Symbolic.summarize fn_dispatch32 1 (fun _ => [0,1,2])
  (fun _ => {mem := Mem.empty})).eval ()).isNone
""")
proof = work / "Families.lean"
proof.write_text(out.getvalue())
subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)
print(f"Symbolic path families passed, {observations} native Clang observations agree")
