"""Compare defined spill observations and prove the symbolic store payloads."""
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
out.write("""import Solver.Llvm.Symbolic.Store
import Solver.Llvm.Summary
import EnvSpec.Asm
open Klean.Llvm Klean.Llvm.Symbolic.Store
#guard !instrSafe [] (.binop .or {disjoint := true} 8 (.reg "x") (.reg "y"))
#guard !instrSafe [] (.binop .or {disjoint := true} 8 .undef (.int 8 1))
#guard instrSafe [] (.binop .or {disjoint := true} 8 (.int 8 1) (.int 8 2))
#guard !instrSafe [] (.zext 8 16 (.int 8 (-1)) true)
#guard !instrSafe [] (.zext 8 16 .undef true)
#guard instrSafe [] (.zext 8 16 (.int 8 127) true)
""")


def canonical(text):
    return K.canon_insn(K.parse_one_insn("%v = " + text), str)


def families(w):
    yield ("disjoint", w, f"or disjoint i{w} %x, %y",
           f"%overlap = and i{w} %x, %y\n  %ok = icmp eq i{w} %overlap, 0",
           "(x &&& y).toNat = 0", "(x ||| y).toNat")
    yield ("nneg", 2 * w, f"zext nneg i{w} %x to i{2*w}",
           f"%ok = icmp sge i{w} %x, 0", "x.msb = false", "x.toNat")

    for flag in ("nsw", "nuw"):
        # Compute the admissibility test with a wider operation in native IR.
        ext = "sext" if flag == "nsw" else "zext"
        wide = w * 2
        guard = f"""%lhs = {ext} i{w} %x to i{wide}
  %rhs = {ext} i{w} %y to i{wide}
  %sum = add i{wide} %lhs, %rhs
  %low = trunc i{wide} %sum to i{w}
  %back = {ext} i{w} %low to i{wide}
  %ok = icmp eq i{wide} %sum, %back"""
        test = (f"({-(1 << (w - 1))} : Int) ≤ x.toInt + y.toInt ∧ "
                f"x.toInt + y.toInt < {1 << (w - 1)}" if flag == "nsw"
                else f"x.toNat + y.toNat < {1 << w}")
        yield flag, w, f"add {flag} i{w} %x, %y", guard, test, "(x + y).toNat"


# Use only the equality of two uses of a frozen poison word in native code.
# In Lean check both the unfrozen payload and every possible frozen choice.
ir = []
widths = {}
for w in (8, 16, 32):
    for flag, bits, op, guard, condition, result in families(w):
        assert canonical(op) != canonical(op.replace(flag + " ", ""))
        for frozen in (False, True):
            name = f"{flag}{w}_{int(frozen)}"
            widths[name] = w, bits
            before = f"%chosen = freeze i{bits} %v" if frozen else ""
            store = "%chosen" if frozen else "%v"
            after = f"%f = freeze i{bits} %read" if not frozen else ""
            obs = "%read" if frozen else "%f"
            text = f"""
define i{bits} @{name}(i{w} %x, i{w} %y) {{
entry:
  %p = alloca i{bits}
  %v = {op}
  {before}
  store i{bits} {store}, ptr %p
  %read = load i{bits}, ptr %p
  {after}
  %same = xor i{bits} {obs}, {obs}
  {guard}
  %out = select i1 %ok, i{bits} {obs}, i{bits} %same
  ret i{bits} %out
}}
"""
            ir.append(text)
            fn, = K.parse_ll(text)
            K.emit_lean_fn(out, fn)
            bad = ".word k.toNat" if frozen else ".poison"
            out.write(f"""example (x y : BitVec {w}) (k : BitVec {bits}) :
    check (entryState fn_{name} [x.toNat, y.toNat]
      {{mem := Mem.empty, choices := fun _ => k.toNat}})
      fn_{name}.blocks.head!.body (fun n _ v =>
        n = {bits} \u2227 v = if {condition} then .word {result} else {bad}) := by
  llvm_payload
""")

# Optimizers infer promises from masks. Check the source contracts
# independently of whether a particular compiler emits the flags.
compiled = 0
for w, ty in [(16, "unsigned short"), (32, "unsigned"), (64, "unsigned long long")]:
    mask = ((1 << w) - 1) // 257
    other = (1 << w) - 1 - mask
    low = (1 << (w - 1)) - 1
    language = "c++" if w == 32 else "c"
    linkage = 'extern "C"' if language == "c++" else ""
    src = f"""
{linkage} void merge{w}({ty} x, {ty} y, {ty} *p) {{
    *p = (x & {mask}ULL) | (y & ~{mask}ULL);
}}
"""
    specs = {f"merge{w}": ("x y", "x.toNat, y.toNat", w,
                            f"((x &&& {mask}) ||| (y &&& {other})).toNat")}
    if w < 64:
        src += f"""
{linkage} void widen{w}({ty} x, unsigned long long *p) {{
    *p = x & {low};
}}
"""
        specs[f"widen{w}"] = ("x", "x.toNat", 64, f"(x &&& {low}).toNat")
    text = subprocess.check_output(["clang", "-O2", "-x", language, "-S", "-emit-llvm",
                                    "-o", "-", "-"], input=src, text=True)
    for fn in K.parse_ll(text):
        name = fn["name"]
        variables, args, bits, result = specs.pop(name)
        K.emit_lean_fn(out, fn)
        out.write(f"""example ({variables} : BitVec {w}) :
    check (entryState fn_{name} [{args}, ptrOf 1 0] {{mem := Mem.empty}})
      fn_{name}.blocks.head!.body (fun n _ v =>
        n = {bits} ∧ v = .word {result}) := by
  llvm_payload
""")
        compiled += 1
    assert not specs

source = work / "flags.ll"
source.write_text("".join(ir))
checks = 0
for level in ("-O0", "-O2"):
    lib = work / f"flags{level}.so"
    subprocess.run(["clang", level, "-shared", "-fPIC", source, "-o", lib], check=True)
    native = ctypes.CDLL(str(lib))
    for name, (w, bits) in widths.items():
        call = getattr(native, name)
        call.argtypes = [getattr(ctypes, f"c_uint{w}")] * 2
        call.restype = getattr(ctypes, f"c_uint{bits}")
        sign = 1 << (w - 1)
        for x, y in [(0, 0), (1, 1), (sign - 1, sign), (sign, sign), (2 * sign - 1, 0)]:
            expected = call(x, y)
            out.write(f"#guard runEntry fn_{name} 1 [{x}, {y}] == some {expected}\n")
            checks += 1

path = work / "Flags.lean"
path.write_text(out.getvalue())
subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path], cwd=ROOT, check=True)
print(f"{len(widths)} IR and {compiled} C/C++ payload proofs and {checks} Clang observations passed")
