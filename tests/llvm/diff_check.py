#!/usr/bin/env python3
"""Differential check: clang-compiled C vs the Lean Klean.Llvm evaluator.

Compiles `tests/llvm/arith.c` to LLVM IR, lowers the functions to
`Klean.Llvm.Fn`, evaluates them with `Klean.Llvm.runEntry` and compares the
results against the native GCC binary (`tests/llvm/arith_main.c`).
"""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "extractor", "llvm"))
sys.path.insert(0, os.path.join(ROOT, "solver", "flow"))
sys.path.insert(0, os.path.join(ROOT, "solver", "isa"))
import extract as K  # noqa: E402


def emit_lean(ir, out, namespace="Arith"):
    fns = K.parse_ll(open(ir).read())
    lines = ["import Klean.Llvm.Semantics", "open Klean.Llvm", "",
             f"namespace {namespace}", ""]
    for fn in fns:
        blocks = ", ".join(K.emit_block(b, fn) for b in fn["blocks"])
        ps = ", ".join(
            f"({json.dumps(pn[1:] if pn.startswith('%') else pn)}, {K.lean_ty(pt)})"
            for pt, pn in zip(fn["ptypes"], fn["pnames"]))
        lines.append(
            f"def fn_{fn['name']} : Fn := {{ name := {json.dumps(fn['name'])}, "
            f"params := [{ps}], ret := {K.lean_ty(fn['ret'])}, "
            f"blocks := [{blocks}] }}")
    lines.append(f"end {namespace}")
    lines += [
        "",
        "def heap (vals : List Nat) (bytes : Nat) : Mem :=",
        "  let (m, b) := Mem.alloc Mem.empty bytes",
        "  let rec go (i : Nat) (mm : Mem) (vs : List Nat) : Mem :=",
        "    match vs with",
        "    | [] => mm",
        "    | v :: r => go (i + 1) ((Mem.storeLE mm b (i * 4) 4 v).getD mm) r",
        "  go 0 m vals",
        "def base : Word := ptrOf 1 0",
        "#eval (runEntry Arith.fn_add_u32 20 [2, 3], runEntry Arith.fn_add_u32 20 [4000000000, 3000000000])",
        "#eval (runEntry Arith.fn_sub_u32 20 [2, 3], runEntry Arith.fn_mul_u32 20 [6, 7])",
        "#eval (runEntry Arith.fn_bits 20 [0xAB], runEntry Arith.fn_clamp_u32 20 [5, 3], runEntry Arith.fn_clamp_u32 20 [2, 3])",
        "#eval (runEntry Arith.fn_trip 2000 [0], runEntry Arith.fn_trip 2000 [6])",
        "#eval (runEntry Arith.fn_sw 20 [0], runEntry Arith.fn_sw 20 [1], runEntry Arith.fn_sw 20 [7])",
        "#eval (runEntry Arith.fn_field_sum 20 [base] { mem := heap [7, 9] 8 }, "
        "runEntry Arith.fn_arr_sum 20 [base, 0] { mem := heap [4,5,6] 12 }, "
        "runEntry Arith.fn_arr_sum 20 [base, 1] { mem := heap [4,5,6] 12 })",
    ]
    open(out, "w").write("\n".join(lines) + "\n")


def main():
    work = sys.argv[1] if len(sys.argv) > 1 else "/tmp/klean-llvm-diff"
    os.makedirs(work, exist_ok=True)
    src = os.path.join(ROOT, "tests/llvm/arith.c")
    main_c = os.path.join(ROOT, "tests/llvm/arith_main.c")
    ir = os.path.join(work, "arith.ll")
    subprocess.run(["clang", "-O1", "-S", "-emit-llvm", "-o", ir, src], check=True)
    native = os.path.join(work, "arith_native")
    subprocess.run(["gcc", "-O1", src, main_c, "-o", native], check=True)
    native_out = subprocess.run([native], capture_output=True, text=True, check=True).stdout
    lean = os.path.join(work, "Arith.lean")
    emit_lean(ir, lean)
    env = dict(os.environ)
    env["PATH"] = "/root/.elan/bin:" + env.get("PATH", "")
    r = subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        print(r.stdout)
        print(r.stderr, file=sys.stderr)
        return 1
    print("native:")
    print(native_out.strip())
    print("lean:")
    print(r.stdout.strip())
    import re
    nat_vals = [int(x) for x in re.findall(r"[0-9]+", native_out)]
    lean_vals = [int(x) for x in re.findall(r"some ([0-9]+)", r.stdout)]
    if nat_vals != lean_vals:
        print("VALUE MISMATCH")
        print("native", nat_vals)
        print("lean  ", lean_vals)
        return 1
    print(f"{len(nat_vals)} values agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
