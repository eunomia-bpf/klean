#!/usr/bin/env python3
"""nsw/nuw overflow trap check: at -O1 clang marks signed `a+b` as `nsw`
(traps on overflow in Klean.Llvm) while unsigned `a+b` wraps (`some 0`)."""
import json, os, subprocess, sys
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import kernel_extract as K
work = sys.argv[1] if len(sys.argv) > 1 else "/tmp/klean-llvm-ub"
os.makedirs(work, exist_ok=True)
ir = os.path.join(work, "ub.ll")
subprocess.run(["clang", "-O1", "-S", "-emit-llvm", "-o", ir,
                os.path.join(ROOT, "tests/llvm/ub.c")], check=True)
fns = {f["name"]: f for f in K.parse_ll(open(ir).read())}
lines = ["import Klean.Llvm.Semantics", "open Klean.Llvm", ""]
for name in ("ov", "nv"):
    fn = fns[name]
    blocks = ", ".join(K.emit_block(b, fn) for b in fn["blocks"])
    ps = ", ".join(f"({json.dumps(pn[1:])}, {K.lean_ty(pt)})" for pt, pn in zip(fn["ptypes"], fn["pnames"]))
    lines.append(f"def fn_{name} : Fn := {{ name := {json.dumps(name)}, params := [{ps}], "
                 f"ret := {K.lean_ty(fn['ret'])}, blocks := [{blocks}] }}")
lines += ["#eval (runEntry fn_ov 20 [2147483647, 1] |>.map (fun _ => 0), "
          "runEntry fn_nv 20 [4294967295, 1])"]
open(os.path.join(work, "UB.lean"), "w").write("\n".join(lines) + "\n")
r = subprocess.run(["lake", "env", "lean", os.path.join(work, "UB.lean")],
                   cwd=ROOT, capture_output=True, text=True)
print(r.stdout.strip())
if r.returncode != 0 or "(none, some 0)" not in r.stdout:
    print(r.stderr)
    sys.exit(1)
print("ub trap ok")
