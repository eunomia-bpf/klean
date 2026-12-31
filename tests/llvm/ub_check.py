#!/usr/bin/env python3
"""Check deferred poison separately from division and memory faults."""
import ctypes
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
open Klean.Llvm

def pureSteps : Nat → Effect.Control → Option Scalar
  | fuel + 1, .running frame =>
    match Effect.next (fun _ _ _ => none) frame with
    | .tau t => pureSteps fuel t
    | .ret x => some x
    | .vis .. => none
  | _, _ => none

def observed (f : Fn) (x : Word) : Option Scalar := do
  pureSteps 10 (← Effect.enter f [x] { mem := Mem.empty })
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
define i32 @unchanged(i32 %x) {
entry:
  %a = freeze i32 %x
  ret i32 %a
}
"""
fixture_path = os.path.join(work, "defined.ll")
open(fixture_path, "w").write(fixture)
functions = K.parse_ll(fixture)
assert {f["name"] for f in functions} == {"stable", "masked", "unchanged"}
for fn in functions:
    blocks = ", ".join(K.emit_block(b, fn) for b in fn["blocks"])
    lines.append(f'def fn_{fn["name"]} : Fn := {{ name := "{fn["name"]}", '
                 f'params := [("x", .i 32)], ret := .i 32, blocks := [{blocks}] }}')
for opt in ("-O0", "-O2"):
    library = os.path.join(work, f"defined{opt}.so")
    subprocess.run(["clang", opt, "-shared", "-fPIC", fixture_path, "-o", library], check=True)
    native = ctypes.CDLL(library)
    for fn in functions:
        name = fn["name"]
        call = getattr(native, name)
        call.argtypes = [ctypes.c_uint32]
        call.restype = ctypes.c_uint32
        for x in (0, 7, 2147483647, 4294967295):
            expected = call(x)
            lines.append(f"#guard runEntry fn_{name} 4 [{x}] == some {expected}")
            lines.append(f"#guard observed fn_{name} {x} == some (.word {expected})")
open(os.path.join(work, "UB.lean"), "w").write("\n".join(lines) + "\n")
r = subprocess.run(["lake", "env", "lean", os.path.join(work, "UB.lean")],
                   cwd=ROOT, capture_output=True, text=True)
print(r.stdout.strip())
if r.returncode != 0:
    print(r.stderr)
    sys.exit(1)
# Deeper UB surface: shift range, div/rem by zero, INT_MIN / -1, GEP out of
# block bounds, null deref and uninitialised stack reads.
sem = r"""import Klean.Llvm.Summary
open Klean.Llvm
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
print("poison, immediate faults and 24 Clang observations agree")
subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                "tests/llvm/Hardware.lean"], cwd=ROOT, check=True)

