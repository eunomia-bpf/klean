#!/usr/bin/env python3
"""Differential equivalence check: relational LLVM semantics against native binaries.

Compiles two versions of a small C program (a bugfix / refactor pair) to
LLVM IR, lowers both to `Klean.Llvm.Fn`, and checks:
  * `Klean.Llvm.checkVectors` agrees on every test vector, and
  * every comparison with the native clang -O1 build matches; and
  * the signed division traps (b = 0, INT_MIN / -1) evaluate to `none`
    while a defined division matches natively.
"""
import hashlib
import json
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "extractor", "llvm"))
sys.path.insert(0, os.path.join(ROOT, "solver", "flow"))
sys.path.insert(0, os.path.join(ROOT, "solver", "isa"))
sys.path.insert(0, os.path.join(ROOT, "solver", "llvm"))
import extract as K  # noqa: E402
import equiv  # noqa: E402

SRC_OLD = r"""
#include <stdint.h>
struct pt { uint32_t x; uint32_t y; };
uint32_t sum2(uint32_t a, uint32_t b) { return a + b; }
uint32_t add1(uint32_t x) { return x + 1; }
uint32_t fsum(struct pt *p) { return p->x + p->y; }
int32_t sdiv1(int32_t a, int32_t b) { return a / b; }
"""
# bugfix: `add1` written as `x + 1 + 0` and `sum2` through a temporary.
SRC_NEW = r"""
#include <stdint.h>
struct pt { uint32_t x; uint32_t y; };
uint32_t sum2(uint32_t a, uint32_t b) { uint32_t t = a + b; return t; }
uint32_t add1(uint32_t x) { return 1 + x; }
uint32_t fsum(struct pt *p) { uint32_t a = p->x; uint32_t b = p->y; return a + b; }
"""


def emit_fns(ir, fns, namespace, extra_suffix=""):
    lines = [f"namespace {namespace}", ""]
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
    return lines


def check_retirement(work, command, report):
    pack = Path(work) / "retirement.toml"
    trace = pack.with_suffix(".json")

    def replay(profile, rows, error=None, base=64, size=8):
        single = "cpu = 0\n" if profile == "sequential" else ""
        pack.write_text(f'profile = "{profile}"\nbase = {base}\nsize = {size}\n'
                        f'trace = "{trace.name}"\n{single}')
        trace.write_text(json.dumps(rows))
        result = subprocess.run([*command, "--retirement-pack", pack], cwd=ROOT,
                                capture_output=True, text=True)
        data = json.loads(Path(report).read_text())
        if error:
            assert result.returncode and error in result.stderr, result.stderr
            assert data["status"] == "unproved"
            return
        assert not result.returncode, result.stderr
        region = data["region_retirement"]
        assert region["trace_sha256"] == hashlib.sha256(trace.read_bytes()).hexdigest()
        assert region["coverage"] == "LocallyCertified" and region["events"] == len(rows)
        assert data["coverage"]["ConditionallyMachineVerified"] == 0
        assert data["coverage"]["ClosedForProperty"] == 0

    first = ["memWrite", 0, "normal", 64, 1, 9, "none"]
    last = ["memWrite", 1, "atomic", 71, 1, 12, "release"]
    publish = ["fence", 1, "dmaWmb"]
    # CPU 0 can resume while CPU 1 is still in a nested handler.
    nested = [first, ["fence", 0, "dmaWmb"], ["irqDeliver", 0, 2],
              ["irqDeliver", 1, 2], ["irqDeliver", 1, 3], ["irqReturn", 0, 2],
              publish, last, ["irqReturn", 1, 3], ["irqReturn", 1, 2]]
    replay("device", nested + [publish, ["memWrite", 1, "normal", 72, 1, 2, "none"]])
    replay("device", nested + [["fence", 0, "dmaWmb"], ["fence", 1, "mfence"]], "is false")
    replay("device", nested[:-1] + [publish], "is false")
    replay("device", nested[:-2] + nested[-2:][::-1] + [publish], "is false")
    replay("x86Tso", [first, ["fence", 0, "compilerBarrier"]], "is false")
    replay("x86Tso", [first, ["atomicRMW", 0, 72, 1, 1, 2, "locked"]])
    replay("sc", [first, last], base=0, size=2**64)
    replay("sequential", [first])
    replay("sequential", [last], "another CPU")
    replay("device", [first], "wrapping", base=2**64 - 1)
    replay("sc", [["memWrite", 0, "normal", 64, 2, 1, "none"]], "byte transaction")
    replay("sc", [["irqRaise", 0, 1]], "unknown projected event")


def check_structural_cli(work, old, new):
    pack = os.path.join(work, "pairs.toml")
    flow = os.path.join(work, "flow.toml")
    report = os.path.join(work, "structural.json")
    open(flow, "w").write('[functions.sum2]\nentry = []\nexit = []\n')
    open(pack, "w").write('[equiv]\npairs = [["sum2", "sum2"], ["add1", "add1"]]\n'
                          'flow_pack = "flow.toml"\n')
    command = [os.path.join(ROOT, ".lake/build/bin/klean-solve"), "equiv", old, new,
               "--pack", pack, "--json", report]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    data = json.load(open(report))
    assert data["status"] == "proved" and data["flow_certificates"] == 4
    check_retirement(work, command, report)
    # The same manifest also supports explicit single-symbol selection.
    subprocess.run([*command, "--fn", "add1"], cwd=ROOT, check=True, capture_output=True)
    assert json.load(open(report))["flow_certificates"] == 2
    for symbol in ("fsum", "missing"):
        failed = subprocess.run([*command, "--fn", symbol], cwd=ROOT, capture_output=True)
        assert failed.returncode != 0
        assert json.load(open(report))["status"] == "unproved"
    changed = os.path.join(work, "changed.ll")
    open(changed, "w").write(open(new).read().replace("add i32", "add nsw i32"))
    failed = subprocess.run([*command[:3], changed, *command[4:]], cwd=ROOT, capture_output=True)
    assert failed.returncode != 0, "changed arithmetic definedness was accepted"
    assert json.load(open(report))["status"] == "unproved"


def check_quiescence(work, old, new):
    """Keep both worlds identical in effect while mutating only hardware evidence."""
    pack = os.path.join(work, "quiet.toml")
    command = [os.path.join(ROOT, ".lake/build/bin/klean-solve"), "equiv", old, new, "--pack", pack]
    double = [["raise", 7], ["raise", 7], ["deliver", 0], ["resume", 0]]

    def replay(irq=double, dma=("submit", "complete"), posted=("write", "readback")):
        with open(pack, "w") as out:
            out.write('[equiv]\npairs = [["sum2", "sum2"]]\nflow_pack = "flow.toml"\n'
                      '[equiv.quiescence]\nvector = 41\ndevice = 7\nregister = 256\n'
                      f'interrupts = {json.dumps(irq)}\ntransfers = {json.dumps(dma)}\n'
                      f'posted = {json.dumps(posted)}\n')
        return subprocess.run(command, cwd=ROOT, capture_output=True, text=True)

    valid = replay()
    assert valid.returncode == 0, valid.stderr
    report = json.loads(valid.stdout)
    assert report["quiescence_script"]["interrupts"] == double
    assert report["coverage"]["ConditionallyMachineVerified"] == 0
    assert report["coverage"]["ClosedForProperty"] == 0
    # All these failures must come from the kernel replay.
    for mutation in (
            dict(irq=[["raise", 8], *double[1:]]),
            dict(irq=double[:3] + [["raise", 7], ["resume", 0]]),
            dict(irq=double[:3] + [["resume", 1]]),
            dict(irq=double[:3] + [["raise", 7], ["deliver", 0], ["resume", 0], ["resume", 0]]),
            dict(irq=[["deliver", 0], ["resume", 0]]),
            dict(dma=["complete", "submit"]),
            dict(dma=["submit"]),
            dict(posted=["readback", "write"]),
            dict(posted=[])):
        bad = replay(**mutation)
        assert bad.returncode and "is false" in bad.stderr, (mutation, bad.stderr)
    for malformed in ([["raise", True]], [["deliver", -1]], [["unexpected", 0]]):
        bad = replay(irq=malformed)
        assert bad.returncode and "equivalence unproved" in bad.stderr, bad.stderr


def check_pattern_widths():
    """A declarative operand must equal the one emitted for the same call."""
    call = {"op": "call", "callee": "put", "indirect": False,
            "args": ["@byte", "-1"], "arg_tys": ["ptr", "i8"]}
    fn = {"blocks": [("entry", [call])]}
    rendered = equiv.call_pattern(["put", "@byte", "-1"], "publication", [fn])
    assert rendered == '("put", [(Val.glob "byte"), (Val.int 8 (255))])', rendered
    assert K.lean_call(call).find(rendered[len('("put", '):-1]) >= 0

    def sink(ty, value):
        return dict(call, callee="sink", args=[value], arg_tys=[ty])

    # Another call with the same callee and arity cannot choose the width.
    for calls in ([sink("i8", "1"), sink("i32", "7")], [sink("i32", "7"), sink("i8", "1")]):
        fns = [{"blocks": [("entry", [ins])]} for ins in calls]
        rendered = equiv.call_pattern(["sink", "7"], "reception", fns)
        assert rendered == '("sink", [(Val.int 32 (7))])', rendered
        absent = equiv.call_pattern(["sink", "9"], "handoff readback", fns)
        assert absent == '("sink", [(Val.int 64 (9))])', absent
    for calls in ([sink("i8", "7"), sink("i32", "7")], [sink("i32", "7"), sink("i8", "7")]):
        try:
            equiv.call_pattern(["sink", "7"], "reception", [{"blocks": [("entry", calls)]}])
        except ValueError as err:
            assert "ambiguous reception operand widths" in str(err), err
        else:
            raise AssertionError("an ambiguous literal width was accepted")


def main():
    check_pattern_widths()
    work = sys.argv[1] if len(sys.argv) > 1 else "/tmp/klean-llvm-equiv"
    os.makedirs(work, exist_ok=True)
    c_old = os.path.join(work, "old.c")
    c_new = os.path.join(work, "new.c")
    open(c_old, "w").write(SRC_OLD)
    open(c_new, "w").write(SRC_NEW)
    ir_old = os.path.join(work, "old.ll")
    ir_new = os.path.join(work, "new.ll")
    for c, ir in ((c_old, ir_old), (c_new, ir_new)):
        subprocess.run(["clang", "-O1", "-S", "-emit-llvm", "-o", ir, c], check=True)
    old = {f["name"]: f for f in K.parse_ll(open(ir_old).read())}
    new = {f["name"]: f for f in K.parse_ll(open(ir_new).read())}
    lines = ["import Klean.Llvm.Equiv", "open Klean.Llvm", ""]
    lines += emit_fns(ir_old, [old[n] for n in ("sum2", "add1")], "Old")
    lines += emit_fns(ir_new, [new[n] for n in ("sum2", "add1")], "New")
    lines += emit_fns(ir_old, [old["fsum"]], "OldS")
    lines += emit_fns(ir_new, [new["fsum"]], "NewS")
    lines += emit_fns(ir_old, [old["sdiv1"]], "OldD")
    lines += [
        "",
        "def heap (xs : List Nat) : Mem :=",
        "  let (m0, b) := Mem.alloc Mem.empty 8",
        "  let x0 := xs.head?.getD 0",
        "  let x1 := (xs.drop 1).head?.getD 0",
        "  let m1 := (Mem.storeLE m0 b 0 4 x0).getD m0",
        "  let m2 := (Mem.storeLE m1 b 4 4 x1).getD m1",
        "  m2",
        "def base : Word := ptrOf 1 0",
        f"#eval [",
        f"  (checkVectors Old.fn_sum2 New.fn_sum2 [{{ args := [0,0], fuel := 200 }}, "
        f"{{ args := [4294967295,1], fuel := 200 }}, {{ args := [123,456], fuel := 200 }}]),",
        f"  (checkVectors Old.fn_add1 New.fn_add1 [{{ args := [0], fuel := 200 }}, "
        f"{{ args := [4294967295], fuel := 200 }}, {{ args := [7], fuel := 200 }}]),",
        f"  (checkVectors OldS.fn_fsum NewS.fn_fsum [",
        f"    {{ args := [base], fuel := 200, rt := {{ mem := heap [3,4] }} }},",
        f"    {{ args := [base], fuel := 200, rt := {{ mem := heap [4000000000,300000000] }} }},",
        f"    {{ args := [base], fuel := 200, rt := {{ mem := heap [0,0] }} }}]),",
        "]",
        "#eval [runEntry Old.fn_sum2 200 [2,3] { mem := Mem.empty }, runEntry New.fn_sum2 200 [2,3] { mem := Mem.empty }]",
        "#eval [runEntry Old.fn_sum2 200 [4000000000,3000000000] { mem := Mem.empty }, runEntry New.fn_sum2 200 [4000000000,3000000000] { mem := Mem.empty }]",
        "#eval [runEntry OldS.fn_fsum 200 [base] { mem := heap [3,4] }, runEntry NewS.fn_fsum 200 [base] { mem := heap [3,4] }]",
        "#eval (runEntry OldD.fn_sdiv1 200 [5, 0], runEntry OldD.fn_sdiv1 200 [6, 2], "
        "runEntry OldD.fn_sdiv1 200 [2147483648, 4294967295])",
    ]
    lean = os.path.join(work, "Equiv.lean")
    open(lean, "w").write("\n".join(lines) + "\n")
    # Native reference values.
    nat_src = os.path.join(work, "nat.c")
    open(nat_src, "w").write(SRC_OLD + r"""
#include <stdio.h>
int main(void) {
  struct pt p = {3, 4};
  printf("%u %u %u\n", sum2(2,3), sum2(4000000000u,3000000000u), fsum(&p));
  return 0;
}
""")
    native = os.path.join(work, "nat")
    subprocess.run(["gcc", "-O1", "-w", nat_src, "-o", native], check=True)
    native_out = subprocess.run([native], capture_output=True, text=True, check=True).stdout
    nat_vals = [int(x) for x in re.findall(r"[0-9]+", native_out)]
    env = dict(os.environ)
    env["PATH"] = "/root/.elan/bin:" + env.get("PATH", "")
    r = subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        print(r.stdout)
        print(r.stderr, file=sys.stderr)
        return 1
    print("native:", native_out.strip())
    print("lean:\n" + r.stdout.strip())
    if "[true, true, true]" not in r.stdout:
        print("CheckVectors failed")
        return 1
    if "(none, some 3, none)" not in r.stdout:
        print("DIV UB MISMATCH")
        return 1
    if f"some {nat_vals[0]}" not in r.stdout or f"some {nat_vals[1]}" not in r.stdout:
        print("NATIVE MISMATCH", nat_vals)
        return 1
    check_structural_cli(work, ir_old, ir_new)
    check_quiescence(work, ir_old, ir_new)
    print("equiv ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
