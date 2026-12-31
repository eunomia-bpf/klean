#!/usr/bin/env python3
"""Build the snapshot fixtures, project their IR and replay Snapshot.lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import kernel_extract as llvm
import kernel_flow as flow

SPEC = tomllib.loads((HERE / "snapshot.toml").read_text())


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def paths(fn):
    """Enumerate the acyclic module CFG, keeping branch polarity and phi inputs."""
    blocks = dict(fn["blocks"])
    pending = [(next(iter(blocks)), [], set())]
    while pending:
        label, prefix, seen = pending.pop()
        require(label not in seen, f"unexpected loop in {fn['name']}")
        body = blocks[label]
        term = body[-1]
        if term["op"] == "ret":
            yield prefix + [(label, body, None)]
            continue
        require(term["op"] in ("br", "cbr"), f"unsupported terminator {term}")
        for edge in (["target"] if term["op"] == "br" else ["f", "t"]):
            pending.append((term[edge].removeprefix("%"),
                            prefix + [(label, body, edge)], seen | {label}))


def lifetime(path):
    """Resolve the result on this path, including the two shared error phis."""
    values, actions, setup = {}, [], set()
    prev = None
    for label, body, edge in path:
        guard = None
        for index, ins in enumerate(body):
            op, result = ins["op"], ins["result"]
            if op == "phi":
                v = dict((pred, v) for v, pred in ins["incoming"])[prev]
                values[result] = values.get(v, v)
            elif op == "load":
                m = re.fullmatch(r"load (?:volatile )?\w+, ptr (@\w+), align \d+", ins["raw"])
                require(m, ins)
                values[result] = "*" + m[1]
            elif op == "store":
                require(guard and "store" in guard[1], ins)
            elif op == "call":
                name, args = ins["callee"], ins["args"]
                if name in SPEC["setup"]:
                    require(args == SPEC["setup"][name], ins)
                    setup.add(name)
                elif name in SPEC["release"]:
                    rule = SPEC["release"][name]
                    require([values.get(v, v) for v in args] == rule["args"], ins)
                    actions.append("rel:" + rule["kind"])
                else:
                    rule = SPEC["acquire"][name]
                    require(args == rule["args"], ins)
                    if "requires" in rule:
                        require(rule["requires"] in setup, ins)
                    if "store" in rule:
                        store = f"store ptr {result}, ptr {rule['store']}, align 8"
                        require(body[index + 1].get("raw") == store, ins)
                    if rule["success"] == "always":
                        actions.append("acq:" + rule["kind"])
                    else:
                        require(guard is None, ins)
                        guard = (result, rule)
            elif op == "cbr":
                value, rule = guard
                test = body[-2]
                zero = rule["success"] == "zero"
                require(test["op"] == "icmp" and test["pred"] == "eq" and
                        test["result"] == ins["cond"] and test["lhs"] == value and
                        test["rhs"] == ("0" if zero else "null"), ins)
                success = (edge == "t") == zero
                if success:
                    actions.append("acq:" + rule["kind"])
                values[value] = "0" if success else "error"
            elif op == "ret":
                require(guard is None, ins)
                v = values.get(ins["v"], ins["v"])
                require(v in ("0", "-12", "error", None), ins)
                return v, actions
            else:
                require(op in ("add", "icmp", "br"), ins)
        require((guard is not None) == (edge in ("t", "f")), label)
        prev = "%" + label


def handler(path, functions):
    """Expand the local helper at the call site, preserving the caller's holds."""
    actions, writes, flags = [], [], None
    offsets = {"%buf": 0}
    labels, tags, defined = set(), set(), {"0"}
    for _, body, _ in path:
        for ins in body:
            op = ins["op"]
            if op == "call_asm":
                if ins["text"] in ("incq %gs:$0", "decq %gs:$0"):
                    require(ins["args"] == ["@__preempt_count"] * 2, ins)
                actions.extend(SPEC["asm"][ins["text"]])
            elif op == "call":
                name = ins["callee"]
                if name in functions:
                    require(name == "settle" and ins["args"] == [], ins)
                    [(label, helper)] = functions[name]["blocks"]
                    require([i["op"] for i in helper] == ["call", "ret"], label)
                    name = helper[0]["callee"]
                effects = SPEC["calls"][name]
                if "acq:irq" in effects:
                    require(ins["args"] == ["@snapshot_lock"] and flags is None, ins)
                    flags = ins["result"]
                if "rel:irq" in effects:
                    require(flags and ins["args"] == ["@snapshot_lock", flags], ins)
                    flags = None
                actions.extend(effects)
            elif op == "load":
                require(flags, ins)
                if ins["raw"] == "load ptr, ptr @label, align 8":
                    labels.add(ins["result"])
                elif ins["raw"] == "load i32, ptr @reads, align 4":
                    defined.add(ins["result"])
                else:
                    require(any(ins["raw"] == f"load i8, ptr {p}, align 1" for p in labels), ins)
                    tags.add(ins["result"])
            elif op == "zext":
                require(ins["v"] in tags and ins["from"] == "i8" and ins["to"] == "i32", ins)
                defined.add(ins["result"])
            elif op == "add":
                require(ins["ty"] == "i32" and ins["lhs"] in defined and
                        ins["rhs"] == "1" and not any(ins["flags"].values()), ins)
                defined.add(ins["result"])
            elif op == "gep":
                [(ty, delta)] = ins["steps"]
                require(ty == "i64" and ins["elem"] == "i8", ins)
                offsets[ins["result"]] = offsets[ins["base"]] + int(delta)
            elif op == "store":
                m = re.fullmatch(r"store i32 (%[.\w]+|0), ptr ([@%]\w+), align 4", ins["raw"])
                require(m and flags and m[1] in defined, ins)
                if m[2] != "@reads":
                    writes.append((offsets[m[2]], 4))
            else:
                require(op in ("br", "cbr", "ret", "icmp", "trunc"), ins)
    return actions, writes


def module(text):
    functions = {f["name"]: f for f in llvm.iter_functions(text)}
    pair, callbacks = SPEC["init_exit_pair"], SPEC["handlers"]
    require(set(functions) == {*pair.values(), *callbacks.values(), "settle"}, functions.keys())
    require("@reads = internal unnamed_addr global i32 0," in text and
            r'@.str = private unnamed_addr constant [9 x i8] c"snapshot\00"' in text,
            "initial values")
    require("@reboot_hook = internal global %struct.notifier_block { ptr @on_reboot," in text
            and re.search(r"^@snapshot_ops = internal constant %struct.proc_ops .*"
                          r"ptr @snapshot_ioctl, ptr @commands, i32 1 }", text, re.M)
            and functions[callbacks["ioctl"]]["pnames"][-1] == "%buf", "callback tables")
    cmd = re.search(r"^@commands = .*?\[1 x %struct.proc_ioctl_arg\] "
                    r"\[%struct.proc_ioctl_arg \{ i32 (-?\d+), i32 (\d+), i32 (\d+) \}\]", text, re.M)
    require(cmd, "missing ioctl descriptor")
    command, size_in, size_out = map(int, cmd.groups())
    init = functions[pair["init"]]
    stores = [i for _, b in init["blocks"] for i in b if i["op"] == "store"]
    require(len(stores) == 2 and sum(i.get("callee") in SPEC["setup"]
            for _, b in init["blocks"] for i in b) == 1, "init bindings")
    runs = [lifetime(p) for p in paths(init)]
    [success] = [t for v, t in runs if v == "0"]
    errors = sorted((t for v, t in runs if v in ("error", "-12")), key=len)
    require(len(errors) + 1 == len(runs), "unexpected init return")
    [(ret, exit_trace)] = [lifetime(p) for p in paths(functions[pair["exit"]])]
    require(ret is None, "exit result")
    traces = {k: [handler(p, functions) for p in paths(functions[name])]
              for k, name in callbacks.items()}
    [(timer, timer_writes)] = traces["timer"]
    [(hook, hook_writes)] = traces["hook"]
    require(not (timer_writes or hook_writes), "unexpected buffer write")
    ioctl = traces["ioctl"]
    [writes] = {tuple(w) for _, w in ioctl}
    return (errors, success, exit_trace, timer, hook, [t for t, _ in ioctl],
            command % 2**32, size_in, size_out, list(writes))


def kernel(build, out):
    """Re-emit only the three reviewed translation units, without in-tree deps."""
    database = json.loads((build / "compile_commands.json").read_text())
    for source, expected in SPEC["kernel"].items():
        [entry] = [e for e in database if e["file"].endswith("/" + source)]
        args = [t for t in shlex.split(entry["command"]) if not t.startswith("-Wp,-MMD")]
        path = out / (Path(source).stem + ".ll")
        rc, err = llvm.emit_ll(shlex.join(args + ["-fno-discard-value-names"]), build, path)
        require(rc == 0, err)
        found = set()
        for fn in llvm.iter_functions(path.read_text()):
            name = fn["name"]
            if name not in expected:
                continue
            found.add(name)
            body = "\n".join(llvm.strip_meta(t.split(";")[0]) for t in fn["body"] + ["}"]
                             if t.strip() and not t.strip().startswith("#"))
            require(hashlib.sha256(body.encode()).hexdigest() == expected[name],
                    f"review {source}:{name} before reusing its contract")
            if name == "proc_reg_unlocked_ioctl":
                graph = flow.cfg_of_fn(fn)
                actions = []
                for i, (_, block) in enumerate(fn["blocks"]):
                    if i in SPEC["dispatch"]["pins"]:
                        actions.append((i, "acq:pin"))
                    for ins in block:
                        action = SPEC["dispatch"]["calls"].get(ins.get("callee"))
                        if action:
                            actions.append((i, action))
                        if ins["op"] == "ret":
                            actions.append((i, "ret"))
                graph["actions"] = actions
            else:
                calls = [i.get("callee") for _, b in fn["blocks"] for i in b]
                require(SPEC["kernel_calls"][name] in calls, name)
        require(found == expected.keys(), source)
    return flow.lean_cfg("proc", graph)


def exports(build, linked):
    symbols = set()
    for source, names in SPEC["exports"].items():
        text = (build / "source" / source).read_text()
        for name in names:
            require(re.search(rf"^EXPORT_(?:PER_CPU_)?SYMBOL(?:_GPL)?\({name}\)", text, re.M),
                    f"missing export {name}")
            symbols.add(name)
    present = {line.split()[-1] for line in (build / "System.map").read_text().splitlines()}
    require(symbols <= present, symbols - present)
    if linked:
        exported = {p[1] for line in (build / "Module.symvers").read_text().splitlines()
                    if len(p := line.split()) >= 3 and p[2] == "vmlinux"}
        require(symbols <= exported, symbols - exported)
    return symbols


def compile_flags(out, suffix):
    line = (out / f".snapshot.{suffix}.cmd").read_text().splitlines()[0]
    args = shlex.split(line.split(":=", 1)[1].split(";", 1)[0])
    require("-DMODULE" in args and Path(args[-1]) == HERE / "snapshot.c", line)
    return [a for a in args if not a.startswith("-Wp,-MMD,") and
            a not in ("-c", "-S", "-emit-llvm", "-fno-discard-value-names", f"snapshot.{suffix}")]


def compile_case(build, out, case, linked, symbols):
    command = ["make", "-s", "-C", str(build), f"M={HERE}", f"MO={out}", "LLVM=1",
               "KCFLAGS=" + ("" if case == "good" else "-DTEST_" + case.upper())]
    subprocess.run(command + ["snapshot.ll", "snapshot.o"], check=True)
    require(compile_flags(out, "ll") == compile_flags(out, "o"), "IR/object flags differ")
    obj = out / "snapshot.o"
    undef = subprocess.check_output(["llvm-nm", "-u", obj], text=True)
    imports = {line.split()[-1] for line in undef.splitlines()}
    require(imports == symbols, f"unexpected import set: {imports ^ symbols}")
    artifact = obj
    if linked:
        subprocess.run(command + ["modules"], check=True)
        artifact = out / "snapshot.ko"
    defined = subprocess.check_output(["llvm-nm", "--defined-only", artifact], text=True)
    require(set(SPEC["init_exit_pair"].values()) <= {s.split()[-1] for s in defined.splitlines()},
            "missing module entry points")
    digest = hashlib.sha256(artifact.read_bytes()).hexdigest()
    print(f"{case} {artifact.name} sha256 {digest}", flush=True)
    return digest, module((out / "snapshot.ll").read_text())


def certificate(graph, cases):
    lines = ["import Snapshot", "open Snapshot Klean.Flow", graph,
             "theorem proc_match : cfg_proc = dispatch := by decide"]
    names = ["proc_match"]
    for case, (digest, data) in cases.items():
        errors, success, exit_trace, timer, hook, reads, cmd, size_in, size_out, writes = data
        exit_ref = "leak" if case == "leak" else "unload"
        read_ref = "misplaced" if case == "sleep" else "ioctl"
        expected = "true" if case == "good" else "false"
        j = json.dumps
        name = case + "_" + digest
        names.append(name)
        lines.append(f"""
def {case}Data : Evidence :=
  ⟨{j(errors)}, {j(success)}, {j(exit_trace)}, {j(timer)}, {j(hook)},
    {j(reads)}, {cmd}, {size_in}, {size_out}, {writes}⟩
theorem {name} :
    {case}Data = (⟨failed, initOK, {exit_ref}, reset, reset, {read_ref},
      0x80087301, 0, 8, fields⟩ : Evidence) ∧
    accept {case}Data = {expected} := by decide
""")
    lines.append("""open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [%s] do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println "AxiomGate ok (procfs and three compiled projections)"
""" % ", ".join("``" + n for n in names))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("out", type=Path, help="fresh external module output directory")
    args = parser.parse_args()
    build, out = args.build.resolve(), args.out.resolve()
    config = (build / ".config").read_text().splitlines()
    linked = "CONFIG_MODULES=y" in config
    require(not linked or "CONFIG_MODULE_UNLOAD=y" in config, "unload support required")
    out.mkdir(parents=True, exist_ok=False)
    print("Kbuild modules" if linked else "CONFIG_MODULES=n: object-only replay", flush=True)
    symbols = exports(build, linked)
    graph = kernel(build, out)
    cases = {case: compile_case(build, out, case, linked, symbols)
             for case in ("leak", "sleep", "good")}
    proof = out / "Replay.lean"
    proof.write_text(certificate(graph, cases))
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=ROOT, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + lean_path)
    subprocess.run(["lean", "-o", out / "Snapshot.olean", "Snapshot.lean"],
                   cwd=HERE, env=env, check=True)
    subprocess.run(["lean", proof], cwd=ROOT, env=env, check=True)
    artifact = out / ("snapshot.ko" if linked else "snapshot.o")
    digest = cases["good"][0]
    require(hashlib.sha256(artifact.read_bytes()).hexdigest() == digest, "artifact changed")
    (out / "verified.sha256").write_text(f"{digest}  {artifact.name}\n")
    print("accepted good, rejected leak and sleep")


if __name__ == "__main__":
    main()
