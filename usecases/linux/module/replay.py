#!/usr/bin/env python3
"""Build the snapshot fixtures and replay their certificates against kernel IR."""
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
import device
import inode
import notifier
import procfs
import spin
import timer as timer_ir
from procfs import branch, call, load, phi, require, test, val

SPEC = tomllib.loads((HERE / "snapshot.toml").read_text())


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
                if m[1] == "@number":
                    load(ins, "@number", "i32", 4)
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
                if rule["kind"] == "dev":
                    require(test["ty"] == "i32" and "*@number" not in values.values(), test)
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
                    require(ins["args"] == [SPEC["irqsave"]["counter"]] * 2, ins)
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


def module_layout(text):
    """Relate the module's initializer slots to the kernel's byte offsets."""
    spec = SPEC["buffer"]
    debug = llvm.DebugFields(text.splitlines())
    timer_ir.fields(debug, SPEC["timer"], kernel=False)
    notifier.fields(debug, SPEC["notifier"], kernel=False)
    ops = re.search(r"^@snapshot_ops = internal constant %struct.proc_ops [{] (.*) }", text, re.M)
    require(ops, "missing proc_ops")
    slots = [s.strip() for s in llvm.split_top(ops[1])]
    require(slots == SPEC["entry"]["slots"] and slots[0] == "i32 0" and slots[-3:] ==
            ["ptr @snapshot_ioctl", "ptr @commands", "i32 1"], "proc_ops initializer")
    for index, name in enumerate(SPEC["entry"]["members"]):
        require(debug.typed_path("%struct.proc_ops", [index]) == ([name], 64 * index), name)
    for index, name, offset in ((-3, "proc_ioctl_buf", "method"), (-2, "proc_ioctl_args", "table"),
                                (-1, "proc_nr_ioctl_args", "count")):
        path = debug.typed_path("%struct.proc_ops", [len(slots) + index])
        require(path == ([name], 8 * spec[offset]), name)
    for index, (name, offset) in enumerate((("cmd", 0), ("in", spec["input"]),
                                            ("out", spec["output"]))):
        path = debug.typed_path("%struct.proc_ioctl_arg", [index])
        require(path == ([name], 8 * offset), name)


def module(text):
    functions = {f["name"]: f for f in llvm.iter_functions(text)}
    pair, callbacks = SPEC["init_exit_pair"], SPEC["handlers"]
    require(set(functions) == {*pair.values(), *callbacks.values(), "settle"}, functions.keys())
    require("@number = internal global i32 0, align 4," in text, "device number storage")
    require("@reads = internal unnamed_addr global i32 0," in text and
            r'@.str = private unnamed_addr constant [9 x i8] c"snapshot\00"' in text,
            "initial values")
    require("@reboot_hook = internal global %struct.notifier_block { ptr @on_reboot, ptr null, i32 0 }," in text
            and functions[callbacks["ioctl"]]["pnames"][-1] == "%buf", "callback tables")
    module_layout(text)
    require("%struct.proc_ioctl_arg = type { i32, i32, i32 }" in text and
            functions[callbacks["ioctl"]]["ptypes"] == ["ptr", "i32", "ptr"] and
            functions[callbacks["ioctl"]]["ret"] == "i64", "ioctl ABI")
    cmd = re.search(r"^@commands = internal constant \[1 x %struct.proc_ioctl_arg\] "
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


def comparison(fn, index, value, pred, ty="i32"):
    test = fn["blocks"][index][1][-2]
    require(test["op"] == "icmp" and test["pred"] == pred and
            test["ty"] == ty and test["lhs"] == value["result"], test)
    return int(test["rhs"]), branch(fn, index, test)


def removable(fn, index, ptr):
    """Test bit zero of the same entry's flags, including the hoisted load."""
    spec = SPEC["dispatch"]
    mask = fn["blocks"][index][1][-3]
    defs = {i["result"]: i for _, block in fn["blocks"] for i in block if i["result"]}
    require(mask["op"] == "and" and mask["ty"] == "i16" and
            int(mask["rhs"]) == spec["permanent_mask"], mask)
    load = defs[mask["lhs"]]
    [flags] = [i for i in defs.values() if i["op"] == "gep" and i["base"] == ptr and
               i["elem"] == "i8" and i["steps"] == [("i64", str(spec["flags_offset"]))]]
    require(load["raw"] == f"load i16, ptr {flags['result']}, align 2", load)
    zero, edges = comparison(fn, index, mask, "eq", "i16")
    require(zero == 0, mask)
    return edges


def counter_load(load, ptr):
    require(load["op"] == "load" and
            load["raw"] == f"load volatile i32, ptr {ptr}, align 4", load)


def pin_loop(fn, region, ptr):
    """Follow both signed guards and the value fed back after a failed CAS."""
    start, read, attempt, retry, join, fail = region
    blocks = fn["blocks"]
    require(removable(fn, start, ptr) == (read, join), region)
    load, _, _ = blocks[read][1]
    counter_load(load, ptr)
    threshold, edges = comparison(fn, read, load, "sgt")
    require(edges == (attempt, fail), region)
    phi, add, cas, flag, bound, assume, bit, _ = blocks[attempt][1]
    old, _, _ = blocks[retry][1]
    require(comparison(fn, retry, old, "sgt") == (threshold, edges), region)
    require(phi["op"] == "phi" and phi["ty"] == "i32" and
            sorted(phi["incoming"]) == sorted([(old["result"], "%" + blocks[retry][0]),
                                               (load["result"], "%" + blocks[read][0])]), phi)
    require(add["op"] == "add" and add["ty"] == "i32" and add["lhs"] == phi["result"], add)
    require(cas["op"] == "call_asm" and cas["sideeffect"] and
            cas["site"]["kind"] == "x86LockCmpxchg" and
            cas["args"] == [ptr, add["result"], ptr, phi["result"]], cas)
    for i, value in enumerate((flag, old)):
        require(value["raw"] == f"extractvalue {{ i8, i32 }} {cas['result']}, {i}", value)
    require(bound["op"] == "icmp" and bound["pred"] == "ult" and bound["ty"] == "i8" and
            bound["lhs"] == flag["result"] and bound["rhs"] == "2" and
            assume["callee"] == "llvm.assume" and assume["args"] == [bound["result"]] and
            bit["op"] == "trunc" and bit["v"] == flag["result"] and
            bit["from"] == "i8" and bit["to"] == "i1" and
            branch(fn, attempt, bit) == (join, retry), region)
    return threshold, int(add["rhs"])


def xadd(fn, index, ptr):
    op = fn["blocks"][index][1][-3]
    require(op["op"] == "call_asm" and op["sideeffect"] and
            op["site"]["kind"] == "x86LockXadd" and
            op["args"][::2] == [ptr, ptr] and len(op["args"]) == 3, op)
    old, edges = comparison(fn, index, op, "eq")
    return int(op["args"][1]), old, edges


def unpin(fn):
    [ptr] = fn["pnames"]
    require(removable(fn, 0, ptr) == (1, 3), "unpin flags")
    delta, old, edges = xadd(fn, 1, ptr)
    wake, jump = fn["blocks"][2][1]
    require(edges == (2, 3) and wake["callee"] == "wake_up_var" and wake["args"] == [ptr]
            and jump["target"] == "%" + fn["blocks"][3][0], "unpin wake")
    return delta, old


def rundown(fn):
    [ptr] = fn["pnames"]
    bias, old, (empty, _) = xadd(fn, 0, ptr)
    equal = [(0, empty)]
    targets = set()
    for i in (1, 2, 3):
        load, fence, _, _ = fn["blocks"][i][1][-4:]
        counter_load(load, ptr)
        require(fence["op"] == "call_asm" and fence["sideeffect"] and
                fence["site"]["kind"] == "emptyMemoryClobber", fence)
        target, (done, _) = comparison(fn, i, load, "eq")
        targets.add(target)
        equal.append((i, done))
    [drained] = targets
    graph = flow.cfg_of_fn(fn)
    graph["actions"] = [(i, "ret") for i, (_, b) in enumerate(fn["blocks"])
                        if b[-1]["op"] == "ret"]
    return flow.lean_cfg("removal", graph), (bias, old, drained, equal)


def buffer_flow(fn, ptr):
    """Follow the singleton descriptor, allocation, callback, copy and cleanup phis."""
    spec = SPEC["buffer"]
    blocks = [b for _, b in fn["blocks"]]
    raw = {line.split(" = ", 1)[0].strip(): llvm.strip_meta(line.split(" = ", 1)[1])
           for line in fn["body"] if line.lstrip().startswith("%") and " = " in line}
    true_edges = []

    def field(addr, ins, base, name, ty="ptr", align=8):
        procfs.gep(addr, base, spec[name])
        load(ins, val(addr), ty, align)

    def guard(index, cond):
        true_edges.append((index, branch(fn, index, cond)[0]))

    require(fn["ptypes"] == ["ptr", "i32", "i64"] and fn["ret"] == "i64", fn["header"])
    file, cmd, arg = fn["pnames"]
    user, slot, ops = blocks[1][:3]
    require(raw[val(user)] == f"inttoptr i64 {arg} to ptr", user)
    field(slot, ops, ptr, "ops")
    nr_addr, nr, empty, _ = blocks[5]
    field(nr_addr, nr, val(ops), "count", "i32")
    test(empty, "eq", "i32", val(nr), "0")
    guard(5, empty)
    table_addr, table, count, first, found, _ = blocks[7]
    field(table_addr, table, val(ops), "table")
    require(raw[val(count)] == f"zext i32 {val(nr)} to i64", count)
    load(first, val(table), "i32", 4)
    test(found, "eq", "i32", val(first), cmd)
    guard(7, found)
    index, inc, end, _ = blocks[9]
    phi(fn, index, "i64", {7: "0", 10: val(inc)})
    require(inc["op"] == "add" and inc["ty"] == "i64" and inc["lhs"] == val(index)
            and inc["rhs"] == "1", inc)
    test(end, "eq", "i64", val(inc), val(count))
    guard(9, end)

    # Check both predecessors of the size phis. Only the first is reachable
    # with one command, even if the caller passes an unknown command.
    later = blocks[10][0]
    require(later["op"] == "gep" and later["elem"] == "%struct.proc_ioctl_arg"
            and later["base"] == val(table) and later["steps"] == [("i64", val(inc))], later)
    out_size, in_size, size, zero, _ = blocks[13]
    for name, merged, offset in (("input", in_size, 0), ("output", out_size, 2)):
        incoming = {}
        for b, base, start in ((8, table, 0), (11, later, 1)):
            addr, value = blocks[b][start + offset:start + offset + 2]
            field(addr, value, val(base), name, "i32", 4)
            incoming[b] = val(value)
        phi(fn, merged, "i32", incoming)
    call(size, "llvm.umax.i32", [val(in_size), val(out_size)])
    test(zero, "eq", "i32", val(size), "0")
    guard(13, zero)
    wide, alloc, failed, _ = blocks[14]
    require(raw[val(wide)] == f"zext i32 {val(size)} to i64", wide)
    call(alloc, spec["allocator"], [val(wide), *spec["args"]])
    test(failed, "eq", "ptr", val(alloc), "null")
    guard(14, failed)
    skip, _ = blocks[15]
    test(skip, "eq", "i32", val(in_size), "0")
    guard(15, skip)
    buf = blocks[18][0]
    phi(fn, buf, "ptr", {13: "null", 15: val(alloc), 17: val(alloc)})

    reload, method, target, null, select, invoke, drop, ok, nonzero, both, _ = blocks[22]
    load(reload, val(slot))
    field(method, target, val(reload), "method")
    test(null, "eq", "ptr", val(buf), "null")
    require(raw[val(select)] == f"select i1 {val(null)}, ptr {val(user)}, ptr {val(buf)}", select)
    require(raw[val(invoke)].startswith(f"tail call i64 {val(target)}("), invoke)
    procfs.indirect_call(invoke, val(target), [file, cmd, val(select)])
    call(drop, "pde_unpin", [ptr])
    test(ok, "sgt", "i64", val(invoke), "-1")
    test(nonzero, "ne", "i32", val(out_size), "0")
    require(raw[val(both)] == f"and i1 {val(nonzero)}, {val(ok)}", both)
    guard(22, both)
    negative, _ = blocks[23]
    test(negative, "slt", "i32", val(out_size), "0")
    guard(23, negative)
    length, copy, complete, _ = blocks[24]
    require(raw[val(length)] == f"zext nneg i32 {val(out_size)} to i64", length)
    call(copy, "_copy_to_user", [val(user), val(buf), val(length)])
    test(complete, "eq", "i64", val(copy), "0")
    guard(24, complete)

    release, status, null, error, bypass, _ = blocks[26]
    phi(fn, release, "ptr", {b: val(alloc if b in (16, 17) else buf)
                             for b in (16, 17, 19, 21, 23, 24, 25)})
    phi(fn, status, "i64", {16: "-14", 17: "-14", 19: "-25", 21: "-25",
                            23: "-14", 24: "-14", 25: val(invoke)})
    test(null, "eq", "ptr", val(release), "null")
    require(raw[val(error)] == f"icmp ugt ptr {val(release)}, inttoptr (i64 -4096 to ptr)", error)
    require(raw[val(bypass)] == f"or i1 {val(null)}, {val(error)}", bypass)
    guard(26, bypass)
    free, _ = blocks[27]
    call(free, spec["release"], [val(release)])
    result, ret = blocks[28]
    phi(fn, result, "i64", {0: "-25", 2: "-25", 4: "-25", 6: "-25", 11: "-25", 12: "-25",
                            14: "-12", 26: val(status), 27: val(status)})
    require(ret["op"] == "ret" and ret["v"] == val(result), ret)
    return true_edges


def kernel(build, out):
    """Re-emit only the reviewed translation units, without in-tree deps."""
    database = json.loads((build / "compile_commands.json").read_text())
    functions = {}
    for source, expected in SPEC["kernel"].items():
        target = (build / "source" / source).resolve()
        [entry] = [e for e in database if Path(e["file"]) == target]
        args = [t for t in shlex.split(entry["command"]) if not t.startswith("-Wp,-MMD")]
        path = out / (Path(source).stem + ".ll")
        rc, err = llvm.emit_ll(shlex.join(args + ["-fno-discard-value-names"]), build, path)
        require(rc == 0, err)
        found = set()
        text = path.read_text()
        if source == "fs/proc/inode.c":
            inode.tables(text)
        elif source == "fs/proc/generic.c":
            inode.tree_fields(llvm.DebugFields(text.splitlines()), SPEC["entry"])
        elif source == "fs/char_dev.c":
            device.fields(llvm.DebugFields(text.splitlines()), SPEC["device"])
        elif source == "kernel/time/timer.c":
            timer_ir.fields(llvm.DebugFields(text.splitlines()), SPEC["timer"], kernel=True)
        elif source in ("kernel/notifier.c", "kernel/reboot.c"):
            notifier.fields(llvm.DebugFields(text.splitlines()), SPEC["notifier"], kernel=True)
        elif source == "kernel/locking/spinlock.c":
            [rsp] = re.findall(r'^(![0-9]+) = !\{!"rsp"\}$', text, re.M)
        for fn in llvm.iter_functions(text):
            name = fn["name"]
            if name not in expected:
                continue
            found.add(name)
            # A semicolon in the inline assembly string separates instructions.
            body = "\n".join(llvm.strip_meta(t if " asm " in t else t.split(";")[0])
                             for t in fn["body"] + ["}"] if t.strip() and not t.strip().startswith("#"))
            require(hashlib.sha256(body.encode()).hexdigest() == expected[name],
                    f"review {source}:{name} before reusing its contract")
            if source in ("fs/char_dev.c", "fs/proc/generic.c", "kernel/time/timer.c",
                          "kernel/locking/spinlock.c", "kernel/reboot.c", "kernel/notifier.c") or name in (
                    "proc_alloc_inode", "proc_get_inode", "proc_free_inode"):
                functions[name] = fn
            elif name == "proc_reg_unlocked_ioctl":
                inode.dispatch(fn, SPEC)
                dispatch = procfs.dispatch_mask(fn, SPEC["dispatch"])
                regions = SPEC["dispatch"]["pin_regions"]
                ptr = SPEC["dispatch"]["entry_ptr"]
                [pin] = {pin_loop(fn, r, ptr) for r in regions}
                tests = buffer_flow(fn, ptr)
                joins = {r[4] for r in regions}
                graph = flow.cfg_of_fn(fn)
                actions = []
                for i, (_, block) in enumerate(fn["blocks"]):
                    if i in joins:
                        actions.append((i, "acq:pin"))
                    for ins in block:
                        action = (SPEC["dispatch"]["indirect"] if ins.get("indirect") else
                                  SPEC["dispatch"]["calls"].get(ins.get("callee")))
                        if action == "rel:pin":
                            require(ins["args"] == [ptr], ins)
                        if action:
                            actions.append((i, action))
                        if ins["op"] == "ret":
                            actions.append((i, "ret"))
                graph["actions"] = actions
            elif name == "pde_unpin":
                drop = unpin(fn)
            elif name == "proc_entry_rundown":
                removal, wait = rundown(fn)
            else:
                calls = [i.get("callee") for _, b in fn["blocks"] for i in b]
                require(SPEC["kernel_calls"][name] in calls, name)
        require(found == expected.keys(), source)
    values = ", ".join(map(str, (*pin, *drop, *wait)))
    return "\n".join([flow.lean_cfg("proc", graph), removal,
                      procfs.project(functions, SPEC, dispatch),
                      inode.project(functions, SPEC),
                      device.project(functions, SPEC),
                      timer_ir.project(functions, SPEC["timer"]),
                      notifier.project(functions, SPEC["notifier"]),
                      spin.project(functions, SPEC["irqsave"], "metadata " + rsp),
                      f"def routing : Buffer.Routing := ⟨cfg_proc, {tests}⟩",
                      f"def extracted : Rundown.Protocol := ⟨cfg_removal, {values}⟩"])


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
    lines = ["import Buffer", "import Inode", "import Timer", "import Spin", "import Hook", "import Major",
             "open Snapshot Klean.Flow", graph,
             "theorem devices_match : devices = Device.reviewed := by decide",
             "theorem hooks_match : hooks = Hook.reviewed := by decide",
             "theorem irq_match : irq = Spin.reviewed := by decide",
             "theorem timer_match : timers = Timer.reviewed := by decide",
             "theorem register_match : registration = Entry.register := by decide",
             "theorem subtree_match : subtree = Entry.remove := by decide",
             "theorem masks_match : masks = Entry.bits := by decide",
             "theorem subdir_match : subdir = ProcTree.search := by decide",
             "theorem vfs_match : vfs = Inode.reviewed := by decide",
             "theorem refs_match : refs = Reclaim.reviewed := by decide",
             "theorem proc_match : cfg_proc = dispatch := by decide",
             "theorem routing_match : routing = Buffer.reviewed := by decide",
             "theorem protocol_match : extracted = Rundown.reviewed := by decide",
             """theorem removal_safe {b w n} (r : Rundown.Reach extracted b w n)
    (exit : isExit extracted.graph b = true) : n = 0 ∧ w = extracted.bias := by
  rw [protocol_match] at r exit ⊢
  exact Rundown.returned r exit"""]
    names = ["proc_match", "routing_match", "protocol_match", "removal_safe"]
    names.extend(["register_match", "subtree_match", "masks_match", "register_result",
                  "unload_result", "refs_match", "inode_result", "failure_cleanup",
                  "ref_lifetime", "unload_reclaim", "vfs_match", "lookup_miss",
                  "lookup_hit", "inode_put", "lookup_balance", "held_over_unload"])
    names.extend(["subdir_match", "name_collision", "linked_directory", "named_lookup"])
    lines.append("""theorem name_collision {t : ProcTree.Tree} (ok : ProcTree.Ordered t) (p : Nat) :
    ProcTree.link registration p t = none ↔ ∃ a, ProcTree.Has ProcTree.target a t := by
  rw [register_match, ProcTree.duplicate, Option.isSome_iff_exists]
  exact exists_congr fun a => ProcTree.exact_lookup ok a

theorem linked_directory {old linked p} (ok : ProcTree.Ordered old)
    (insert : ProcTree.link registration p old = some linked) :
    ProcTree.Ordered linked ∧ ProcTree.find subdir linked = some p ∧
    ∀ q a, ProcTree.Has q a linked ↔ (q = ProcTree.target ∧ a = p) ∨ ProcTree.Has q a old := by
  rw [register_match] at insert
  rw [subdir_match]
  have ordered := ProcTree.ordered_link ok insert
  exact ⟨ordered, (ProcTree.published insert id ordered).2, ProcTree.contents insert⟩

theorem named_lookup {old linked locked p}
    (insert : ProcTree.link registration p old = some linked)
    (kept : ProcTree.Has ProcTree.target p linked → ProcTree.Has ProcTree.target p locked)
    (ok : ProcTree.Ordered locked) :
    ProcTree.find subdir old = none ∧ ProcTree.find subdir locked = some p := by
  rw [register_match] at insert
  rw [subdir_match]
  exact ProcTree.published insert kept ok

theorem register_result {force ds t}
    (path : Entry.run registration (Entry.setup masks force) 0 [] ds = some (59,t)) :
    t = Entry.published ∨ t = Entry.duplicate ∨ t = Entry.failed := by
  rw [register_match, masks_match] at path
  exact Entry.registered path

theorem unload_result {force init exit t n}
    (success : Entry.run registration (Entry.setup masks force) 0 [] init = some (59,t))
    (nonnull : t.getLast? = some "entry")
    {u} (path : Entry.run subtree (Entry.leaf masks force) 0 [] exit = some (18,u))
    (done : Entry.Returned extracted u n) :
    t = Entry.published ∧ Entry.flags masks force &&& masks.dispatch ≠ 0 ∧
    Entry.flags masks force &&& masks.permanent = 0 ∧ u = Entry.removed ∧ n = 0 := by
  rw [subtree_match, masks_match] at path
  rw [protocol_match] at done
  rw [masks_match]
  have h := Entry.dispatch_enabled force
  refine ⟨?_, h.1, h.2, Entry.drained path done⟩
  rcases register_result success with ok | rfl | rfl
  · exact ok
  · contradiction
  · contradiction

theorem inode_result {id : Int} (lo : 0 ≤ id) (hi : id ≤ 268435455) :
    let stored := Rundown.add32 id refs.encode
    stored = id - 268435456 ∧
    (BitVec.ofInt 32 stored).toNat = (id + 4026531840).toNat ∧
    Rundown.add32 stored refs.decode = id := by
  rw [refs_match]
  exact Reclaim.inode lo hi

theorem failure_cleanup {force ds t events}
    (path : Entry.run registration (Entry.setup masks force) 0 [] ds = some (59,t))
    (null : t.getLast? = some "null")
    (done : "free" ∈ t → ∃ fs u,
      Entry.run refs.free (Reclaim.freeing refs) 0 [] fs = some (4,u) ∧
      events = u ++ actionsAt refs.free.graph 4) :
    (t = Entry.duplicate ∨ t = Entry.failed) ∧ events = Reclaim.cacheRelease := by
  have err : t = Entry.duplicate ∨ t = Entry.failed := by
    rcases register_result path with rfl | rest
    · contradiction
    · exact rest
  obtain ⟨fs,u,walk,rfl⟩ := done (by rcases err with rfl | rfl <;> decide)
  rw [refs_match] at walk ⊢
  exact ⟨err, Reclaim.freed walk⟩

theorem ref_lifetime {w n t} (h : Reclaim.History refs w n t) :
    n < 2147483648 ∧ w = n ∧ t = if n = 0 then Reclaim.reclaimed else [] := by
  rw [refs_match] at h
  exact Reclaim.lifetime h

theorem lookup_miss {zero ok allocated ds t}
    (path : Entry.run vfs.find (Inode.lookup false zero ok allocated) 0 [] ds = some (11,t)) :
    t = Inode.miss := by
  rw [vfs_match] at path
  exact Inode.missed path

theorem lookup_hit {w n prior force allocated ds t setup u}
    (live : Reclaim.History refs w (n+1) prior) (room : n+2 < 2147483648)
    (path : Entry.run vfs.find (Inode.lookup true (w == 0) (Inode.signOK vfs w) allocated)
      0 [] ds = some (11,t))
    (called : "getInode" ∈ t → Entry.run (Inode.regularFile vfs)
      (Inode.building masks force allocated) 0 [] setup = some (18,u)) :
    t = Inode.result allocated ∧
    Reclaim.History refs (Rundown.add32 w vfs.delta) (n+2) prior ∧
    u = if allocated then Inode.bound else Inode.failed := by
  rw [vfs_match] at path
  rw [refs_match] at live
  rw [vfs_match, masks_match] at called
  rw [refs_match, vfs_match]
  obtain ⟨rfl, history⟩ := Inode.found live room path
  exact ⟨rfl, history, Inode.installed (called (by cases allocated <;> decide))⟩

theorem lookup_balance {w n prior force allocated ds t setup u free v}
    (live : Reclaim.History refs w (n+1) prior) (room : n+2 < 2147483648)
    (path : Entry.run vfs.find (Inode.lookup true (w == 0) (Inode.signOK vfs w) allocated)
      0 [] ds = some (11,t))
    (called : "getInode" ∈ t → Entry.run (Inode.regularFile vfs)
      (Inode.building masks force allocated) 0 [] setup = some (18,u))
    (finish : if "save" ∈ u then
        Entry.run vfs.destroy (Inode.destroying true) 0 [] free = some (4,v)
      else v = []) :
    t.count "get" = 1 ∧ u.count "put" + v.count "put" = 1 := by
  obtain ⟨rfl, _, rfl⟩ := lookup_hit live room path called
  cases allocated
  · simp [Inode.failed] at finish
    subst v
    decide
  · rw [ite_eq_left (by decide), vfs_match] at finish
    have eq := Inode.destroyed finish
    have put : v = ["put"] := List.append_cancel_right (bs := ["cache","ret"]) eq
    rw [put]
    decide

theorem inode_put {ds t w other prior events}
    (path : Entry.run vfs.destroy (Inode.destroying true) 0 [] ds = some (4,t))
    (live : Reclaim.History refs w (other+1) prior)
    (drop : "put" ∈ t → Reclaim.Release refs w events) :
    t ++ actionsAt vfs.destroy.graph 4 = ["put","cache","ret"] ∧
    Rundown.add32 w refs.delta = other ∧
    events = if other = 0 then Reclaim.reclaimed else [] := by
  rw [vfs_match] at path ⊢
  have eq := Inode.destroyed path
  have put : t = ["put"] := List.append_cancel_right (bs := ["cache","ret"]) eq
  have empty : prior = [] := by simpa using (ref_lifetime live).2.2
  have after := ref_lifetime (Reclaim.History.put live (drop (by simp [put])))
  exact ⟨eq, after.2.1, by simpa [empty] using after.2.2⟩""")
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
    names.extend(["buffer_result", "buffer_copy", "no_copy_in",
                  "timer_match", "timer_locks", "timer_shutdown", "irq_match", "nested_lock"])
    names.extend(["hooks_match", "hook_locked", "hook_shutdown"])
    names.extend(["devices_match", "device_init", "device_release"])
    names.extend(["device_order", "device_search", "device_roundtrip"])
    lines.append("""theorem device_init {ds t m us u ptr}
    (valid : Device.isError ptr = false)
    (path : Device.register devices.reserve 0 [] 0 ds = some (25,t,m))
    (wrap : Entry.run devices.alloc (fun _ => some (Device.isError (Device.result t ptr)))
      0 [] us = some (3,u)) :
    ((t = [] ∨ t = Device.failed) ∧ u = ["register","errno"] ∧
      (Device.result t ptr).setWidth 32 ≠ 0) ∨
    (t = Device.published ∧ u = ["register","save"] ∧ m.toNat ≤ 511) := by
  rw [devices_match] at path wrap
  exact Device.outcome valid path wrap

theorem device_order : ∀ a ∈ goodData.errors ++ [goodData.success ++ goodData.exitTrace],
      "acq:dev" ∈ a → a.count "rel:dev" = 1 ∧
      a.drop (a.length - 3) = ["rel:timer","rel:dev","rel:label"] := by decide

theorem device_release {t ds u us v} {m : Device.Word} (ptr : BitVec 64)
    (before after : List Device.Node) (buckets : Nat → List Device.Node)
    (path : t ∈ goodData.errors ++ [goodData.success ++ goodData.exitTrace])
    (reserved : "acq:dev" ∈ t)
    (valid : Device.isError ptr = false)
    (init : Device.register devices.reserve 0 [] 0 ds = some (25,v,m))
    (wrap : Entry.run devices.alloc (fun _ => some (Device.isError (Device.result v ptr)))
      0 [] us = some (3,u))
    (success : Device.isError (Device.result v ptr) = false)
    (linked : buckets (m.toNat %% 255) = before ++ ⟨ptr.toNat,⟨m,0,1⟩⟩ :: after)
    (unique : ∀ a ∈ before, a.key ≠ ⟨m,0,1⟩) :
    v = Device.published ∧ u = ["register","save"] ∧ t.count "rel:dev" = 1 ∧
    t.drop (t.length - 3) = ["rel:timer","rel:dev","rel:label"] ∧
    Device.release devices (Device.number m) buckets =
      some (⟨ptr.toNat,⟨m,0,1⟩⟩,before ++ after) := by
  have outcome := device_init valid init wrap
  rw [devices_match] at wrap ⊢
  rw [success] at wrap
  have saved : u = ["register","save"] := Device.allocated wrap
  obtain ⟨once, order⟩ := device_order t path reserved
  rcases outcome with failure | ⟨published, _, limit⟩
  · simp [saved] at failure
  · exact ⟨published, saved, once, order,
      Device.released limit ptr.toNat before after buckets linked unique⟩

theorem device_search (buckets : Device.Buckets) :
    Device.register devices.reserve 0 [] 0 (Device.successors devices.reserve buckets) =
      some (Device.terminal (Device.choose devices.reserve buckets Device.candidates).2) := by
  rw [devices_match]
  exact Device.reservation buckets

/-- The snapshot obtained the number and the selected bucket stays
    unchanged until rollback or unload. Compute the actual insertion point. -/
theorem device_roundtrip {t us u m} (ptr : BitVec 64) (buckets : Device.Buckets)
    (path : t ∈ goodData.errors ++ [goodData.success ++ goodData.exitTrace])
    (reserved : "acq:dev" ∈ t)
    (valid : Device.isError ptr = false)
    (selected : (Device.choose devices.reserve buckets Device.candidates).2 = some m)
    (wrap : Entry.run devices.alloc (fun _ => some (Device.isError ptr)) 0 [] us = some (3,u)) :
    (∀ n ∈ buckets (Device.index m), n.key.major ≠ m) ∧
    Device.register devices.reserve 0 [] 0 (Device.successors devices.reserve buckets) =
      some (25,Device.published,m) ∧
    u = ["register","save"] ∧ t.count "rel:dev" = 1 ∧
    t.drop (t.length - 3) = ["rel:timer","rel:dev","rel:label"] ∧
    Device.release devices (Device.number m) (Device.publish buckets m ptr.toNat) =
      some (Device.record m ptr.toNat, buckets (Device.index m)) := by
  have init := device_search buckets
  rw [selected] at init
  rw [devices_match] at init selected wrap ⊢
  rw [valid] at wrap
  obtain ⟨once, order⟩ := device_order t path reserved
  exact ⟨(Device.fresh_major selected).2, init, Device.allocated wrap, once, order,
    Device.roundtrip ptr.toNat selected⟩

theorem hook_locked {bs} (walk : WalkFrom hooks.read.graph 0 bs)
    (callback : bs.getLast! = 3) :
    foldEffects hooks.read.graph bs.dropLast [] = some ["read"] := by
  rw [hooks_match] at walk ⊢
  exact Hook.during_call walk callback

/-- Both procfs failure and normal unload release the hook before
    synchronous timer shutdown. The write lock excludes readers. -/
theorem hook_shutdown {t ds u n active} (ahead : Nat)
    (path : t ∈ goodData.errors ++ [goodData.success ++ goodData.exitTrace])
    (armed : "acq:hook" ∈ t)
    (init : Entry.run hooks.add Hook.fresh 0 [] ds = some (10,u))
    (finish : "rel:hook" ∈ t → Hook.Reach hooks false n active) :
    u = Hook.published ∧ Hook.search hooks ahead = some (14,Hook.removed) ∧
    t.count "rel:hook" = 1 ∧ t.drop (t.length - 4) =
      ["rel:hook","rel:timer","rel:dev","rel:label"] ∧ active = 0 := by
  have paths : ∀ a ∈ goodData.errors ++ [goodData.success ++ goodData.exitTrace],
      "acq:hook" ∈ a → "rel:hook" ∈ a ∧ a.count "rel:hook" = 1 ∧
      a.drop (a.length - 4) = ["rel:hook","rel:timer","rel:dev","rel:label"] := by decide
  obtain ⟨released, once, order⟩ := paths t path armed
  rw [hooks_match] at init finish ⊢
  exact ⟨Hook.registered init, Hook.unlinked ahead, once, order,
    Hook.drained (finish released) rfl⟩

/-- The timer runs in softirq context. The ioctl has already entered
    its RCU section. Each supplies a nonzero outer preemption depth. -/
theorem nested_lock {won ds t us u d} (before after : Bool) (flags : BitVec 64)
    (live : 0 < d) (room : d + 1 < 2^63)
    (take : Entry.run irq.save (Spin.fast won) 0 [] ds = some (2,t))
    (drop : Entry.run irq.restore (Spin.guards (flags &&& irq.mask == 0)
      (Spin.word (d+1) after - 1 == 0)) 0 [] us = some (4,u)) :
    t = Spin.saving won ∧ Spin.word d before + 1 = Spin.word (d+1) before ∧
    Spin.word (d+1) after - 1 = Spin.word d after ∧
    u = Spin.restored (flags &&& 512 == 0) ∧ ("sti" ∈ u ↔ flags &&& 512 ≠ 0) ∧
    "preempt" ∉ u := by
  rw [irq_match] at take drop
  exact ⟨(Spin.saved take).1, Spin.inc _ _, Spin.dec _ _, Spin.nested live room drop⟩

theorem timer_locks :
    checkInvE timers.base Timer.baseInv [] Timer.held = true ∧
    checkInv timers.expiry.graph Timer.expiryInv = true := by
  rw [timer_match]
  exact Timer.locks

/-- Every compiled path that arms the one-shot timer has a single
    synchronous shutdown before device and label release. -/
theorem timer_shutdown {t s}
    (path : t ∈ goodData.errors ++ [goodData.success ++ goodData.exitTrace])
    (armed : "acq:timer" ∈ t)
    (shutdown : "rel:timer" ∈ t → Timer.Reach timers 2 s) :
    t.count "rel:timer" = 1 ∧ t.drop (t.length - 3) = ["rel:timer","rel:dev","rel:label"] ∧
    s = Timer.drained := by
  have paths : ∀ a ∈ goodData.errors ++ [goodData.success ++ goodData.exitTrace],
      "acq:timer" ∈ a → "rel:timer" ∈ a ∧ a.count "rel:timer" = 1 ∧
      a.drop (a.length - 3) = ["rel:timer","rel:dev","rel:label"] := by decide
  obtain ⟨released, once, order⟩ := paths t path armed
  rw [timer_match] at shutdown
  exact ⟨once, order, Timer.returned (shutdown released) rfl⟩

theorem unload_reclaim {force init exit t u pins w other prior events}
    (success : "acq:proc" ∈ goodData.success →
      Entry.run registration (Entry.setup masks force) 0 [] init = some (59,t))
    (nonnull : t.getLast? = some "entry")
    (path : "rel:proc" ∈ goodData.exitTrace →
      Entry.run subtree (Entry.leaf masks force) 0 [] exit = some (18,u))
    (done : Entry.Returned extracted u pins)
    (before : Reclaim.History refs w (other + 1) prior)
    (drop : "put" ∈ u → Reclaim.Release refs w events) :
    pins = 0 ∧ prior = [] ∧ Rundown.add32 w refs.delta = other ∧
    events = if other = 0 then Reclaim.reclaimed else [] := by
  obtain ⟨_, _, _, rfl, zero⟩ := unload_result (success (by decide)) nonnull
    (path (by decide)) done
  have empty : prior = [] := by simpa using (ref_lifetime before).2.2
  have after := ref_lifetime (Reclaim.History.put before (drop (by decide)))
  exact ⟨zero, empty, after.2.1, by simpa [empty] using after.2.2⟩

/-- Trace one lookup from publication with the initial tree reference,
    then removal and inode destruction, without intervening refcount updates. -/
theorem held_over_unload {force init exit t u pins ds a setup b free c events last}
    {old linked locked p}
    (success : "acq:proc" ∈ goodData.success →
      Entry.run registration (Entry.setup masks force) 0 [] init = some (59,t))
    (nonnull : t.getLast? = some "entry")
    (insert : "insert" ∈ t → ProcTree.link registration p old = some linked)
    (kept : ProcTree.Has ProcTree.target p linked → ProcTree.Has ProcTree.target p locked)
    (ok : ProcTree.Ordered locked)
    (hit : Entry.run vfs.find (Inode.lookup (ProcTree.find subdir locked).isSome false
      (Inode.signOK vfs 1) true)
      0 [] ds = some (11,a))
    (called : "getInode" ∈ a → Entry.run (Inode.regularFile vfs)
      (Inode.building masks force true) 0 [] setup = some (18,b))
    (path : "rel:proc" ∈ goodData.exitTrace →
      Entry.run subtree (Entry.leaf masks force) 0 [] exit = some (18,u))
    (done : Entry.Returned extracted u pins)
    (tree : "put" ∈ u → Reclaim.Release refs (Rundown.add32 1 vfs.delta) events)
    (finish : "save" ∈ b → Entry.run vfs.destroy (Inode.destroying true) 0 [] free = some (4,c))
    (drop : "put" ∈ c → Reclaim.Release refs 1 last) :
    ProcTree.find subdir locked = some p ∧ b = Inode.bound ∧ pins = 0 ∧
    events = [] ∧ last = Reclaim.reclaimed := by
  have published : t = Entry.published := by
    rcases register_result (success (by decide)) with eq | rfl | rfl
    · exact eq
    · contradiction
    · contradiction
  have found := (named_lookup (insert (by rw [published]; decide)) kept ok).2
  rw [found] at hit
  have initialRef : Reclaim.History refs 1 (0+1) [] := .start
  obtain ⟨_, got, rfl⟩ := lookup_hit initialRef (by decide) (allocated := true) hit called
  obtain ⟨zero, _, one, keep⟩ := unload_reclaim success nonnull path done got tree
  have after := Reclaim.History.put got (tree (by
    have h := unload_result (success (by decide)) nonnull (path (by decide)) done
    rw [h.2.2.2.1]
    decide))
  rw [one] at after
  have final := inode_put (other := 0) (finish (by decide)) after drop
  exact ⟨found, rfl, zero, keep, final.2.2⟩

theorem buffer_result {q s} (path : Buffer.Reach routing goodData q 28 s) :
    s ∈ Buffer.returns q ∧ s.1.count 15 = s.1.count 27 ∧ s.1.count 27 ≤ 1 ∧
    (15 ∈ s.1 → s.1.getLast? = some 27) ∧
    (24 ∈ s.1 → s.2 = if q.complete then .callback else .efault) := by
  rw [routing_match] at path
  exact ⟨Buffer.returned (by decide) path, Buffer.cleanup_safe (by decide) path⟩

theorem buffer_copy {cmd allocated rv left s}
    (path : Buffer.Reach routing goodData (Buffer.observe goodData cmd allocated rv left) 24 s) :
    cmd.toNat = goodData.cmd ∧ allocated = true ∧ 0 ≤ rv.toInt ∧
    s = ([15,22], .pending) ∧ goodData.output < 2^31 ∧
    (∀ w ∈ goodData.writes, w.1 + w.2 ≤ max goodData.input goodData.output) ∧
    ∀ i < goodData.output, ∃ w ∈ goodData.writes, w.1 ≤ i ∧ i < w.1 + w.2 := by
  rw [routing_match] at path
  simpa only [Buffer.observe, beq_iff_eq, decide_eq_true_eq] using
    Buffer.copy_safe (by decide) path

theorem no_copy_in (q s) : ¬Buffer.Reach routing goodData q 17 s := by
  rw [routing_match]
  exact Buffer.no_input (by decide) q s

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let audit ← Klean.auditProofModules [`Snapshot, `Rundown, `Buffer, `Entry, `Reclaim, `Inode, `Timer, `Spin, `Hook, `Device, `Major]
  IO.println audit.summary
  for n in [%s] do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println "AxiomGate ok (procfs, timer, IRQ, notifier, device and three compiled projections)"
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
    for name in ("Snapshot", "Rundown", "Buffer", "Entry", "Reclaim", "Inode", "Timer", "Spin", "Hook", "Device", "Major"):
        subprocess.run(["lean", "-o", out / f"{name}.olean", f"{name}.lean"],
                       cwd=HERE, env=env, check=True)
    subprocess.run(["lean", proof], cwd=ROOT, env=env, check=True)
    artifact = out / ("snapshot.ko" if linked else "snapshot.o")
    digest = cases["good"][0]
    require(hashlib.sha256(artifact.read_bytes()).hexdigest() == digest, "artifact changed")
    (out / "verified.sha256").write_text(f"{digest}  {artifact.name}\n")
    print("accepted good, rejected leak and sleep")


if __name__ == "__main__":
    main()
