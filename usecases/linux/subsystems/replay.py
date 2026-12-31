"""Measure the six Linux subsets and replay Core.lean and Vma.lean against IR."""
import argparse
import json
from pathlib import Path
import shlex
import subprocess
import sys
from collections import Counter

TOOLS = Path(__file__).resolve().parents[3] / "tools"
sys.path.insert(0, str(TOOLS))
import kernel_extract as extract
import kernel_flow as flow

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "module"))
import vma


FILES = {"kernel/seccomp.c": "seccomp", "kernel/futex/core.c": "futex", "mm/slub.c": "slub"}
DIRS = {"fs/proc": "proc", "kernel/sched": "sched", "kernel/locking": "locking"}
GROUPS = [*FILES.values(), *DIRS.values()]

# Direct calls counted for the additional property denominators.
IRQ = {"_raw_spin_lock_irq", "_raw_spin_unlock_irq", "_raw_spin_lock_irqsave",
       "_raw_spin_unlock_irqrestore"}
BLOCKING = {"schedule", "schedule_timeout", "wait_for_completion", "unmap_mapping_range",
            "_copy_to_user", "_copy_from_user", "pde_seq_release", "close_pdeo", "mmput",
            "down_read", "down_read_killable", "readlink_copy", "proc_exec_id_permission",
            "proc_exec_id_lock", "proc_fill_cache"}
MM = {"get_task_mm", "mmput"}
FD_CALLERS = {"seq_show", "proc_readfd_common"}
PTE_WALKS = {"smaps_pte_range": "smaps", "clear_refs_pte_range": "clearRefs",
             "pagemap_pmd_range": "pagemap", "pagemap_scan_pmd_entry": "pagemapScan"}

# Function names in this build, paired with the corresponding Lean graphs.
GRAPHS = {
    **PTE_WALKS,
    "do_seccomp": "seccomp", "futex_q_lockptr_lock": "futex",
    "barn_get_empty_sheaf": "barn", "proc_pid_statm": "statm",
    "barn_replace_empty_sheaf": "barn", "barn_replace_full_sheaf": "replaceFull",
    "proc_pid_status": "status", "proc_entry_rundown": "rundown",
    "proc_exec_id_open": "execOpen", "do_task_stat": "taskStatBase",
    "proc_ns_get_link": "nsGet", "proc_ns_readlink": "nsRead",
    "proc_exec_id_lock": "execLockBase", "proc_exec_id_unlock": "execUnlockBase",
    "seq_show": "fdInfo", "proc_readfd_common": "readFd", "proc_reg_release": "regRelease",
    "close_pdeo": "closePdeo", "do_wait_intr": "waitIntr false",
    "do_wait_intr_irq": "waitIntr true", "__down": "down",
    "__down_timeout": "down", "__down_common": "downCommon",
}


def prepare(build, source, work):
    """Keep the original include paths without emitting dependency files into the build."""
    groups = {g: [] for g in GROUPS}
    for entry in json.loads((build / "compile_commands.json").read_text()):
        path = Path(entry["file"])
        if not path.is_relative_to(source):
            continue
        rel = path.relative_to(source)
        group = FILES.get(str(rel)) or DIRS.get(str(rel.parent))
        if not group:
            continue
        args = shlex.split(entry["command"])
        if args[0] != "clang" or not args[1].startswith("-Wp,-MMD,"):
            raise ValueError(f"Unexpected compilation command for {rel}")
        args[1] = f"-working-directory={build}"
        groups[group].append(dict(entry, command=shlex.join(args)))

    for group, entries in groups.items():
        dest = work / group
        dest.mkdir()
        (dest / "compile_commands.json").write_text(json.dumps(entries))
        subprocess.run([sys.executable, TOOLS / "kernel_extract.py", "--build-dir", dest,
                        "--work-dir", dest, "--jobs", "2", "--json", dest / "extract.json"],
                       check=True)
        subprocess.run([sys.executable, TOOLS / "kernel_flow.py", "--work-dir", dest,
                        "--emit-lean", dest / "certs", "--shard-size", "10",
                        "--json", dest / "flow.json"], check=True)


def success_edge(fn, block, call, zero, *, equal=False):
    """Return the successor selected by a successful result comparison."""
    blocks = fn["blocks"]
    cmp, branch = blocks[block][1][-2:]
    if not (cmp["op"] == "icmp" and cmp["pred"] == "eq" and cmp["lhs"] == call["result"]
            and cmp["rhs"] == zero and branch["op"] == "cbr" and branch["cond"] == cmp["result"]):
        raise ValueError(f"Unexpected result test in {fn['name']}")
    target = branch["t" if equal else "f"]
    return [label for label, _ in blocks].index(target.lstrip("%"))


def field_at(insn, base, offset):
    return (insn["op"] == "gep" and insn["elem"] == "i8" and insn["base"] == base
            and insn["steps"] == [("i64", str(offset))])


def loads_ptr(insn, slot):
    return insn["op"] == "load" and insn["raw"].split(", align")[0] == f"load ptr, ptr {slot}"


def check_exec_lock(fn, calls):
    """Check all exec_update_lock operands against the same task->signal slot."""
    defs = {i["result"]: i for _, block in fn["blocks"] for i in block if i["result"]}
    arg = {"do_task_stat": 3, "proc_exec_id_lock": 1, "proc_exec_id_unlock": 0}.get(fn["name"])
    if arg is not None:
        task = fn["pnames"][arg]
    else:
        task, = [c["result"] for _, c in calls if c["callee"] == "get_pid_task"]
    slot, = [i["result"] for i in defs.values() if field_at(i, task, 1504)]
    for _, c in calls:
        if c["callee"] not in {"down_read_killable", "up_read"}:
            continue
        field = defs[c["args"][0]]
        if not (field_at(field, field["base"], 688) and loads_ptr(defs[field["base"]], slot)):
            raise ValueError(f"Unexpected exec_update_lock operand in {fn['name']}")
    if fn["name"] in {"proc_exec_id_lock", "proc_exec_id_unlock"}:
        check_exec_group(fn, slot)


def check_exec_group(fn, slot):
    """Check same_thread_group at entry and cleanup, and classify every return phi input."""
    blocks = fn["blocks"]
    current, cast, _, _, other = blocks[0][1][:5]
    if not (current["op"] == "call_asm" and current["args"] == ["@current_task"]
            and current["text"] == "movq %gs:${1:a}, $0"
            and cast["op"] == "inttoptr" and cast["v"] == current["result"]
            and field_at(other, cast["result"], 1504)):
        raise ValueError("Unexpected current->signal address")
    locking = fn["name"] == "proc_exec_id_lock"
    for b, target in ([(0, 2), (4, 7)] if locking else [(0, 2)]):
        left, right = [i for i in blocks[b][1] if i["op"] == "load"]
        if not (loads_ptr(left, slot) and loads_ptr(right, other["result"])
                and success_edge(fn, b, left, right["result"], equal=True) == target):
            raise ValueError("Unexpected same_thread_group test")
    if locking:
        down = blocks[1][1][1]
        perm = blocks[3][1][0]
        phi, ret = blocks[7][1]
        inputs = [("0", 6), (down["result"], 1), ("0", 2),
                  (perm["result"], 4), (perm["result"], 5)]
        if not (down["callee"] == "down_read_killable" and perm["callee"] == "proc_exec_id_permission"
                and success_edge(fn, 3, perm, "0", equal=True) == 6
                and phi["op"] == "phi" and phi["ty"] == "i32"
                and phi["incoming"] == [(v, "%" + blocks[b][0]) for v, b in inputs]
                and ret["op"] == "ret" and ret["v"] == phi["result"]):
            raise ValueError("Unexpected exec lock return value")


def fd_calls(fn, calls):
    """Preserve instruction order while distinguishing nested locks and inlined task puts."""
    task, = [c["result"] for _, c in calls if c["callee"] == "get_pid_task"]
    enter, = [c for _, c in calls if c["callee"] == "proc_exec_id_lock"]
    leave, = [c for _, c in calls if c["callee"] == "proc_exec_id_unlock"]
    if enter["args"][1] != task or leave["args"] != [task]:
        raise ValueError("Exec calls disagree on task")
    defs = {i["result"]: i for _, block in fn["blocks"] for i in block if i["result"]}
    inner = None
    if fn["name"] == "seq_show":
        outer, inner = [c["args"][0] for _, c in calls if c["callee"] == "_raw_spin_lock"]
        releases = [c["args"] for _, c in calls if c["callee"] == "_raw_spin_unlock"]
        files, = [i["result"] for i in defs.values() if field_at(i, task, 1488)]
        base = defs[inner]["base"]
        if not (field_at(defs[outer], task, 1632) and loads_ptr(defs[base], files)
                and field_at(defs[inner], base, 128) and releases == [[inner], [outer]]):
            raise ValueError("Unexpected task or files lock operands")
    for b, (_, block) in enumerate(fn["blocks"]):
        for i in block:
            if i["op"] == "call":
                if i["callee"] in {"_raw_spin_lock", "_raw_spin_unlock"} and i["args"] == [inner]:
                    i = dict(i, callee=i["callee"] + "_files")
                yield b, i
            elif i["op"] == "call_asm" and i["text"] == "lock xaddl $0, $1":
                ptr, delta, src = i["args"]
                if not (i["sideeffect"] and ptr == src and delta == "-1" and field_at(defs[ptr], task, 40)):
                    raise ValueError("Unexpected task usage decrement")
                yield b, dict(i, callee="put_task_struct")


def pte_calls(fn, calls):
    """Trace the output lock slot and the two inline preemption operations."""
    mapping, = [c for _, c in calls if c["callee"] == "pte_offset_map_lock"]
    unlock, = [c for _, c in calls if c["callee"] == "_raw_spin_unlock"]
    slot = mapping["args"][3]
    defs = {i["result"]: i for _, block in fn["blocks"] for i in block if i["result"]}
    if not (defs[slot]["op"] == "alloca" and loads_ptr(defs[unlock["args"][0]], slot)):
        raise ValueError("Page table unlock uses a different output slot")
    for b, (_, block) in enumerate(fn["blocks"]):
        for i in block:
            if i["op"] == "call":
                yield b, i
            elif i["op"] == "call_asm" and i["text"] == "decq %gs:$0":
                if not i["sideeffect"] or i["args"] != ["@__preempt_count"] * 2:
                    raise ValueError("Unexpected preemption counter in pte_unmap")
                yield b, dict(i, callee="pte_unmap")
            elif i["op"] == "call_asm" and i["text"] == "call preempt_schedule_thunk":
                yield b, dict(i, callee="preempt_schedule_thunk")


def check_stats(fn):
    """Justify statsEdges using the mode, cleanup pointer and saved flags phis."""
    blocks = fn["blocks"]
    labels = ["%" + label for label, _ in blocks]
    first, retry = labels[36], labels[47]
    lock, _ = blocks[47][1]
    restore, _ = blocks[38][1]
    mode, ptr, flags = blocks[42][1][3:6]
    branch = blocks[45][1][-1]
    field = blocks[36][1][-2]
    exec_field = blocks[0][1][-4]
    seq = blocks[36][1][1]
    if not (lock["callee"] == "_raw_spin_lock_irqsave" and lock["args"] == [field["result"]]
            and field["op"] == "gep" and field["elem"] == "i8" and field["steps"] == [("i64", "196")]
            and field["base"] == exec_field["base"]
            and all(i["op"] == "phi" for i in (mode, ptr, flags))
            and mode["incoming"] == [("true", first), ("false", retry)]
            and branch["op"] == "cbr" and branch["cond"] == mode["result"]
            and (branch["t"], branch["f"]) == (labels[46], labels[37])
            and ptr["incoming"] == [("null", first), (field["result"], retry)]
            and success_edge(fn, 37, ptr, "null") == 38
            and flags["incoming"] == [(seq["result"], first), (lock["result"], retry)]
            and restore["callee"] == "_raw_spin_unlock_irqrestore"
            and restore["args"] == [ptr["result"], flags["result"]]):
        raise ValueError("Unexpected stats_lock retry or cleanup")
    for b, op in [(34, "incq"), (39, "decq")]:
        if not any(i["op"] == "call_asm" and i["text"] == f"{op} %gs:$0"
                   and i["args"] == ["@__preempt_count"] * 2 for i in blocks[b][1]):
            raise ValueError("Missing preemption boundary around stats_lock")


def task_mm_edge(fn, call):
    """Both the early test and the final mmput decision branch on the same i1."""
    blocks = fn["blocks"]
    cmp, early = blocks[4][1][-2:]
    late = blocks[63][1][-1]
    if not (cmp["op"] == "icmp" and cmp["pred"] == "ne" and cmp["lhs"] == call["result"]
            and cmp["rhs"] == "null" and early["op"] == late["op"] == "cbr"
            and early["cond"] == late["cond"] == cmp["result"]
            and early["t"] == "%" + blocks[5][0] and late["t"] == "%" + blocks[64][0]):
        raise ValueError("Unexpected do_task_stat mm null test")
    return 64


def check_barn_flags(fn, b, success):
    """Trace the saved IF bit on failure and both inputs of the restore phi on success."""
    blocks = fn["blocks"]
    labels = ["%" + label for label, _ in blocks]
    save, disable, attempt, _, branch = blocks[b][1]
    failure = labels.index(branch["t"])
    mask, _, _ = blocks[failure][1]
    enable = success_edge(fn, failure, mask, "0")
    sti, _ = blocks[enable][1]
    spin, _ = blocks[b - 1][1]
    phi = blocks[success][1][0]
    restore, = [i for _, insns in blocks for i in insns
                if i.get("callee") == "_raw_spin_unlock_irqrestore"]
    if not (save["op"] == "call_asm" and "__raw_save_flags" in save["text"]
            and disable["text"] == "cli" and sti["text"] == "sti"
            and mask["op"] == "and" and mask["lhs"] == save["result"] and mask["rhs"] == "512"
            and spin["callee"] == "_raw_spin_lock_irqsave" and spin["args"] == attempt["args"]
            and phi["op"] == "phi" and phi["incoming"] == [
                (spin["result"], labels[b - 1]), (save["result"], labels[b])]
            and restore["args"] == spin["args"] + [phi["result"]]):
        raise ValueError(f"Unexpected IRQ save or restore in {fn['name']}")
    return failure


def compare_exchange(fn, out):
    """Check the locked test and the two field updates before emitting the LLVM instance."""
    blocks = fn["blocks"]
    name = fn["name"]
    # node_barn offsets for nr_full and nr_empty in this build.
    offsets = (48, 52) if name == "barn_replace_empty_sheaf" else (52, 48)
    fields = {int(i["steps"][0][1]): i["result"] for _, block in blocks for i in block
              if i["op"] == "gep" and i["base"] == "%0" and i["elem"] == "i8"}
    locked = len(blocks) - 4
    test = blocks[locked][1][-3]
    if (test["raw"].split(", align")[0] != f"load i32, ptr {fields[offsets[0]]}"
            or success_edge(fn, locked, test, "0") != locked + 1):
        raise ValueError(f"Unexpected locked counter test in {name}")
    body = blocks[locked + 1][1]
    dec, inc = [j for j, i in enumerate(body) if i["op"] == "add"]
    for j, offset in zip((dec, inc), offsets):
        load, add, store = body[j - 1:j + 2]
        ptr = fields[offset]
        if not (load["raw"].split(", align")[0] == f"load i32, ptr {ptr}"
                and load["result"] == add["lhs"]
                and store["raw"].split(", align")[0] == f"store i32 {add['result']}, ptr {ptr}"):
            raise ValueError(f"Unexpected counter update in {name}")
    a, b = body[dec], body[inc]
    src, dst, other, result = [v.removeprefix("%") for v in
                               (a["lhs"], a["result"], b["lhs"], b["result"])]
    print(f"""namespace {name}
def dec : Stmt := {extract.emit_insn(a)}
def inc : Stmt := {extract.emit_insn(b)}
example (r s : Rt) (n m : Nat) (take : r.get "{src}" = some n)
    (give : s.get "{other}" = some m) (lo : 0 < n) (hi : n + m < 2^32) :
    applyInstr r dec.result dec.body = some (r.set "{dst}" (n - 1)) ∧
    applyInstr s inc.result inc.body = some (s.set "{result}" (m + 1)) ∧
    n - 1 < 2^32 ∧ m + 1 < 2^32 ∧ n - 1 + (m + 1) = n + m :=
  barn_exchange "{src}" "{dst}" "{other}" "{result}" r s n m take give lo hi
end {name}""", file=out)


def compare(fn, calls, out):
    """Reconstruct the projected effects independently of the written certificates."""
    name = fn["name"]
    cfg = flow.cfg_of_fn(fn)
    returns = [(b, a) for b, a in cfg["actions"] if a == "ret"]
    actions = []
    branch_actions = []
    effects = {
        "_raw_spin_lock": ["acq:spinlock"], "_raw_spin_unlock": ["rel:spinlock"],
        "_raw_spin_lock_irq": ["acq:irq", "acq:spinlock"],
        "_raw_spin_unlock_irq": ["rel:spinlock", "rel:irq"],
        "_raw_spin_lock_irqsave": ["acq:saved", "acq:spinlock"],
        "_raw_spin_unlock_irqrestore": ["rel:spinlock", "rel:saved"],
        **{symbol: ["sleep"] for symbol in BLOCKING},
        "close_pdeo": ["rel:spinlock", "sleep"],
        "mmput": ["sleep", "rel:mm"],
        "up_read": ["rel:rwsem"], "proc_exec_id_unlock": ["rel:exec"],
        "put_task_struct": ["rel:task"],
        "pte_unmap": ["rel:rcu"], "preempt_schedule_thunk": ["sleep"],
        "_raw_spin_lock_files": ["acq:files"], "_raw_spin_unlock_files": ["rel:files"],
    }
    if name == "futex_q_lockptr_lock":
        # The source RCU guard is inlined in this build.
        actions.extend([(0, "acq:rcu"), (2, "rel:rcu")])
    if name == "do_task_stat":
        check_stats(fn)
        actions.extend([(34, "acq:rcu"), (39, "rel:rcu")])
    if name in FD_CALLERS:
        calls = list(fd_calls(fn, calls))
    if name in PTE_WALKS:
        calls = list(pte_calls(fn, calls))
    if name == "proc_exec_id_unlock":
        check_exec_lock(fn, calls)
    for b, call in calls:
        if call.get("indirect"):
            actions.append((b, "sleep"))
            continue
        symbol = call["callee"]
        actions.extend((b, a) for a in effects.get(symbol, []))
        test = b
        new = cfg["n"]
        if symbol == "down_read_killable":
            check_exec_lock(fn, calls)
            success = success_edge(fn, b, call, "0", equal=True)
            actions.append((new, "acq:rwsem"))
        elif symbol == "pte_offset_map_lock":
            success = success_edge(fn, b, call, "null")
            actions.extend([(new, "acq:rcu"), (new, "acq:spinlock")])
        elif symbol == "get_pid_task" and name in FD_CALLERS:
            success = success_edge(fn, b, call, "null")
            actions.append((new, "acq:task"))
        elif symbol == "proc_exec_id_lock":
            success = success_edge(fn, b, call, "0", equal=True)
            actions.append((new, "acq:exec"))
        elif symbol == "_raw_spin_trylock":
            success = success_edge(fn, b, call, "0")
            failure = check_barn_flags(fn, b, success)
            actions.extend([(b, "acq:saved"), (failure, "rel:saved"), (new, "acq:spinlock")])
        elif symbol == "lock_task_sighand":
            success = success_edge(fn, b, call, "null")
            restore, = [c for block, c in calls if c["callee"] == "_raw_spin_unlock_irqrestore"
                        and (name != "do_task_stat" or block == 30)]
            flags, = [i for _, block in fn["blocks"] for i in block
                      if i["result"] == restore["args"][1]]
            if flags["raw"].split(", align")[0] != f"load i64, ptr {call['args'][1]}":
                raise ValueError("Sighand restore uses a different flags slot")
            actions.extend([(new, "acq:saved"), (new, "acq:spinlock")])
        elif symbol == "get_task_mm":
            puts = [c["args"] for _, c in calls if c["callee"] == "mmput"]
            if puts != [[call["result"]]]:
                raise ValueError("mmput argument differs from get_task_mm result")
            test = {"proc_pid_status": 23, "do_task_stat": 63}.get(name, b)
            if test != b:
                actions.append((b, "acq:optional_mm"))
                # Discharge at the branch, after any calls in the test block.
                branch_actions.append((test, "rel:optional_mm"))
            success = (task_mm_edge(fn, call) if name == "do_task_stat"
                       else success_edge(fn, test, call, "null"))
            actions.append((new, "acq:mm"))
        else:
            continue
        cfg["n"] += 1
        cfg["edges"].remove((test, success))
        cfg["edges"].extend([(test, new), (new, success)])

    cfg["edges"].sort()
    cfg["actions"] = sorted(actions + branch_actions, key=lambda pair: pair[0]) + returns
    print(flow.lean_cfg(name, cfg), file=out)
    print(f"example : cfg_{name} = {GRAPHS[name]} := by decide", file=out)
    if name == "barn_get_empty_sheaf":
        add, = [i for i in fn["blocks"][7][1] if i["op"] == "add"]
        print(f"def decrement : Stmt := {extract.emit_insn(add)}", file=out)
        print("""example (r : Rt) (n : Nat) (h : r.get "28" = some n)
    (lo : 0 < n) (hi : n < 2^32) :
    applyInstr r decrement.result decrement.body = some (r.set "29" (n - 1)) ∧
    n - 1 < 2^32 := barn_decrement "28" "29" r n h lo hi""", file=out)
    elif name in {"barn_replace_empty_sheaf", "barn_replace_full_sheaf"}:
        compare_exchange(fn, out)


def measure(work, out):
    print("import Vma\nopen Linux.Core Klean.Flow Klean.Llvm", file=out)
    found = Counter()
    for group in GROUPS:
        directory = work / group
        report = json.loads((directory / "extract.json").read_text())
        verdicts = json.loads((directory / "flow.json").read_text())
        pending = {(v["file"], v["fn"]) for v in verdicts["verdicts"] if not v["certified"]}
        counts = Counter()
        projected = Counter()
        for path in sorted(directory.glob("*.ll")):
            ir = path.read_text()
            iterator = {}
            for fn in extract.parse_ll(ir):
                insns = [(b, i) for b, (_, block) in enumerate(fn["blocks"]) for i in block]
                calls = [(b, i) for b, i in insns if i["op"] == "call"]
                symbols = {i["callee"] for _, i in calls}
                counts["functions"] += 1
                sites = {
                    "irq": bool(symbols & IRQ),
                    "blocking": bool(symbols & BLOCKING),
                    "mm": bool(symbols & MM),
                    "task": "get_pid_task" in symbols,
                    "pte": "pte_offset_map_lock" in symbols,
                    "i32_dec": any(i["op"] == "add" and i["ty"] == "i32" and i["rhs"] == "-1"
                                   for _, i in insns),
                }
                counts.update(sites)
                name = fn["name"]
                if name not in GRAPHS and name not in vma.FUNCTIONS:
                    continue
                if (path.name, name) in pending:
                    projected["additional"] += 1
                projected.update(k for k in ("irq", "blocking", "mm") if sites[k])
                if name in PTE_WALKS:
                    projected["pte"] += sites["pte"]
                if name in FD_CALLERS or name == "m_start":
                    projected["task"] += sites["task"]
                if name in {"barn_get_empty_sheaf", "barn_replace_empty_sheaf",
                            "barn_replace_full_sheaf"}:
                    projected["i32_dec"] += sites["i32_dec"]
                found[name] += 1
                if name in vma.FUNCTIONS:
                    iterator[name] = fn
                else:
                    compare(fn, calls, out)
            if iterator:
                vma.callbacks(ir)
                vma.project(iterator, out)
        if not (report["config_sources"] == report["tus_parsed"] and
                counts["functions"] == report["functions_extracted"]):
            raise ValueError(f"Incomplete extraction for {group}")
        print(group, report["tus_parsed"], dict(counts),
              {k: verdicts[k] for k in ("total", "ok", "certified")}, "projected", dict(projected))
    if found != Counter([*GRAPHS, *vma.FUNCTIONS]):
        raise ValueError(f"Expected one definition per graph, found {found}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--extract", nargs=2, type=Path, metavar=("BUILD", "SOURCE"))
    args = parser.parse_args()
    work = args.work.resolve()
    if args.extract:
        work.mkdir(parents=True, exist_ok=True)
        prepare(*(p.resolve() for p in args.extract), work)
    with (work / "Replay.lean").open("w") as out:
        measure(work, out)
