"""Measure the six Linux subsets and emit ephemeral Lean comparisons for Core.lean."""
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


FILES = {"kernel/seccomp.c": "seccomp", "kernel/futex/core.c": "futex", "mm/slub.c": "slub"}
DIRS = {"fs/proc": "proc", "kernel/sched": "sched", "kernel/locking": "locking"}
GROUPS = [*FILES.values(), *DIRS.values()]

# Direct calls counted for the additional property denominators.
IRQ = {"_raw_spin_lock_irq", "_raw_spin_unlock_irq", "_raw_spin_lock_irqsave",
       "_raw_spin_unlock_irqrestore"}
BLOCKING = {"schedule", "schedule_timeout", "wait_for_completion", "unmap_mapping_range",
            "_copy_to_user", "_copy_from_user", "pde_seq_release", "close_pdeo", "mmput"}
MM = {"get_task_mm", "mmput"}

# Function names in this build, paired with the corresponding Lean graphs.
GRAPHS = {
    "do_seccomp": "seccomp", "futex_q_lockptr_lock": "futex",
    "barn_get_empty_sheaf": "barn", "proc_pid_statm": "statm",
    "barn_replace_empty_sheaf": "barn", "barn_replace_full_sheaf": "replaceFull",
    "proc_pid_status": "status", "proc_entry_rundown": "rundown",
    "proc_reg_release": "regRelease",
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


def success_edge(fn, block, call, zero):
    """LLVM branches to the false successor on a nonzero or non-null result."""
    blocks = fn["blocks"]
    cmp, branch = blocks[block][1][-2:]
    if not (cmp["op"] == "icmp" and cmp["pred"] == "eq" and cmp["lhs"] == call["result"]
            and cmp["rhs"] == zero and branch["op"] == "cbr" and branch["cond"] == cmp["result"]):
        raise ValueError(f"Unexpected result test in {fn['name']}")
    return [label for label, _ in blocks].index(branch["f"].lstrip("%"))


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
    effects = {
        "_raw_spin_lock": ["acq:spinlock"], "_raw_spin_unlock": ["rel:spinlock"],
        "_raw_spin_lock_irq": ["acq:irq", "acq:spinlock"],
        "_raw_spin_unlock_irq": ["rel:spinlock", "rel:irq"],
        "_raw_spin_lock_irqsave": ["acq:saved", "acq:spinlock"],
        "_raw_spin_unlock_irqrestore": ["rel:spinlock", "rel:saved"],
        **{symbol: ["sleep"] for symbol in BLOCKING},
        "close_pdeo": ["rel:spinlock", "sleep"], "indirect": ["sleep"],
        "mmput": ["sleep", "rel:mm"],
    }
    if name == "futex_q_lockptr_lock":
        # The source RCU guard is inlined in this build.
        actions.extend([(0, "acq:rcu"), (2, "rel:rcu")])
    for b, call in calls:
        symbol = call["callee"]
        if symbol not in {"_raw_spin_trylock", "get_task_mm", "lock_task_sighand"}:
            actions.extend((b, a) for a in effects.get(symbol, []))
            continue

        test = b
        if symbol == "get_task_mm":
            puts = [c["args"] for _, c in calls if c["callee"] == "mmput"]
            if puts != [[call["result"]]]:
                raise ValueError("mmput argument differs from get_task_mm result")
            if name == "proc_pid_status":
                test = 23
                actions.extend([(b, "acq:optional_mm"), (test, "rel:optional_mm")])
        success = success_edge(fn, test, call, "0" if symbol == "_raw_spin_trylock" else "null")
        new = cfg["n"]
        cfg["n"] += 1
        cfg["edges"].remove((test, success))
        cfg["edges"].extend([(test, new), (new, success)])
        if symbol == "_raw_spin_trylock":
            failure = check_barn_flags(fn, b, success)
            actions.extend([(b, "acq:saved"), (failure, "rel:saved"), (new, "acq:spinlock")])
        elif symbol == "lock_task_sighand":
            restore, = [c for _, c in calls if c["callee"] == "_raw_spin_unlock_irqrestore"]
            flags, = [i for _, block in fn["blocks"] for i in block
                      if i["result"] == restore["args"][1]]
            if flags["raw"].split(", align")[0] != f"load i64, ptr {call['args'][1]}":
                raise ValueError("Sighand restore uses a different flags slot")
            actions.extend([(new, "acq:saved"), (new, "acq:spinlock")])
        else:
            actions.append((new, "acq:mm"))

    cfg["edges"].sort()
    cfg["actions"] = sorted(actions, key=lambda pair: pair[0]) + returns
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
    print("import Core\nopen Linux.Core Klean.Flow Klean.Llvm", file=out)
    found = Counter()
    for group in GROUPS:
        directory = work / group
        report = json.loads((directory / "extract.json").read_text())
        verdicts = json.loads((directory / "flow.json").read_text())
        counts = Counter()
        for path in sorted(directory.glob("*.ll")):
            for fn in extract.parse_ll(path.read_text()):
                insns = [(b, i) for b, (_, block) in enumerate(fn["blocks"]) for i in block]
                calls = [(b, i) for b, i in insns if i["op"] == "call"]
                symbols = {i["callee"] for _, i in calls}
                counts["functions"] += 1
                counts["irq"] += bool(symbols & IRQ)
                counts["blocking"] += bool(symbols & BLOCKING)
                counts["mm"] += bool(symbols & MM)
                counts["i32_dec"] += any(i["op"] == "add" and i["ty"] == "i32"
                                         and i["rhs"] == "-1" for _, i in insns)
                if fn["name"] in GRAPHS:
                    found[fn["name"]] += 1
                    compare(fn, calls, out)
        if not (report["config_sources"] == report["tus_parsed"] and
                counts["functions"] == report["functions_extracted"]):
            raise ValueError(f"Incomplete extraction for {group}")
        print(group, report["tus_parsed"], dict(counts),
              {k: verdicts[k] for k in ("total", "ok", "certified")})
    if found != Counter(GRAPHS.keys()):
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
