"""Project the pinned BPF ID helpers onto their guarded access graphs."""

import subprocess
import sys
import tomllib

from . import replay
import kernel_extract
import kernel_flow

SPEC = tomllib.loads((replay.HERE / "idr.toml").read_text())


def calls(fn):
    # Check every target before cfg_of_fn, which skips unresolved successors.
    labels = {label for label, _ in fn["blocks"]}
    for block, (_, instructions) in enumerate(fn["blocks"]):
        term = instructions[-1]
        targets = {"br": ["target"], "cbr": ["t", "f"], "ret": []}.get(term["op"])
        if targets is None or any(term[key].lstrip("%") not in labels for key in targets):
            raise ValueError(f"{fn['name']}: unexpected terminator or missing successor")
        for ins in instructions:
            op = ins["op"]
            if op == "call" and ins["callee"] not in SPEC["neutral_calls"]:
                yield block, ins
            elif op == "call_asm" and ins["text"] not in SPEC["neutral_asm"]:
                raise ValueError(f"{fn['name']}: unexpected assembly")
            elif op in ("extram", "callbr"):
                raise ValueError(f"{fn['name']}: unsupported instruction")


def project(fn, rt):
    # Match sites in IR order. Path properties, including retries, are checked
    # over the resulting graph in Lean.
    name = fn["name"]
    obj, variant, access, shape = SPEC["functions"][name]
    table, lock = SPEC["objects"][obj]
    rule = replay.PACK["preempt_rt"]["resources"]["plain"] if rt else SPEC[variant]
    sites = list(calls(fn))
    count = 1 if shape == "removeId" else 2
    bh = rt and variant == "bh"
    if len(sites) != count + 2 + (2 if bh else 0):
        raise ValueError(f"{name}: unexpected call count")
    if bh:
        (first, disable), *sites, (last, enable) = sites
        if (disable["callee"] != SPEC["rt_bh"]["disable"] or
                enable["callee"] != SPEC["rt_bh"]["enable"] or
                not disable["args"] or disable["args"] != enable["args"] or
                first != sites[0][0] or last != sites[-1][0]):
            raise ValueError(f"{name}: mismatched BH pair")

    (start, acquire), *uses, (end, release) = sites
    if acquire["callee"] != rule["acquire"] or acquire["args"] != [lock]:
        raise ValueError(f"{name}: wrong lock acquisition")
    args = [lock]
    if rule.get("save_flags"):
        if not acquire["result"]:
            raise ValueError(f"{name}: missing IRQ flags")
        args.append(acquire["result"])
    if release["callee"] != rule["release"] or release["args"] != args:
        raise ValueError(f"{name}: wrong lock release or IRQ flags")

    actions = [(start, "lock")]
    for block, ins in uses:
        if ins["callee"] != access or len(ins["args"]) != 2 or ins["args"][0] != table:
            raise ValueError(f"{name}: wrong ID access")
        actions.append((block, "access"))
    actions.append((end, "unlock"))
    cfg = kernel_flow.cfg_of_fn(fn)
    actions.extend((b, a) for b, a in cfg["actions"] if a == "ret")
    return dict(cfg, actions=sorted(actions, key=lambda pair: pair[0]))


def extract(work, commands, options):
    enabled = options.get(SPEC["requires"]) == "y"
    if enabled != (SPEC["source"] in commands):
        raise ValueError("BPF ID source selection disagrees with Kconfig")
    if not enabled:
        return {}
    path = kernel_extract.ll_path(work / "ir", commands[SPEC["source"]])
    graphs = {}
    with open(path) as stream:
        for fn in kernel_extract.iter_functions(stream.read()):
            name = fn["name"]
            if name in SPEC["functions"]:
                if name in graphs:
                    raise ValueError(f"duplicate helper {name}")
                graphs[name] = project(fn, options.get("CONFIG_PREEMPT_RT") == "y")
    missing = SPEC["functions"].keys() - graphs.keys()
    if missing:
        raise ValueError(f"missing ID helpers: {sorted(missing)}")
    return graphs


def atomic_conflicts(rt, graphs):
    """Find entry walks to blocking acquisitions with a raw lock held or IRQs masked."""
    rules = replay.PACK["preempt_rt"] if rt else replay.PACK
    if not rules["resources"]["plain"].get("may_sleep"):
        return {}
    paths = {}
    for name, cfg in graphs.items():
        # The pinned helpers take the lock on entry or one branch away.
        entry = cfg["entry"]
        lock, = (b for b, action in cfg["actions"] if action == "lock")
        if entry == lock:
            paths[name] = [entry]
        elif (entry, lock) in cfg["edges"]:
            paths[name] = [entry, lock]
        else:
            raise ValueError(f"{name}: expected a direct path to the ID lock")
    return paths


def prove(reports):
    if {rt for rt, graphs, _ in reports if graphs} != {False, True}:
        raise ValueError("both RT and non-RT ID graphs are required")
    source = [(replay.HERE / "Idr.lean").read_text(), "open Klean.Flow LinuxIdr"]
    for i, (rt, graphs, conflicts) in enumerate(reports):
        if conflicts.keys() - graphs.keys():
            raise ValueError("atomic conflict without an ID graph")
        for name, cfg in graphs.items():
            key = f"{i}_{name}"
            shape = SPEC["functions"][name][3]
            mode = str(rt).lower()
            path = f"(some {conflicts[name]})" if name in conflicts else "none"
            source.append(kernel_flow.lean_cfg(key, cfg))
            source.append(f"""
theorem replay_{key} :
    Safe (lower {mode} false cfg_{key}) [] ∧
    AtomicResult (lower {mode} true cfg_{key}) {path} := by
  have matchGraph : cfg_{key} = graph .{shape} := by rfl
  rw [matchGraph]
  exact ⟨safe .{shape} {mode}, atomicResult .{shape} {mode}⟩

open Lean in
#eval show CoreM Unit from do
  unless Klean.constantOk (← getEnv) ``replay_{key} do throwError "AxiomGate failed"
""")
    subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(source),
                   text=True, stdout=sys.stderr, cwd=replay.ROOT, check=True)
