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


def strip_bh(name, sites):
    (first, disable), *inner, (last, enable) = sites
    if (disable["callee"] != SPEC["rt_bh"]["disable"] or
            enable["callee"] != SPEC["rt_bh"]["enable"] or
            not disable["args"] or disable["args"] != enable["args"] or
            first != inner[0][0] or last != inner[-1][0]):
        raise ValueError(f"{name}: mismatched BH pair")
    return inner


def with_returns(fn, actions):
    cfg = kernel_flow.cfg_of_fn(fn)
    actions.extend((b, a) for b, a in cfg["actions"] if a == "ret")
    return dict(cfg, actions=sorted(actions, key=lambda pair: pair[0]))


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
        sites = strip_bh(name, sites)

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
    return with_returns(fn, actions)


def project_map_fd(fn, rt):
    # Non-RT duplicates the unlock across the lookup branches. RT merges
    # the branches before unlocking and re-enabling bottom halves.
    spec = SPEC["map_fd"]
    name = fn["name"]
    table, lock = SPEC["objects"][spec["object"]]
    rule = replay.PACK["preempt_rt"]["resources"]["plain"] if rt else SPEC["bh"]
    sites = list(calls(fn))
    if len(sites) != (9 if rt else 8):
        raise ValueError(f"{name}: unexpected call count")
    (_, check), *inner, (fd, create), (put, drop) = sites
    if rt:
        inner = strip_bh(name, inner)
    (start, acquire), (read, lookup), *miss, (hit, inc), (end, release) = inner
    if check["callee"] != spec["check_attr"]:
        raise ValueError(f"{name}: unexpected attribute check")
    if acquire["callee"] != rule["acquire"] or acquire["args"] != [lock]:
        raise ValueError(f"{name}: wrong lock acquisition")
    if (lookup["callee"] != spec["lookup"] or len(lookup["args"]) != 2 or
            lookup["args"][0] != table or not lookup["result"]):
        raise ValueError(f"{name}: wrong ID access")
    actions = [(start, "lock"), (read, "access")]
    if inc["callee"] != spec["inc"] or inc["args"] != [lookup["result"], "true"]:
        raise ValueError(f"{name}: reference attempt must use lookup result")
    for _, unlock in [*miss, (end, release)]:
        if unlock["callee"] != rule["release"] or unlock["args"] != [lock]:
            raise ValueError(f"{name}: wrong lock release")
    actions.extend((block, "unlock") for block, _ in miss)
    actions.extend([(hit, "inc"), (end, "unlock")])
    if (create["callee"] != spec["fd"] or len(create["args"]) != 4 or
            create["args"][1] != spec["fops"] or drop["callee"] != spec["put"] or
            drop["args"] != [create["args"][2]]):
        raise ValueError(f"{name}: mismatched FD creation and cleanup")
    # The RT merge forwards the reference result through a phi. Check the
    # incoming value on the hit edge without assuming branch feasibility.
    ref = inc["result"]
    arg = create["args"][2]
    if rt:
        hit_label = "%" + fn["blocks"][hit][0]
        forwarded = any(ins["op"] == "phi" and ins["result"] == arg and
                        (ref, hit_label) in ins["incoming"] for ins in fn["blocks"][end][1])
    else:
        forwarded = ref == arg
    if not ref or not forwarded:
        raise ValueError(f"{name}: FD argument must forward the reference result")
    actions.extend([(fd, "fd"), (put, "put")])
    return with_returns(fn, actions)


def extract(work, commands, options):
    enabled = options.get(SPEC["requires"]) == "y"
    if enabled != (SPEC["source"] in commands):
        raise ValueError("BPF ID source selection disagrees with Kconfig")
    if not enabled:
        return {}, None
    path = kernel_extract.ll_path(work / "ir", commands[SPEC["source"]])
    graphs = {}
    fd = SPEC["map_fd"]["function"]
    required = set(SPEC["functions"]) | {fd}
    rt = options.get("CONFIG_PREEMPT_RT") == "y"
    with open(path) as stream:
        for fn in kernel_extract.iter_functions(stream.read()):
            name = fn["name"]
            if name in required:
                if name in graphs:
                    raise ValueError(f"duplicate helper {name}")
                graphs[name] = project_map_fd(fn, rt) if name == fd else project(fn, rt)
    missing = required - graphs.keys()
    if missing:
        raise ValueError(f"missing ID helpers: {sorted(missing)}")
    fd_graph = graphs.pop(fd)
    return graphs, fd_graph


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
    if {rt for rt, graphs, _, _ in reports if graphs} != {False, True}:
        raise ValueError("both RT and non-RT ID graphs are required")
    source = [(replay.HERE / "Idr.lean").read_text(), "open Klean.Flow LinuxIdr"]
    for i, (rt, graphs, conflicts, fd) in enumerate(reports):
        if conflicts.keys() - graphs.keys():
            raise ValueError("atomic conflict without an ID graph")
        if bool(graphs) != (fd is not None):
            raise ValueError("inconsistent map FD coverage")
        mode = str(rt).lower()
        if fd is not None:
            source.append(kernel_flow.lean_cfg(f"{i}_map_fd", fd))
            source.append(f"""
theorem replay_{i}_map_fd : FdResult {mode} cfg_{i}_map_fd := by
  have matchGraph : cfg_{i}_map_fd = mapFdGraph {mode} := by rfl
  rw [matchGraph]
  exact mapFd {mode}

open Lean in
#eval show CoreM Unit from do
  unless Klean.constantOk (← getEnv) ``replay_{i}_map_fd do throwError "AxiomGate failed"
""")
        for name, cfg in graphs.items():
            key = f"{i}_{name}"
            shape = SPEC["functions"][name][3]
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
