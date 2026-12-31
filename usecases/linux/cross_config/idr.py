"""Project the pinned BPF ID helpers onto their guarded access graphs."""

import json
import subprocess
import sys
import tomllib

from . import profiles, replay
import kernel_extract
import kernel_flow

SPEC = tomllib.loads((replay.HERE / "idr.toml").read_text())
SPEC["irqsave"] = replay.PACK["irqsave"]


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
    if (disable["callee"] != SPEC["rt_bh"]["acquire"] or
            enable["callee"] != SPEC["rt_bh"]["release"] or
            len(disable["args"]) != 2 or disable["args"][1] != str(SPEC["rt_bh"]["count"]) or
            disable["args"] != enable["args"] or
            first != inner[0][0] or last != inner[-1][0]):
        raise ValueError(f"{name}: mismatched BH pair")
    return inner


def with_returns(fn, actions):
    cfg = kernel_flow.cfg_of_fn(fn)
    actions.extend((b, a) for b, a in cfg["actions"] if a == "ret")
    return dict(cfg, actions=sorted(actions, key=lambda pair: pair[0]))


def guard_actions(fn, cfg):
    """Read interrupt transitions from the original calls, including the RT BH pair."""
    fd = SPEC["map_fd"]
    events = {fd["lookup"]: "access", fd["inc"]: "inc", fd["fd"]: "fd", fd["put"]: "put"}
    for variant, token in SPEC["guards"].items():
        events[SPEC[variant]["acquire"]] = "acq:" + token
        events[SPEC[variant]["release"]] = "rel:" + token
    events.update({access: "access" for _, _, access, _ in SPEC["functions"].values()})
    actions = [(b, events[ins["callee"]]) for b, ins in calls(fn) if ins["callee"] in events]
    actions.extend((b, a) for b, a in cfg["actions"] if a == "ret")
    return sorted(actions, key=lambda pair: pair[0])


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


def error_pointer(magnitude):
    # read_val returns the raw constant expression up to the closing parenthesis.
    return f"inttoptr (i64 -{magnitude} to ptr"


def guard(fn, block, pred, ty, value, rhs):
    # cfg_of_fn sorts edges, so also retain the true and false targets in order.
    labels = {f"%{label}": i for i, (label, _) in enumerate(fn["blocks"])}
    instructions = fn["blocks"][block][1]
    term = instructions[-1]
    if not value or term["op"] != "cbr" or not any(
            ins["op"] == "icmp" and ins["result"] == term["cond"] and
            (ins["pred"], ins["ty"], ins["lhs"], ins["rhs"]) == (pred, ty, value, rhs)
            for ins in instructions):
        raise ValueError(f"{fn['name']}: expected {pred} guard on {value} in block {block}")
    return block, labels[term["t"]], labels[term["f"]]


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
    # On RT the lookup miss reaches the shared unlock with ERR_PTR(-ENOENT).
    ref = inc["result"]
    arg = create["args"][2]
    if rt:
        incoming = {(ref, "%" + fn["blocks"][hit][0]),
                    (error_pointer(spec["miss_errno"]), "%" + fn["blocks"][read][0])}
        forwarded = any(ins["op"] == "phi" and ins["ty"] == "ptr" and ins["result"] == arg
                        and len(ins["incoming"]) == 2 and set(ins["incoming"]) == incoming
                        for ins in fn["blocks"][end][1])
    else:
        forwarded = ref == arg
    if not ref or not forwarded:
        raise ValueError(f"{name}: FD argument must forward the reference result")
    actions.extend([(fd, "fd"), (put, "put")])
    cfg = with_returns(fn, actions)
    null = guard(fn, read, "eq", "ptr", lookup["result"], "null")
    error = guard(fn, end, "ugt", "ptr", arg, error_pointer(spec["error_threshold"]))
    negative = guard(fn, fd, "slt", "i32", create["result"], "0")
    if (null[1:] != (end if rt else miss[0][0], hit) or error[2] != fd or
            negative[1] != put or (negative[2], "ret") not in cfg["actions"]):
        raise ValueError(f"{name}: wrong branch direction")
    return dict(cfg, branches=[null, error, negative])


def extract(work, commands, options):
    enabled = options.get(SPEC["requires"]) == "y"
    if enabled != (SPEC["source"] in commands):
        raise ValueError("BPF ID source selection disagrees with Kconfig")
    if not enabled:
        return {}, None, {}
    path = kernel_extract.ll_path(work / "ir", commands[SPEC["source"]])
    graphs, guards = {}, {}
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
                guards[name] = guard_actions(fn, graphs[name])
    missing = required - graphs.keys()
    if missing:
        raise ValueError(f"missing ID helpers: {sorted(missing)}")
    fd_graph = graphs.pop(fd)
    return graphs, fd_graph, guards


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


def lean_guards(actions):
    return "[" + ", ".join(f"({b}, {json.dumps(a)})" for b, a in actions) + "]"


def check_matrix(reports):
    """Compare the full projection across SMP settings and repeated profiles."""
    evidence = {}
    for report in reports:
        mode = report["locks"]
        key = mode["preempt_rt"], mode["bpf_syscall"]
        graphs, fd = report["idr_graphs"], report["map_fd_graph"]
        guards, conflicts = report["idr_guards"], report["idr_atomic_conflicts"]
        enabled = mode["bpf_syscall"]
        if graphs.keys() != (SPEC["functions"].keys() if enabled else set()):
            raise ValueError("inconsistent ID helper coverage")
        if enabled != (fd is not None):
            raise ValueError("inconsistent map FD coverage")
        if conflicts.keys() - graphs.keys():
            raise ValueError("atomic conflict without an ID graph")
        required = set(graphs) | ({SPEC["map_fd"]["function"]} if enabled else set())
        if guards.keys() != required:
            raise ValueError("inconsistent interrupt guard coverage")
        row = graphs, fd, guards, conflicts
        if evidence.setdefault(key, row) != row:
            raise ValueError(f"ID evidence differs for RT={key[0]}, BPF syscall={key[1]}")


def prove(reports):
    check_matrix(reports)
    source = [(replay.HERE / "Idr.lean").read_text(), "open Klean.Flow LinuxIdr"]
    for i, report in enumerate(reports):
        mode = report["locks"]
        rt, smp, bpf = (json.dumps(mode[k]) for k in ("preempt_rt", "smp", "bpf_syscall"))
        graphs, fd = report["idr_graphs"], report["map_fd_graph"]
        guards, conflicts = report["idr_guards"], report["idr_atomic_conflicts"]
        # Use declaration order, independent of LLVM traversal and JSON key order.
        helpers = []
        for name in (SPEC["functions"] if graphs else ()):
            key = f"{i}_{name}"
            _, variant, _, shape = SPEC["functions"][name]
            path = f"(some {conflicts[name]})" if name in conflicts else "none"
            source.append(kernel_flow.lean_cfg(key, graphs[name]))
            helpers.append(f"⟨⟨{json.dumps(name)}, .{shape}, .{variant}⟩, cfg_{key}, "
                           f"{path}, {lean_guards(guards[name])}⟩")
        descriptor = "none"
        if fd is not None:
            source.append(kernel_flow.lean_cfg(f"{i}_map_fd", fd))
            branches = ", ".join(f"({b}, {t}, {f})" for b, t, f in fd["branches"])
            spec = SPEC["map_fd"]
            name = spec["function"]
            descriptor = (f"some ⟨{json.dumps(name)}, cfg_{i}_map_fd, [{branches}], "
                          f"{spec['miss_errno']}, {spec['error_threshold']}, "
                          f"{lean_guards(guards[name])}⟩")
        source.append(f"""
def row_{i} : Sample := ({rt}, {smp}, {bpf}, ⟨[{", ".join(helpers)}], {descriptor}⟩)

theorem extracted_{i} :
    row_{i} = ({rt}, {smp}, {bpf}, expected {rt} {bpf}) := rfl
""")
    rows = ", ".join(f"row_{i}" for i in range(len(reports)))
    equalities = ", ".join(f"extracted_{i}" for i in range(len(reports)))
    source.append(f"""
theorem extracted_matrix : Matrix [{rows}] := by
  intro rt smp bpf e
  simp only [{equalities}]
  cases rt <;> cases smp <;> cases bpf <;> simp

theorem extracted_checked {{rt smp bpf e}} (row : (rt, smp, bpf, e) ∈ [{rows}]) :
    Checked rt e := checked extracted_matrix row

theorem extracted_smp (rt bpf : Bool) :
    ∃ e, (rt, true, bpf, e) ∈ [{rows}] ∧ (rt, false, bpf, e) ∈ [{rows}] ∧ Checked rt e :=
  smp_invariant extracted_matrix rt bpf

open Lean in
#eval show CoreM Unit from do
  for c in [``extracted_matrix, ``extracted_checked, ``extracted_smp] do
    unless Klean.constantOk (← getEnv) c do throwError "AxiomGate failed on {{c}}"
""")
    source.append(profiles.theorem(reports, "fun rt _ bpf => expected rt bpf"))
    subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(source),
                   text=True, stdout=sys.stderr, cwd=replay.ROOT, check=True)
