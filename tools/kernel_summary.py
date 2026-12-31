"""Per-function summaries for kernel_cache.py over Clang's textual LLVM IR.

A candidate describes a local Klean.Flow obligation. Its entry and exit are
inferred interfaces, never evidence that a callee satisfies its interface.
Calls through pointers and assembly remain outside the direct call graph.
"""
from collections import Counter
import hashlib
import json
import re

import kernel_extract as extract
import kernel_flow as flow


def digest(value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def invariant(cfg):
    """Solve checkInvE's equality constraints once per reachable block."""
    acquired = {a[4:] for _, a in cfg["actions"] if a.startswith("acq:")}
    released = {a[4:] for _, a in cfg["actions"] if a.startswith("rel:")}
    entry = sorted(released - acquired)
    successors = [[] for _ in range(cfg["n"])]
    actions = [[] for _ in successors]
    for src, dst in cfg["edges"]:
        successors[src].append(dst)
    for block, action in cfg["actions"]:
        actions[block].append(action)
    inv = [None] * cfg["n"]
    pending = [cfg["entry"]]
    inv[cfg["entry"]] = entry
    post = None
    while pending:
        block = pending.pop()
        held = inv[block]
        for action in actions[block]:
            if action.startswith("acq:"):
                held = [action[4:]] + held
            elif action.startswith("rel:"):
                if action[4:] not in held:
                    return "release-unheld", None
                held = [k for k in held if k != action[4:]]
            elif action == "sleep" and ("spinlock" in held or "rcu" in held):
                return "sleep-in-atomic", None
            elif action == "ret":
                if any(k in released and k not in entry for k in held):
                    return "leak", None
                if post is not None and post != held:
                    return "exit-conflict", None
                post = held
        for dst in successors[block]:
            if inv[dst] is None:
                inv[dst] = held
                pending.append(dst)
            elif inv[dst] != held:
                return "state-conflict", None
    return "candidate", [inv, entry, post or []]


def obligation(fn):
    cfg = flow.cfg_of_fn(fn)
    if not any(action != "ret" for _, action in cfg["actions"]):
        return "inactive", None
    # The existing lowering omits unsupported transfers and missing labels.
    # Refuse a certificate if this would drop any part of the control flow.
    labels = {label for label, _ in fn["blocks"]}
    if len(labels) != cfg["n"]:
        return "unsupported", None
    for _, block in fn["blocks"]:
        if not block or any(i["op"] in ("extram", "invoke") for i in block):
            return "unsupported", None
        term = block[-1]
        op = term["op"]
        if op not in ("br", "cbr", "switch", "callbr", "ret", "unreachable"):
            return "unsupported", None
        if op == "callbr" and "site" not in term:
            return "unsupported", None
        targets = [term[k] for k in ("target", "t", "f", "default") if k in term]
        targets.extend(term.get("other", []))
        targets.extend(dst for _, dst in term.get("cases", []))
        if any(t.lstrip("%") not in labels for t in targets):
            return "unsupported", None
    status, solution = invariant(cfg)
    return status, [cfg, *solution] if solution else None


def summarize(text):
    """Keep only direct call counts and small Flow inputs after each function."""
    target = re.findall(r'^target (?:triple|datalayout) = .+$', text, re.M)
    attrs = dict(re.findall(r'^attributes #(\d+) = (.+)$', text, re.M))
    for fn in extract.iter_functions(text):
        name = fn["name"]
        if not name:
            raise ValueError("unrecognized definition: " + fn["header"])
        local = bool(re.match(r"define\s+(?:internal|private)\s", fn["header"]))
        calls = Counter()
        for _, block in fn["blocks"]:
            for ins in block:
                if ins["op"] in ("call", "callbr", "invoke") and "site" not in ins:
                    calls[None if ins["indirect"] else ins["callee"]] += 1

        # canon_fn is a coverage fingerprint and loses some operands. Include
        # the full definition, even when the SSA lowering ignores an operation.
        definition = "\n".join([fn["header"], *fn["body"]])
        used = {k: attrs.get(k) for k in re.findall(r"#(\d+)", definition)}
        ir_hash = digest([target, definition, used])
        status, proof = obligation(fn)
        interface = proof[2:] if proof else None
        yield dict(name=name, local=local, ir_hash=ir_hash, calls=list(calls.items()),
                   status=status, spec_hash=digest([status, interface]), proof=proof)


def state_function(inv):
    """Encode runs of equal block states as a balanced decision tree."""
    starts = [i for i, held in enumerate(inv) if not i or held != inv[i - 1]]

    def tree(lo, hi):
        if hi - lo == 1:
            held = inv[starts[lo]]
            return "none" if held is None else "some " + json.dumps(held)
        mid = (lo + hi) // 2
        return f"(if b < {starts[mid]} then {tree(lo, mid)} else {tree(mid, hi)})"

    if not starts:
        return "fun _ => none"
    if len(starts) == 1:
        return "fun _ => " + tree(0, 1)
    return "fun b => " + tree(0, len(starts))


def render_scan(index, proof):
    """Keep the original CFG and prove checkInvE by sequential replay."""
    cfg, inv, entry, post = proof
    if len(inv) != cfg["n"]:
        raise ValueError("expected one invariant state per block")
    # Extensions may have stronger obligations than checkInvE. Leave them
    # to the general renderer, even when the base checker treats them as neutral.
    if any(a not in ("ret", "sleep") and not a.startswith(("acq:", "rel:"))
           for _, a in cfg["actions"]):
        return render(index, proof)
    return (flow.lean_cfg(f"f{index}", cfg) + "\n"
            f"def state_{index} : EnvSpec.FlowScan.State := {state_function(inv)}\n"
            f"def inv_{index} : Inv := EnvSpec.FlowScan.table cfg_f{index}.n state_{index}\n"
            f"theorem cert_{index} : checkInvE cfg_f{index} inv_{index} "
            f"{json.dumps(entry)} {json.dumps(post)} = true := by\n"
            "  apply EnvSpec.FlowScan.sound\n  decide +kernel\n")


def render(index, proof):
    """Only the compact CFG and held states enter the generated Lean source."""
    cfg, inv, entry, post = proof
    states = ", ".join("none" if h is None else "some " + json.dumps(h) for h in inv)
    return (flow.lean_cfg(f"f{index}", cfg) + "\n"
            f"def inv_{index} : Inv := #[{states}]\n"
            f"theorem cert_{index} : checkInvE cfg_f{index} inv_{index} "
            f"{json.dumps(entry)} {json.dumps(post)} = true := by decide +kernel\n")
