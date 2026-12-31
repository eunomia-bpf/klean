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


# Clang prints one record per line. Keep quoted operands (including assembly
# and metadata strings) intact even when their contents look like references.
IR_TOKEN = re.compile(
    rf'(?P<quoted>{extract.QUOTED})|(?P<loop>, !llvm\.loop )?(?P<ref>[!#]\d+\b)'
    r'|;.*|,? !(?:dbg|DIAssignID|srcloc) !\d+\b'
    r'|^[ \t]*(?:#dbg_\w+|(?:tail )?call void @llvm\.dbg\.\w+)\(.*\n', re.M)


def loop_record(ref, records):
    """Match LLVM debug stripping for a self-referential loop tuple."""
    value = records.get(ref, "")
    if not value.startswith("distinct !{" + ref + ", ") or not value.endswith("}"):
        return value
    operands = extract.split_top(value[len("distinct !{"):-1])
    kept = [op for op in operands[1:] if not records.get(op.strip(), "").startswith(
        ("!DILocation(", "distinct !DILocation("))]
    # LLVM drops the attachment entirely when it contains only locations.
    return "distinct !{" + ",".join([ref, *kept]) + "}" if kept else None


def local_ir(definition, records):
    """Number reachable metadata and attribute groups in first-use order.

    The local table retains sharing and back edges (e.g. loop identities).
    Skip source locations in loop tuples without following their scopes
    into the rest of the compilation unit.
    """
    slots = {}
    pending = []
    loops = {}

    def rewrite(match):
        if match["quoted"]:
            return match[0]
        ref = match["ref"]
        if not ref:
            return ""
        if match["loop"]:
            value = loop_record(ref, records)
            if value is None:
                return ""
            if value:
                loops[ref] = value
        if ref not in slots:
            slots[ref] = ref[0] + str(len(slots))
            pending.append(ref)
        return (match["loop"] or "") + slots[ref]

    lines = IR_TOKEN.sub(rewrite, definition).splitlines()
    body = "\n".join(line.rstrip() for line in lines if line.strip())
    table = []
    # Each substitution can enqueue more records, including forward references.
    for ref in pending:
        value = loops.get(ref, records.get(ref))
        if value is None:
            table.append([ref])  # Keep unresolved IDs distinct.
        else:
            table.append(IR_TOKEN.sub(rewrite, value))
    return body, table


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
    records = dict(re.findall(r'^(?:attributes )?([!#]\d+) = (.+)$', text, re.M))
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

        # Hash the original instructions even when the SSA lowering omits operands.
        definition, used = local_ir("\n".join([fn["header"], *fn["body"]]), records)
        ir_hash = digest([target, definition, used])
        status, proof = obligation(fn)
        interface = proof[2:] if proof else None
        yield dict(name=name, local=local, ir_hash=ir_hash, calls=list(calls.items()),
                   status=status, spec_hash=digest([status, interface]), proof=proof)


def render(index, proof):
    """Only the compact CFG and held states enter the generated Lean source."""
    cfg, inv, entry, post = proof
    states = ", ".join("none" if h is None else "some " + json.dumps(h) for h in inv)
    return (flow.lean_cfg(f"f{index}", cfg) + "\n"
            f"def inv_{index} : Inv := #[{states}]\n"
            f"theorem cert_{index} : checkInvE cfg_f{index} inv_{index} "
            f"{json.dumps(entry)} {json.dumps(post)} = true := by decide +kernel\n")
