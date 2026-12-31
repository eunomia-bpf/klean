import sys
"""Per-function summaries for the certificate cache over Clang's textual LLVM IR.

A candidate describes a local Klean.Flow obligation. Its entry and exit are
local interfaces, never evidence that a callee satisfies its interface.
Calls through pointers and assembly remain outside the direct call graph.
"""
from collections import Counter
import hashlib
import json
import re

from pathlib import Path as _P
_ROOT = _P(__file__).resolve().parents[2]
if str(_ROOT / "extractor" / "llvm") not in sys.path: sys.path.insert(0, str(_ROOT / "extractor" / "llvm"))
if str(_ROOT / "solver" / "flow") not in sys.path: sys.path.insert(0, str(_ROOT / "solver" / "flow"))
import extract
from pack import read_pack
import solve as flow


# Clang prints one record per line. Keep quoted operands (including assembly
# and metadata strings) intact even when their contents look like references.
IR_TOKEN = re.compile(
    rf'(?P<quoted>{extract.QUOTED})|(?P<local>%{extract.SYMBOL})'
    r'|(?P<loop>, !llvm\.loop )?(?P<ref>[!#]\d+\b)'
    r'|;.*|,? !(?:dbg|DIAssignID|srcloc) !\d+\b'
    r'|^[ \t]*(?:#dbg_\w+|(?:tail )?call void @llvm\.dbg\.\w+)\(.*\n', re.M)
TYPE_DEF = re.compile(rf'^(%{extract.SYMBOL})[ \t]*=[ \t]*type[ \t]+(.+)$', re.M)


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
    """Collect reachable types, metadata and attribute groups in first-use order.

    The local table retains sharing and back edges (e.g. loop identities).
    Preserve type names, since LLVM uses the same spelling for SSA values.
    A value matching a type conservatively adds a dependency on its layout.
    Skip source locations in loop tuples without following their scopes
    into the rest of the compilation unit.
    """
    slots = {}
    pending = []
    loops = {}

    def rewrite(match):
        if match["quoted"]:
            return match[0]
        if name := match["local"]:
            if name in records and name not in slots:
                slots[name] = name
                pending.append(name)
            return name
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
        elif ref.startswith("%"):
            table.append([ref, IR_TOKEN.sub(rewrite, value).rstrip()])
        else:
            table.append(IR_TOKEN.sub(rewrite, value))
    return body, table


def digest(value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def load_pack(path):
    """Compile a TOML pack to ordered actions and explicit local contracts."""
    def kinds(values):
        if not isinstance(values, list) or any(
                not isinstance(k, str) or not k or not k.isascii() or not k.isprintable()
                for k in values):
            raise ValueError("expected an array of nonempty printable ASCII resource names")
        return values

    rules = {}
    data = read_pack(path)
    target = data.pop("target", None)
    bindings = extract.asm_global_rules(data.pop("asm_globals")) if "asm_globals" in data else {}
    for section, table in data.items():
        if section not in ("calls", "asm", "functions") or not isinstance(table, dict):
            raise ValueError(f"invalid Flow section: {section}")
        for name, rule in table.items():
            if not name or not isinstance(rule, dict) or not rule:
                raise ValueError(f"expected a nonempty rule for {section}.{name}")
            if section == "functions":
                if rule.keys() - {"entry", "exit"}:
                    raise ValueError(f"invalid contract for {name}")
                rules[section, name] = [kinds(rule.get(k, [])) for k in ("entry", "exit")]
                continue
            if rule.keys() - {"requires", "forbid_while", "acquire", "release"}:
                raise ValueError(f"invalid action for {section}.{name}")
            actions = []
            for key, prefix in (("requires", "req:"), ("forbid_while", "ban:"),
                                ("release", "rel:"), ("acquire", "acq:")):
                if key in rule:
                    values = rule[key] if key in ("requires", "forbid_while") else [rule[key]]
                    actions.extend(prefix + k for k in kinds(values))
            if not actions:
                raise ValueError(f"empty action for {section}.{name}")
            rules[section, name] = actions
    if not rules and target is None:
        raise ValueError("empty Flow pack")
    if target is not None:
        rules["target", "conventions"] = target
    return {**rules, **bindings}


def lookup(selector, rules):
    """Use the same effective rule for a cold projection and a cached unit."""
    if selector[0] == "asm_globals":
        selector = ("asm", extract.selected_kind(selector, rules))
    return rules.get(selector)


def project(fn, rules, selectors):
    """Record misses too, so adding a previously absent rule invalidates its users."""
    actions = []
    for b, (_, block) in enumerate(fn["blocks"]):
        for ins in block:
            if "site" in ins:
                key = extract.asm_selector(ins["site"])
            elif ins["op"] in ("call", "callbr", "invoke") and not ins["indirect"]:
                key = ("calls", ins["callee"])
            else:
                if ins["op"] == "ret":
                    actions.append((b, "ret"))
                continue
            selectors.add(key)
            actions.extend((b, a) for a in lookup(key, rules) or ())
    key = ("functions", fn["name"])
    selectors.add(key)
    return actions, rules.get(key)


def invariant(cfg, contract=None):
    """Solve checkInvE's equality constraints once per reachable block."""
    acquired = {a[4:] for _, a in cfg["actions"] if a.startswith("acq:")}
    released = {a[4:] for _, a in cfg["actions"] if a.startswith("rel:")}
    entry = sorted(released - acquired) if contract is None else contract[0]
    successors = [[] for _ in range(cfg["n"])]
    actions = [[] for _ in successors]
    for src, dst in cfg["edges"]:
        successors[src].append(dst)
    for block, action in cfg["actions"]:
        actions[block].append(action)
    inv = [None] * cfg["n"]
    pending = [cfg["entry"]]
    inv[cfg["entry"]] = entry
    post = None if contract is None else contract[1]
    while pending:
        block = pending.pop()
        held = inv[block]
        for action in actions[block]:
            if action.startswith("acq:"):
                held = [action[4:]] + held
            elif action.startswith("rel:"):
                if action[4:] not in held:
                    return "release-unheld", None
                held = held.copy()
                held.remove(action[4:])
            elif action.startswith("req:") and action[4:] not in held:
                return "missing-required", None
            elif action.startswith("ban:") and action[4:] in held:
                return "forbidden-held", None
            elif action == "ret":
                if contract is None and any(k in released and k not in entry for k in held):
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


def obligation(fn, projection=None):
    cfg = flow.cfg_of_fn(fn)
    contract = None
    if projection is not None:
        cfg["actions"], contract = projection
    if contract is None and not any(action != "ret" for _, action in cfg["actions"]):
        return "inactive", None
    # The existing lowering omits unsupported transfers and missing labels.
    # Refuse a certificate if this would drop any part of the control flow.
    labels = {label for label, _ in fn["blocks"]}
    if not labels or len(labels) != cfg["n"]:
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
    if projection is not None and contract is None:
        contract = [[], []]
    status, solution = invariant(cfg, contract)
    return status, [cfg, *solution] if solution else None


def summarize(text, rules=None, selectors=None):
    """Keep only direct call counts and small Flow inputs after each function."""
    if selectors is None:
        selectors = set()
    conventions = rules.get(("target", "conventions"), {}) if rules else {}
    target = re.findall(r'^target (?:triple|datalayout) = .+$', text, re.M)
    records = dict(re.findall(r'^(?:attributes )?([!#]\d+) = (.+)$', text, re.M))
    records.update(TYPE_DEF.findall(text))
    for fn in extract.iter_functions(text):
        name = fn["name"]
        if not name:
            raise ValueError("unrecognized definition: " + fn["header"])
        local = bool(re.match(r"define\s+(?:internal|private)\s", fn["header"]))
        calls = Counter()
        for _, block in fn["blocks"]:
            for ins in block:
                if ins["op"] in ("call", "callbr", "invoke") and "site" not in ins:
                    operand = ins["operand"] if ins["indirect"] else None
                    calls[ins["callee"], operand, ins.get("callees")] += 1

        # Hash the original instructions even when the SSA lowering omits operands.
        definition, used = local_ir("\n".join([fn["header"], *fn["body"]]), records)
        ir_hash = digest([target, definition, used, conventions])
        projection = project(fn, rules or {}, selectors)
        status, proof = obligation(fn, projection)
        interface = proof[2:] if proof else None
        row = dict(name=name, local=local, ir_hash=ir_hash, calls=list(calls.items()),
                   target=conventions, status=status, spec_hash=digest([status, interface]), proof=proof)
        row["flow_actions"] = [(b, a) for b, a in projection[0] if a != "ret"]
        yield row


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


def has_guards(cfg):
    return any(a.startswith(("req:", "ban:")) for _, a in cfg["actions"])


def render_scan(index, proof):
    """Keep the original CFG and certificate statement during sequential replay."""
    cfg, inv, entry, post = proof
    if len(inv) != cfg["n"]:
        raise ValueError("expected one invariant state per block")
    # Leave unrecognized extensions to the general renderer.
    if any(a != "ret" and not a.startswith(("acq:", "rel:", "req:", "ban:"))
           for _, a in cfg["actions"]):
        return render(index, proof)
    if has_guards(cfg):
        check, theorem = "EnvSpec.Flow.check", "guarded_sound"
    else:
        check, theorem = "checkInvE", "sound"
    return (flow.lean_cfg(f"f{index}", cfg) + "\n"
            f"def state_{index} : EnvSpec.FlowScan.State := {state_function(inv)}\n"
            f"def inv_{index} : Inv := EnvSpec.FlowScan.table cfg_f{index}.n state_{index}\n"
            f"theorem cert_{index} : {check} cfg_f{index} inv_{index} "
            f"{json.dumps(entry)} {json.dumps(post)} = true := by\n"
            f"  apply EnvSpec.FlowScan.{theorem}\n  decide +kernel\n")


def render(index, proof):
    """Only the compact CFG and held states enter the generated Lean source."""
    cfg, inv, entry, post = proof
    check = "EnvSpec.Flow.check" if has_guards(cfg) else "checkInvE"
    states = ", ".join("none" if h is None else "some " + json.dumps(h) for h in inv)
    return (flow.lean_cfg(f"f{index}", cfg) + "\n"
            f"def inv_{index} : Inv := #[{states}]\n"
            f"theorem cert_{index} : {check} cfg_f{index} inv_{index} "
            f"{json.dumps(entry)} {json.dumps(post)} = true := by decide +kernel\n")
