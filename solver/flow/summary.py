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


IDENTITY = re.compile(r"\{(arg:([0-9]+)|ret)\}")


def expand_resource(name, ins):
    """Instantiate an object-aware resource identity from a direct call site.

    `{arg:N}` is the printed zero-based operand and `{ret}` is the call's
    result name. Literal strings without placeholders are unchanged.
    """
    def token(match):
        key, index = match.group(1), match.group(2)
        if key == "ret":
            value = ins.get("result")
        else:
            args = ins.get("args", [])
            value = args[int(index)] if int(index) < len(args) else None
        if not value:
            raise ValueError(f"unresolved resource identity {match.group(0)}")
        return value
    return IDENTITY.sub(token, name)


def load_pack(path):
    """Compile a TOML pack to ordered actions and explicit local contracts."""
    def kinds(values, templates=False):
        if not isinstance(values, list) or any(
                not isinstance(k, str) or not k or not k.isascii() or not k.isprintable()
                for k in values):
            raise ValueError("expected an array of nonempty printable ASCII resource names")
        if not templates and any(IDENTITY.search(k) for k in values):
            raise ValueError("resource identity placeholders require a calls rule")
        if templates and any(set(IDENTITY.sub("", k)) & {"{", "}"} for k in values):
            raise ValueError("malformed resource identity placeholder")
        return values

    rules = {}
    data = read_pack(path)
    target = data.pop("target", None)
    bindings = extract.asm_global_rules(data.pop("asm_globals")) if "asm_globals" in data else {}
    flag_masks = data.pop("flag_masks", {})
    if not isinstance(flag_masks, dict):
        raise ValueError("expected a [flag_masks] table of global names to bit masks")
    for name, mask in flag_masks.items():
        if ("asm_globals", name) not in bindings:
            raise ValueError(f"flag mask for unbound global: {name}")
        if not isinstance(mask, int) or isinstance(mask, bool) or mask < 0:
            raise ValueError(f"invalid flag mask for {name}: {mask!r}")
        rules[("flag_masks", name)] = mask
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
            if rule.keys() - {"requires", "forbid_while", "acquire", "release", "cond_acquire"}:
                raise ValueError(f"invalid action for {section}.{name}")
            actions = []
            templated = section == "calls"
            for key, prefix in (("requires", "req:"), ("forbid_while", "ban:"),
                                ("release", "rel:"), ("acquire", "acq:")):
                if key in rule:
                    values = rule[key] if key in ("requires", "forbid_while") else [rule[key]]
                    actions.extend(prefix + k for k in kinds(values, templated))
            if "cond_acquire" in rule:
                cond = rule["cond_acquire"]
                if (section != "calls" or "acquire" in rule or not isinstance(cond, dict)
                        or cond.keys() != {"on", "resource"}
                        or cond["on"] not in ("zero", "nonzero", "nonnull", "not_is_err")):
                    raise ValueError(f"invalid cond_acquire for {section}.{name}")
                if cond["on"] == "not_is_err" and "err_ptr_range" not in (target or {}):
                    raise ValueError("not_is_err requires target.err_ptr_range")
                kinds([cond["resource"]], section == "calls")
                actions.append(dict(cond))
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


def success_arm(block, index, on, target, widths):
    """Follow a direct SSA test without moving its effect across another call."""
    result, branch = block[index]["result"], block[-1]
    if not result or branch["op"] != "cbr" or branch["t"] == branch["f"]:
        return None
    cmp = None
    for pos in range(index + 1, len(block) - 1):
        ins = block[pos]
        if ins["op"] in ("call", "invoke", "callbr", "call_asm", "extram"):
            return None
        if ins["op"] == "icmp" and ins["result"] == branch["cond"]:
            cmp = ins
    if branch["cond"] == result and on in ("zero", "nonzero"):
        return "t" if on == "nonzero" else "f"
    if cmp is None:
        return None
    pred, ty = cmp["pred"], cmp["ty"]
    if cmp["lhs"] == result:
        constant = cmp["rhs"]
    elif cmp["rhs"] == result:
        constant = cmp["lhs"]
        pred = {"ult": "ugt", "ule": "uge", "ugt": "ult", "uge": "ule"}.get(pred, pred)
    else:
        return None
    if on in ("zero", "nonzero"):
        if not re.fullmatch(r"i[1-9]\d*", ty) or pred not in ("eq", "ne"):
            return None
        if constant != "0" and not (ty == "i1" and constant == "false"):
            return None
        return "t" if (on == "zero") == (pred == "eq") else "f"
    ptr = re.fullmatch(r"ptr(?: addrspace\((\d+)\))?", ty)
    if not ptr:
        return None
    if on == "nonnull" and constant == "null" and pred in ("eq", "ne"):
        return "t" if pred == "ne" else "f"
    if on != "not_is_err":
        return None

    # Compare the entire unsigned interval, including endpoints. A different
    # threshold or integer width cannot justify the declared success edge.
    space = int(ptr[1] or 0)
    width = widths.get(space, widths.get(0))
    if not width:
        return None
    literal = re.fullmatch(rf"inttoptr \(i{width} (-?\d+) to {re.escape(ty)}\)", constant)
    if not literal:
        return None
    modulus = 1 << width
    lo, hi = target["err_ptr_range"]
    if not -(modulus // 2) <= lo <= hi < modulus or lo < 0 <= hi:
        return None
    lo, hi = lo % modulus, hi % modulus
    n = int(literal[1]) % modulus
    intervals = {"ult": (0, n - 1), "ule": (0, n), "ugt": (n + 1, modulus - 1),
                 "uge": (n, modulus - 1), "eq": (n, n)}
    inverse = {"ult": "uge", "ule": "ugt", "ugt": "ule", "uge": "ult", "ne": "eq"}
    if intervals.get(pred) == (lo, hi):
        return "f"
    if intervals.get(inverse.get(pred)) == (lo, hi):
        return "t"
    return None


def project(fn, rules, selectors):
    """Include selectors for misses, even after an unresolved conditional call."""
    actions = []
    target = rules.get(("target", "conventions"), {})
    for b, (_, block) in enumerate(fn["blocks"]):
        for i, ins in enumerate(block):
            if "site" in ins:
                key = extract.asm_selector(ins["site"])
            elif ins["op"] in ("call", "callbr", "invoke") and not ins["indirect"]:
                key = ("calls", ins["callee"])
            else:
                if ins["op"] == "ret":
                    actions.append((b, "ret"))
                continue
            selectors.add(key)
            for effect in lookup(key, rules) or ():
                if isinstance(effect, str):
                    prefix, _, body = effect.partition(":")
                    try:
                        expanded = expand_resource(body, ins)
                    except ValueError as err:
                        raise ValueError(f"{fn['name']}: {err}") from err
                    actions.append((b, f"{prefix}:{expanded}"))
                    continue
                arm = success_arm(block, i, effect["on"], target, fn.get("pointer_widths", {}))
                resource = expand_resource(effect["resource"], ins)
                actions.append((b, dict(arm=arm, callee=ins["callee"],
                                        on=effect["on"], resource=resource)))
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


def lower_actions(fn, cfg, actions):
    """Split only the successful edge. Other predecessors retain their state."""
    cfg["actions"] = []
    edge_actions = []
    indices = None
    for src, action in actions:
        if isinstance(action, str):
            cfg["actions"].append((src, action))
            continue
        if action["arm"] is None:
            return False
        if indices is None:
            indices = {label: i for i, (label, _) in enumerate(fn["blocks"])}
            edges = set(cfg["edges"])
        dst = indices[fn["blocks"][src][1][-1][action["arm"]][1:]]
        mid = cfg["n"]
        cfg["n"] += 1
        edges.remove((src, dst))
        edges.update(((src, mid), (mid, dst)))
        edge_actions.append((mid, "acq:" + action["resource"]))
    if indices is not None:
        cfg["edges"] = sorted(edges)
        # FlowScan consumes actions in ascending source order.
        cfg["actions"].extend(edge_actions)
    return True


def contract_origin(status, proof, contract=None):
    """ADR-008 provenance for a local interface.

    `proved` means this definition's own checked CFG certificate discharged
    exactly the declared interface. `assumed` covers every unchecked
    callee contract: declarations without a local certificate, failed or
    unsupported obligations, and undeclared implicit interfaces.
    """
    if status != "candidate" or proof is None or contract is None:
        return "assumed"
    if proof[2:] != contract:
        return "assumed"
    return "proved"


def obligation(fn, projection=None):
    cfg = flow.cfg_of_fn(fn)
    actions, contract = projection if projection is not None else (cfg["actions"], None)
    if contract is None and not any(action != "ret" for _, action in actions):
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
    if not lower_actions(fn, cfg, actions):
        return "unsupported-condition", None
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
        unresolved = None
        try:
            projection = project(fn, rules or {}, selectors)
        except ValueError as err:
            unresolved = str(err)
            projection = ([], rules.get(("functions", name)))
        status, proof = obligation(fn, projection)
        if unresolved is not None:
            status, proof = "unresolved-identity", None
        interface = proof[2:] if proof else None
        contract = projection[1]
        origin = contract_origin(status, proof, contract)
        # Callee contracts never become proved from local caller checks:
        # only a definition's own discharged interface carries `proved`.
        row = dict(name=name, local=local, ir_hash=ir_hash, calls=list(calls.items()),
                   target=conventions, status=status, contract_origin=origin,
                   spec_hash=digest([status, interface, origin]), proof=proof)
        projected = proof[0]["actions"] if proof else projection[0]
        row["flow_actions"] = [(b, a) for b, a in projected if isinstance(a, str) and a != "ret"]
        if fn["btf_decl_tags"]:
            row["btf_decl_tags"] = fn["btf_decl_tags"]
        conditional = [dict(block=b, **action) for b, action in projection[0] if isinstance(action, dict)]
        if conditional:
            row["conditional_edges"] = conditional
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
