"""Specialize an acyclic constructor CFG by branch outcomes and return phis."""

import summary


def _digits(text):
    return bool(text) and all("0" <= c <= "9" for c in text)


def _integer(value):
    body = value[1:] if value.startswith("-") else value
    return _digits(body)


def _int_type(text):
    if len(text) > 1 and text[0] == "i" and text[1] != "0" and _digits(text[1:]):
        return int(text[1:])
    return None


def zero(value, facts):
    if _integer(value):
        return int(value) == 0
    return facts[value]


def branch(block, acquire, rules, guards):
    """The success edge must test the direct result before any further call."""
    calls = [i for i in block if i["op"] == "call"]
    candidate, = [i for i in calls if i["callee"] in acquire]
    cmp, term = block[-2:]
    rule = acquire[candidate["callee"]]
    if candidate is not calls[-1] or cmp["result"] != term["cond"]:
        raise ValueError("expected a direct acquisition result test")
    if rule["on"] == "valid":
        null, err = block[-4:-2]
        if (cmp["op"] != "or" or cmp["ty"] != "i1"
                or (cmp["lhs"], cmp["rhs"]) != (null["result"], err["result"])
                or any(i["op"] != "icmp" or i["ty"] != "ptr" or i["lhs"] != candidate["result"]
                       for i in (null, err))
                or null["pred"] != "eq" or null["rhs"] != "null" or err["pred"] != "ugt"):
            raise ValueError("expected a combined null and sentinel guard")
        # The operand reader strips the closing parenthesis of a constant expression.
        rhs = err["rhs"]
        if rhs.endswith(")"):
            rhs = rhs[:-1]
        fields = rhs.split(" ")
        width = _int_type(fields[1][1:]) if len(fields) == 5 and fields[0] == "inttoptr" and fields[1].startswith("(") and fields[3] == "to" and fields[4] == "ptr" else None
        if width is None or not (fields[2].startswith("-") and _digits(fields[2][1:])):
            raise ValueError("expected a constant pointer cutoff")
        lo, hi = rules["target", "conventions"]["err_ptr_range"]
        guards.add((width, lo, hi, int(fields[2])))
        return rule, False, None
    if (cmp["op"] != "icmp" or cmp["pred"] not in ("eq", "ne")
            or cmp["lhs"] != candidate["result"]):
        raise ValueError("expected a direct acquisition result test")
    if rule["on"] == "nonnull":
        if cmp["ty"] != "ptr" or cmp["rhs"] != "null":
            raise ValueError("expected a null comparison")
    elif rule["on"] == "zero":
        if _int_type(cmp["ty"]) is None or cmp["rhs"] != "0":
            raise ValueError("expected a zero comparison")
    else:
        raise ValueError("unsupported acquisition condition")
    return rule, (cmp["pred"] == "eq") == (rule["on"] == "zero"), candidate["result"]


def project(fn, config, rules, teardown):
    """Split merges by predecessor and zero facts. Transfer ownership only on
    a zero return. All other exits must release everything locally."""
    acquire = config["acquire"]
    if not isinstance(acquire, dict) or not acquire:
        raise ValueError("expected conditional acquisitions")
    live, post = rules["functions", teardown]
    if not live or post or len(set(live)) != len(live):
        raise ValueError("expected distinct transferred resources and empty teardown exit")
    for name, rule in acquire.items():
        if (set(rule) != {"resource", "on"} or rule["resource"] not in live
                or ("calls", name) in rules):
            raise ValueError(f"invalid conditional binding for {name}")
    blocks = dict(fn["blocks"])
    indices = {label: i for i, label in enumerate(blocks)}
    # Reject reachable cycles before the path-specializing worklist runs:
    # it has no visited set, so a loop would grow without bound.
    state = {}
    def visit(label):
        state[label] = 1
        term = blocks[label][-1]
        targets = [term[k] for k in ("target", "t", "f", "default") if k in term]
        targets.extend(dst for _, dst in term.get("cases", []))
        for target in targets:
            dest = target.lstrip("%")
            if dest not in blocks:
                continue
            if state.get(dest) == 1:
                raise ValueError("cyclic initialization CFG")
            if state.get(dest, 0) == 0:
                visit(dest)
        state[label] = 2
    visit(next(iter(blocks)))
    actions, contract = summary.project(fn, rules, set())
    if contract is not None or summary.obligation(fn, (actions, [[], []]))[0] == "unsupported":
        raise ValueError("unsupported initialization CFG")
    if any("site" in ins or ins.get("indirect") for block in blocks.values() for ins in block):
        raise ValueError("expected direct initialization calls")
    graph = dict(n=0, entry=0, actions=[], edges=[])
    outcomes = dict(success=0, failure=0)
    seen = set()
    guards = set()
    pending = [(None, None, next(iter(blocks)), {}, [])]
    while pending:
        parent, pred, label, facts, effects = pending.pop()
        idx = graph["n"]
        graph["n"] += 1
        if parent is not None:
            graph["edges"].append((parent, idx))
        block = blocks[label]
        term = block[-1]
        effects.extend(a for b, a in actions if b == indices[label] and a != "ret")
        resources = []
        for ins in block:
            if ins["op"] == "phi":
                value, = [v for v, src in ins["incoming"] if src == pred]
                facts[ins["result"]] = zero(value, facts)
            if ins["op"] == "call" and ins["callee"] in acquire:
                if term["op"] != "cbr":
                    raise ValueError("untested acquisition result")
                seen.add(ins["callee"])
                resources.append(summary.expand_resource(
                    acquire[ins["callee"]]["resource"], ins))
        origin = fn["entry_slot"] if label == "entry" else "%" + label
        if term["op"] == "cbr":
            rule, success_on_true, result = branch(block, acquire, rules, guards)
            resource, = resources
            for arm in ("t", "f"):
                taken = success_on_true == (arm == "t")
                edge = ["acq:" + resource] if taken else []
                updated = dict(facts)
                if rule["on"] == "zero":
                    updated[result] = taken
                pending.append((idx, origin, term[arm].lstrip("%"), updated, edge))
        elif term["op"] == "br":
            pending.append((idx, origin, term["target"].lstrip("%"), facts, []))
        elif term["op"] == "ret":
            if zero(term["v"], facts):
                outcomes["success"] += 1
                effects.extend("rel:" + resource for resource in live)
            else:
                outcomes["failure"] += 1
            effects.append("ret")
        else:
            raise ValueError("unsupported initialization transfer")
        graph["actions"].extend((idx, a) for a in effects)
    if not outcomes["success"] or seen != acquire.keys():
        raise ValueError("missing successful initialization or conditional acquisition")
    graph["edges"].sort()
    status, solution = summary.invariant(graph, [[], []])
    if status != "candidate":
        raise ValueError(f"{fn['name']}: Flow {status}")
    return [graph, *solution], outcomes, sorted(guards)
