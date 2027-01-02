"""Propose closed incoming callback sets for the symbolic SCC replay.

Direct callers supply local or hidden definitions. Extending this to DSO
definitions requires an explicit closed snapshot. Machine steps, guards and
the completeness of the projection remain binding obligations.
"""
from collections import Counter, defaultdict

from summary import extract
from barrier import is_barrier
from indirect_targets import CallbackTarget, Targets, callback_arms, installations


def _digits(text):
    return bool(text) and all("0" <= c <= "9" for c in text)


def _symbol(text, pos):
    """Parse one LLVM symbol at pos: a quoted name or a bare name."""
    if pos >= len(text):
        return None
    if text[pos] == '"':
        out, i = [], pos + 1
        while i < len(text):
            if text[i] == "\\" and i + 1 < len(text):
                out.append(text[i:i + 2])
                i += 2
            elif text[i] == '"':
                return "".join(out), i + 1
            else:
                out.append(text[i])
                i += 1
        return None
    i = pos
    while i < len(text) and (text[i].isalnum() or text[i] in "_.$-"):
        i += 1
    return (text[pos:i], i) if i > pos else None


def _is_symbol(text):
    if not text or text[0] not in "%@":
        return False
    parsed = _symbol(text, 1)
    return parsed is not None and parsed[1] == len(text)


def _is_global(text):
    return bool(text) and text[0] == "@" and _is_symbol(text)


def _memory_type(text):
    """Return `ptr` or the width of `i<N>`; None for other types."""
    if text == "ptr":
        return "ptr"
    if len(text) > 1 and text[0] == "i" and text[1] != "0" and _digits(text[1:]):
        return text
    return None


def _local_at(text, pos):
    """Parse `%SYMBOL` at pos; return (name, end) or None."""
    if text[pos:pos + 1] != "%":
        return None
    parsed = _symbol(text, pos + 1)
    return ("%" + text[pos + 1:parsed[1]], parsed[1]) if parsed else None


def _load_match(raw):
    """Parse `load <ty>, ptr <local>[, ...]`; return (type, local) or None."""
    if not raw.startswith("load "):
        return None
    rest = raw[len("load "):]
    ty, sep, tail = rest.partition(", ptr ")
    if not sep or _memory_type(ty) is None:
        return None
    parsed = _local_at(tail, 0)
    if not parsed or (tail[parsed[1]:] and not tail[parsed[1]].startswith(",")):
        return None
    return ty, parsed[0]


def _store_match(raw):
    """Parse `store <ty> <value>, ptr <local>[, ...]`; return (type, value, local) or None."""
    if not raw.startswith("store "):
        return None
    rest = raw[len("store "):]
    ty, sep, tail = rest.partition(" ")
    if not sep or _memory_type(ty) is None:
        return None
    value, sep, local = tail.partition(", ptr ")
    if not sep or not value:
        return None
    parsed = _local_at(local, 0)
    if not parsed or (local[parsed[1]:] and not local[parsed[1]].startswith(",")):
        return None
    return ty, value, parsed[0]


def _locals_in_line(line):
    """All `%SYMBOL` spellings occurring in a line."""
    found, pos = [], 0
    while pos < len(line):
        if line[pos] == "%":
            parsed = _local_at(line, pos)
            if parsed:
                found.append(parsed[0])
                pos = parsed[1]
                continue
        pos += 1
    return found


def _global_refs(line, names):
    """`@SYMBOL` spellings in a line whose identity is in names."""
    found, pos = [], 0
    while pos < len(line):
        if line[pos] == "@":
            parsed = _symbol(line, pos + 1)
            if parsed:
                if parsed[0] in names:
                    found.append(parsed[0])
                pos = parsed[1]
                continue
        pos += 1
    return found


def aliases(fn, layout, base):
    """Count every textual use, including unsupported instructions. Only
    consume constant address computations and explicitly recognized uses."""
    counts = Counter(v for line in fn["body"] if not line.strip().startswith(("#", ";"))
                     for v in _locals_in_line(line))
    offsets = {base: 0}
    for _, _, ins in extract.instructions(fn):
        if ins["op"] == "gep" and ins["base"] in offsets and not ins.get("addrspace"):
            delta = layout.fixed_gep(ins["elem"], ins["steps"])
            if delta is not None and ins["result"] and offsets[ins["base"]] + delta < 2**63:
                counts[ins["base"]] -= 1
                counts[ins["result"]] -= 1
                offsets[ins["result"]] = offsets[ins["base"]] + delta
    return offsets, counts


def dominates(fn, store, call):
    """Reject any entry path to the call bypassing the initializing store."""
    import forward

    blocks = dict(fn["blocks"])
    if not blocks or len(blocks) != len(fn["blocks"]):
        return False
    todo, seen = [fn["blocks"][0][0]], set()
    while todo:
        label = todo.pop()
        if label in seen:
            continue
        seen.add(label)
        if label == call[0]:
            if label != store[0] or call[1] <= store[1]:
                return False
        if label == store[0]:
            continue
        block = blocks.get(label)
        if not block or block[-1]["op"] not in forward.TERMS:
            return False
        todo.extend(forward.edges(block[-1]))
    return True


def stack_field(fn, layout, base, offset, call):
    """A single entry allocation, one initializing store and no publication.
    A nested call without the pointer can still modify shared objects."""
    if not layout.available or layout.pointers[0][0] != 64 or 0 in layout.non_integral or offset < 0:
        return None
    blocks = dict(fn["blocks"])
    entry, body = fn["blocks"][0]
    alloc = next((i for i in body if i["result"] == base and i["op"] == "alloca"), None)
    if not alloc:
        return None
    parts = extract.split_top(alloc["raw"].removeprefix("alloca "))
    if not parts or any(not (x.strip().startswith("align ") and _digits(x.strip()[6:]))
                       for x in parts[1:]):
        return None
    shape = layout.layout(parts[0])
    if not shape or not (offset + 8 <= shape["size_bits"] // 8 < 2**63):
        return None
    offsets, counts = aliases(fn, layout, base)
    counts[base] -= 1  # definition
    counts[base] -= 1  # borrow at this call
    init, writes = None, []
    for block, i, ins in extract.instructions(fn):
        op = ins["op"]
        if "site" in ins and not is_barrier(ins):
            return None
        if op == "call" and base in ins["args"]:
            callee = ins.get("callee")
            if (callee in ("llvm.lifetime.start.p0", "llvm.memset.p0.i64") and
                    block == entry and init is None):
                counts[base] -= 1
            if (callee == "llvm.lifetime.end.p0" and blocks[block][-1]["op"] == "ret"
                    and (block != call[0] or i > call[1])):
                counts[base] -= 1
        if op == "load" and (parsed := _load_match(ins["raw"])) and parsed[1] in offsets:
            counts[parsed[1]] -= 1
        if op != "store" or not (parsed := _store_match(ins["raw"])) or parsed[2] not in offsets:
            continue
        counts[parsed[2]] -= 1
        start = offsets[parsed[2]]
        width = 8 if parsed[0] == "ptr" else (int(parsed[0][1:]) + 7) // 8
        if start + width > shape["size_bits"] // 8:
            return None
        if start + width <= offset or offset + 8 <= start:
            writes.append((start, width))
        elif (init is None and start == offset and parsed[0] == "ptr"
              and _is_symbol(parsed[1])):
            init = (block, i), parsed[1]
        else:
            return None
    if not init or any(counts[v] for v in offsets) or not dominates(fn, init[0], call):
        return None
    return init[1], dict(allocation=base, extent=shape["size_bits"] // 8, offset=offset,
                         store=init[0], writes=sorted(set(writes)))


def borrow(row, fn, layout, operand):
    """Recognize a stable field across self calls. Record all callbacks that
    take the record itself: *each* must be bound to non-capturing readers."""
    sites = {(s["block"], s["index"]): s for s in row["sites"]}
    for index, (base, ty) in enumerate(zip(fn["pnames"], fn["ptypes"])):
        if ty != "ptr" or not base:
            continue
        offsets, counts = aliases(fn, layout, base)
        fields, writes, readers = {}, set(), []
        for _, _, ins in extract.instructions(fn):
            if ins["op"] == "load" and (parsed := _load_match(ins["raw"])) and parsed[1] in offsets:
                counts[parsed[1]] -= 1
                if parsed[0] == "ptr":
                    fields[ins["result"]] = offsets[parsed[1]]
            if ins["op"] == "store" and (parsed := _store_match(ins["raw"])) and parsed[2] in offsets:
                counts[parsed[2]] -= 1
                width = 8 if parsed[0] == "ptr" else (int(parsed[0][1:]) + 7) // 8
                writes.add((offsets[parsed[2]], width))
        if operand not in fields:
            continue
        for b, (_, block) in enumerate(fn["blocks"]):
            for i, ins in enumerate(block):
                if ins["op"] != "call" or base not in ins["args"]:
                    continue
                arg = ins["args"].index(base)
                if ins["callee"] == fn["name"] and arg == index:
                    counts[base] -= 1
                elif ins["indirect"] and ins["operand"] in fields and (b, i) in sites:
                    counts[base] -= 1
                    readers.append((fields[ins["operand"]], arg, sites[b, i]["signature"]))
        if not any(counts[v] for v in offsets):
            return index, fields[operand], writes, readers
    return None


def incoming_index(rows, units, pending):
    """Index the backwards slice, including wrappers with no indirect sites."""
    incoming = defaultdict(list)
    for row in rows:
        for site in row["sites"]:
            if not site["indirect"]:
                incoming[site["operand"][1:]].append((row, site))
    needed, names, calls = defaultdict(set), set(), {}
    todo = [r for r, _ in pending]
    while todo:
        row = todo.pop()
        unit, name = row["unit"], row["name"]
        if name in needed[unit]:
            continue
        needed[unit].add(name)
        if not row["callback_scope"] or not row["abi"]:
            continue
        names.add(name)
        edges = [(r, s) for r, s in incoming[name] if not row["local"] or r["unit"] == unit]
        if edges and all(s["signature"] == row["abi"] for _, s in edges):
            calls[unit, name] = edges
            todo.extend(r for r, _ in edges)

    uses, total, bodies, headers = {}, Counter(), {}, {}
    local = {(r["unit"], r["name"]): r["abi"] for r in rows if r["local"]}
    for unit, text in units.items():
        refs = Counter()
        for line in text.splitlines():
            if line.startswith(("!", "declare ")) or line.lstrip().startswith("#"):
                continue
            refs.update(_global_refs(line, names))
        total.update(refs)
        uses[unit] = refs
        if unit in needed:
            layout = extract.DataLayout(text, {"%" + n: t for n, t in extract.parse_types(text)})
            for fn in extract.iter_functions(text):
                if (unit, fn["name"]) in local:
                    headers[unit, fn["name"]] = fn["header"], local[unit, fn["name"]]
                if fn["name"] in needed[unit]:
                    defs = {i["result"]: i for _, _, i in extract.instructions(fn) if i["result"]}
                    bodies[unit, fn["name"]] = fn, layout, defs
    for row in rows:
        unit, name = row["unit"], row["name"]
        refs = uses[unit][name] if row["local"] else total[name]
        if refs != 1 + len(calls.get((unit, name), ())):
            calls.pop((unit, name), None)
    return calls, bodies, headers


def scalar(row, operand, calls, bodies):
    """Construct a finite graph, never interpreting a cycle as an input.
    A port is specific to a definition, its SSA value and its null policy."""
    ports, ids, queue = [], {}, []

    def port(r, value, default=None):
        key = r["unit"], r["name"], value, default
        if key not in ids:
            ids[key] = len(queue)
            queue.append((r, value, default))
        return ids[key]

    port(row, operand)
    # New dependencies append to this worklist while it is being traversed.
    for r, value, default in queue:
        key = r["unit"], r["name"]
        fn, _, defs = bodies[key]
        inputs, parents = [], []
        ports.append((inputs, parents))
        if _is_global(value):
            inputs.append((CallbackTarget(r["unit"], value[1:]), {}))
        elif value in fn["pnames"] and value:
            index = fn["pnames"].index(value)
            if fn["ptypes"][index] != "ptr" or key not in calls:
                return None
            for caller, edge in calls[key]:
                if index >= len(edge["args"]):
                    return None
                actual = edge["args"][index]
                proof = dict(caller=caller["implementation"], block=edge["block"],
                             index=edge["index"], argument=index)
                if actual == "null" and default:
                    inputs.append((default, proof))
                elif _is_global(actual):
                    inputs.append((CallbackTarget(caller["unit"], actual[1:]), proof))
                else:
                    parents.append(port(caller, actual, default))
        elif arms := callback_arms(fn, defs.get(value, {}), defs):
            for arm, replacement in arms:
                if replacement:
                    replacement = CallbackTarget(r["unit"], replacement[1:])
                parents.append(port(r, arm, replacement or default))
        else:
            return None

    # Every dependency must have at least one concrete originating input.
    live = {i for i, (inputs, _) in enumerate(ports) if inputs}
    while more := {i for i, (_, ps) in enumerate(ports) if i not in live and live.intersection(ps)}:
        live.update(more)
    return ports if len(live) == len(ports) else None


def reader(headers, target, arg, signature):
    header, abi = headers.get((target.unit, target.name), ("", None))
    if not abi or signature != abi:
        return False
    _, sep, rest = header.partition("@" + target.name + "(")
    end = extract.closing_paren(rest, 0) if sep else None
    params = extract.split_top(rest[:end]) if end is not None else []
    if arg >= len(params):
        return False
    attrs = set(params[arg].split())
    return {"ptr", "nocapture"} <= attrs and bool(attrs & {"readnone", "readonly"})


def field_ports(row, operand, calls, bodies, headers):
    key = row["unit"], row["name"]
    fn, layout, _ = bodies[key]
    info = borrow(row, fn, layout, operand)
    if not info:
        return None
    index, offset, writes, readers = info
    ports = [([], [])]
    for caller, edge in calls[key]:
        if index >= len(edge["args"]):
            return None
        base = edge["args"][index]
        if caller is row and base == fn["pnames"][index]:
            ports[0][1].append(0)
            continue
        owner, abi, _ = bodies[caller["unit"], caller["name"]]
        call = owner["blocks"][edge["block"]][0], edge["index"]
        for field in sorted({offset} | {k for k, _, _ in readers}):
            result = stack_field(owner, abi, base, field, call)
            if not result:
                return None
            value, frame = result
            graph = scalar(caller, value, calls, bodies)
            if not graph or any(start + size > frame["extent"] or
                                (start < field + 8 and field < start + size)
                                for start, size in writes):
                return None
            for k, arg, signature in readers:
                if k == field and not all(reader(headers, t, arg, signature)
                                          for xs, _ in graph for t, _ in xs):
                    return None
            if field != offset:
                continue
            frame.update(caller=caller["implementation"], block=edge["block"],
                         index=edge["index"], argument=index, writes=sorted(set(frame["writes"]) | writes))
            start = len(ports)
            ports[0][1].append(start)
            for xs, ps in graph:
                inputs = [(t, dict(frame, **({"source": proof} if proof else {}))) for t, proof in xs]
                ports.append((inputs, [start + j for j in ps]))
    return ports if len(ports) > 1 else None


def guarded_slot(row, site, bodies, installed):
    """Require a non-null test of this same SSA value on every incoming edge."""
    import forward

    fn, _, defs = bodies[row["unit"], row["name"]]
    load = defs.get(site["operand"], {})
    parsed = _load_match(load.get("raw", ""))
    m = parsed[1] if parsed and parsed[0] == "ptr" else None
    if not m or (row["unit"], m[1:]) not in installed or not site["block"]:
        return None
    guards = []
    label = fn["blocks"][site["block"]][0]
    for _, block in fn["blocks"]:
        if not block or block[-1]["op"] not in forward.TERMS:
            return None
        term = block[-1]
        if label not in forward.edges(term):
            continue
        if term["op"] != "cbr" or term["t"] == term["f"]:
            return None
        test = defs.get(term["cond"], {})
        pred = "ne" if term["t"] == "%" + label else "eq"
        if (test.get("op") != "icmp" or test["ty"] != "ptr" or test["pred"] != pred or
                test["lhs"] != site["operand"] or test["rhs"] != "null"):
            return None
        guards.append(term["cond"])
    if guards:
        return [([(installed[row["unit"], m[1:]], dict(slot=m[1:], guards=guards))], [])]
    return None


def propose(rows, units):
    installed = installations(units)
    readers = {unit for unit, _ in installed}
    pending = [(r, s) for r in rows for s in r["sites"] if s["indirect"] and not s["target"]
               and (r["callback_scope"] or r["unit"] in readers)]
    if not pending:
        return
    calls, bodies, headers = incoming_index(rows, units, pending)
    for row, site in pending:
        ports = guarded_slot(row, site, bodies, installed) if row["unit"] in readers else None
        if not ports and (row["unit"], row["name"]) in calls:
            operand = site["operand"]
            ports = scalar(row, operand, calls, bodies) or field_ports(row, operand, calls, bodies, headers)
        if not ports:
            continue
        entries, inputs = set(), []
        for xs, _ in ports:
            for target, proof in xs:
                entries.add(((len(inputs),), target))
                inputs.append(proof)
        site.update(target=Targets(frozenset(entries)), callback_inputs=inputs,
                    callback_ports=[(len(xs), ps) for xs, ps in ports])


def render(site, name):
    """The graph and its frame proof refer to the very same table."""
    sources = []
    for target, proof in zip(site["initial"], site["callback_inputs"], strict=True):
        if "allocation" not in proof:
            kind = "installed" if "slot" in proof else "arg"
            sources.append(f".{kind} {target}")
            continue
        obj = f'.stack {len(sources)}'
        writes = [".shared", *(f".field ⟨{obj}, {start}, {width}⟩" for start, width in proof["writes"])]
        sources.append(f'.field {target} ⟨{obj}, {proof["offset"]}, 8⟩ {proof["extent"]} '
                       f'[{", ".join(writes)}]')
    ports, start = [], 0
    for n, parents in site["callback_ports"]:
        ports.append(f'⟨[{", ".join(sources[start:start+n])}], {parents}⟩')
        start += n
    return (f'def {name} : Table := ⟨{site["initial"]}, [], {site["targets"]}⟩\n'
            f'theorem {name}_ok : ObjectFrame.Routed [{", ".join(ports)}] {name} :=\n'
            '  ObjectFrame.route (by decide +kernel)\n'
            f'run_meta do\n  unless Klean.constantOk (← Lean.getEnv) ``{name}_ok do\n'
            '    throwError "callback frame audit failed"')
