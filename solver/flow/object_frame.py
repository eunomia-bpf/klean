"""Propose closed incoming callback sets for the symbolic SCC replay.

Only direct callers of local/hidden definitions are considered. As for
initializer tables, binding to the complete linked program remains explicit.
"""
from collections import Counter, defaultdict
import re

from summary import extract
from indirect_targets import CallbackTarget, Targets


_LOCAL = rf"%{extract.SYMBOL}"
_LOAD = re.compile(rf"load (ptr|i\d+), ptr ({_LOCAL})(?:,|$)")
_STORE = re.compile(rf"store (ptr|i\d+) ([^,]+), ptr ({_LOCAL})(?:,|$)")


def aliases(fn, layout, base):
    """Count every textual use, including unsupported instructions. Only
    consume constant address computations and explicitly recognized uses."""
    counts = Counter(v for line in fn["body"] if not line.strip().startswith(("#", ";"))
                     for v in re.findall(_LOCAL, line))
    offsets = {base: 0}
    for _, _, ins in extract.instructions(fn):
        if ins["op"] == "gep" and ins["base"] in offsets and not ins.get("addrspace"):
            delta = layout.fixed_gep(ins["elem"], ins["steps"])
            if delta is not None and ins["result"] and offsets[ins["base"]] + delta < 2**63:
                counts[ins["base"]] -= 1
                counts[ins["result"]] -= 1
                offsets[ins["result"]] = offsets[ins["base"]] + delta
    return offsets, counts


def formal(fn, layout, operand):
    params = [(i, v) for i, (v, t) in enumerate(zip(fn["pnames"], fn["ptypes"])) if t == "ptr" and v]
    for index, name in params:
        if operand == name:
            return index, None
    for index, name in params:
        offsets, counts = aliases(fn, layout, name)
        field = None
        for _, _, ins in extract.instructions(fn):
            if ins["op"] == "load" and (m := _LOAD.match(ins["raw"])) and m[2] in offsets:
                counts[m[2]] -= 1
                if ins["result"] == operand and m[1] == "ptr":
                    field = offsets[m[2]]
        if field is not None and not any(counts[v] for v in offsets):
            return index, field
    return None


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
    if not parts or any(not re.fullmatch(r"align \d+", x.strip()) for x in parts[1:]):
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
        if "site" in ins and ins["site"].get("kind") != "emptyMemoryClobber":
            return None
        if op == "call" and base in ins["args"]:
            callee = ins.get("callee")
            if (callee in ("llvm.lifetime.start.p0", "llvm.memset.p0.i64") and
                    block == entry and init is None):
                counts[base] -= 1
            if (callee == "llvm.lifetime.end.p0" and blocks[block][-1]["op"] == "ret"
                    and (block != call[0] or i > call[1])):
                counts[base] -= 1
        if op == "load" and (m := _LOAD.match(ins["raw"])) and m[2] in offsets:
            counts[m[2]] -= 1
        if op != "store" or not (m := _STORE.match(ins["raw"])) or m[3] not in offsets:
            continue
        counts[m[3]] -= 1
        start = offsets[m[3]]
        width = 8 if m[1] == "ptr" else (int(m[1][1:]) + 7) // 8
        if start + width > shape["size_bits"] // 8:
            return None
        if start + width <= offset or offset + 8 <= start:
            writes.append((start, width))
        elif (init is None and start == offset and m[1] == "ptr"
              and re.fullmatch(rf"@{extract.SYMBOL}", m[2])):
            init = (block, i), m[2][1:]
        else:
            return None
    if not init or any(counts[v] for v in offsets) or not dominates(fn, init[0], call):
        return None
    return init[1], dict(allocation=base, extent=shape["size_bits"] // 8, offset=offset,
                         store=init[0], writes=sorted(set(writes)))


def propose(rows, units):
    """Join all incoming alternatives, never a subset of known callers."""
    pending = [(r, s) for r in rows for s in r["sites"] if s["indirect"] and not s["target"]
               and r["callback_scope"]]
    if not pending:
        return
    names = {r["name"] for r, _ in pending}
    incoming, needed = defaultdict(list), defaultdict(set)
    for r, _ in pending:
        needed[r["unit"]].add(r["name"])
    for row in rows:
        for site in row["sites"]:
            if not site["indirect"] and site["operand"][1:] in names:
                incoming[site["operand"][1:]].append((row, site))
                needed[row["unit"]].add(row["name"])
    # Address taking, aliases, unparsed calls and competing definitions all
    # prevent closing an incoming set. Count references outside debug data.
    uses, total, bodies = {}, Counter(), {}
    for unit, text in units.items():
        refs = Counter()
        for line in text.splitlines():
            if line.startswith("!") or line.lstrip().startswith("#"):
                continue
            if line.startswith("declare "):
                continue
            refs.update(n for n in re.findall(rf"@({extract.SYMBOL})", line) if n in names)
        total.update(refs)
        uses[unit] = refs
        if unit in needed:
            layout = extract.DataLayout(text, {"%" + n: t for n, t in extract.parse_types(text)})
            for fn in extract.iter_functions(text):
                if fn["name"] in needed[unit]:
                    bodies[unit, fn["name"]] = fn, layout

    for row, site in pending:
        unit, name = row["unit"], row["name"]
        calls = [(r, s) for r, s in incoming[name] if not row["local"] or r["unit"] == unit]
        refs = uses[unit][name] if row["local"] else total[name]
        if not calls or refs != 1 + len(calls) or not row["abi"]:
            continue
        param = formal(*bodies[unit, name], site["operand"])
        if not param:
            continue
        index, offset = param
        entries, inputs = set(), []
        for caller, edge in calls:
            if edge["signature"] != row["abi"] or index >= len(edge["args"]):
                break
            fn, layout = bodies[caller["unit"], caller["name"]]
            actual = edge["args"][index]
            if offset is None:
                if not re.fullmatch(rf"@{extract.SYMBOL}", actual):
                    break
                target, frame = actual[1:], {}
            else:
                call = fn["blocks"][edge["block"]][0], edge["index"]
                result = stack_field(fn, layout, actual, offset, call)
                if result is None:
                    break
                target, frame = result
            entries.add(((len(inputs),), CallbackTarget(caller["unit"], target)))
            inputs.append(dict(caller=caller["implementation"], block=edge["block"],
                               index=edge["index"], argument=index, **frame))
        else:
            site.update(target=Targets(frozenset(entries)), callback_inputs=inputs)


def render(site, name):
    """The graph and its frame proof refer to the very same table."""
    sources = []
    for target, proof in zip(site["initial"], site["callback_inputs"], strict=True):
        if "allocation" not in proof:
            sources.append(f".arg {target}")
            continue
        obj = f'.stack {len(sources)}'
        writes = [".shared", *(f".field ⟨{obj}, {start}, {width}⟩" for start, width in proof["writes"])]
        sources.append(f'.field {target} ⟨{obj}, {proof["offset"]}, 8⟩ {proof["extent"]} '
                       f'[{", ".join(writes)}]')
    return (f'def {name} : Table := ⟨{site["initial"]}, [], {site["targets"]}⟩\n'
            f'theorem {name}_ok : ObjectFrame.Discharged [{", ".join(sources)}] {name} :=\n'
            '  ObjectFrame.discharge (by decide +kernel)\n'
            f'run_meta do\n  unless Klean.constantOk (← Lean.getEnv) ``{name}_ok do\n'
            '    throwError "callback frame audit failed"')
