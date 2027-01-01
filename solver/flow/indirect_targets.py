"""Field-sensitive proposals for the call graph checker.

A typed LLVM 'ptr @f' initializer is a symbolic relocation. The binding of
the selected definition to loaded bytes is a separate Lean obligation.
Untracked values mean top, never the empty set. Mutable globals require an
explicit ownership projection, including entry contents and interference.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
import re

from summary import digest, extract, flow


@dataclass(frozen=True)
class ImportedTarget:
    """Resolve a relocation in the defining unit, even after a phi or select."""
    unit: str
    table: str
    module: str
    name: str


@dataclass(frozen=True)
class Targets:
    initial: frozenset
    updates: frozenset = frozenset()
    needs_ownership: bool = False

    def union(self, other):
        return Targets(self.initial | other.initial, self.updates | other.updates,
                       self.needs_ownership or other.needs_ownership)


def join(values):
    """A register holds callback Targets or a nonempty frozenset of table
    paths. A mix of the two, an unknown arm or no arms gives no fact."""
    result = None
    for value in values:
        if value is None or (result is not None and type(value) is not type(result)):
            return None
        result = value if result is None else result.union(value)
    return result


# Linkages whose definition may be replaced, merged or overridden at link time.
# Both plain and _odr forms are excluded conservatively so no interposable
# table is treated as final without whole-link verification.
INTERPOSABLE_LINKAGES = frozenset({
    "weak",
    "weak_odr",
    "linkonce",
    "linkonce_odr",
    "common",
    "extern_weak",
    "available_externally",
    "appending",
    "external",
})

LOCAL_LINKAGES = frozenset({"internal", "private"})

_GLOBAL_DEF_RE = re.compile(rf"(@{extract.SYMBOL})\s*=\s*([^=]*?)\b(constant|global|alias|ifunc)\s+(.*)")


def _prefix_tokens(prefix):
    return set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", prefix))


def _public_globals(text):
    for line in text.splitlines():
        if line.startswith("@") and (m := _GLOBAL_DEF_RE.match(line)):
            tokens = _prefix_tokens(m[2])
            if not tokens & LOCAL_LINKAGES:
                yield m, tokens


def non_local_globals(text):
    """Return global symbol names with non-local definitions in one LLVM IR unit."""
    return {m[1] for m, tokens in _public_globals(text) if "external" not in tokens}


def _global_index(units):
    """Collect imports and definitions in one pass, including conflicts with
    aliases, mutable storage and interposable definitions of any type."""
    seen, ambiguous = set(), set()
    declarations, definitions = defaultdict(list), {}
    for unit, text in units:
        for m, tokens in _public_globals(text):
            name, _, kind, item = m.groups()
            if "external" not in tokens:
                if name in seen:
                    ambiguous.add(name)
                seen.add(name)
            if kind != "constant" or tokens & {"thread_local", "addrspace", "externally_initialized"}:
                continue
            if "external" in tokens:
                ty, end = extract.read_ty(item, 0)
                suffix = item[end:].lstrip()
                if not suffix or suffix.startswith(","):
                    declarations[name].append((unit, ty))
            elif not tokens & INTERPOSABLE_LINKAGES and "ptr @" in item:
                definitions[name] = (unit, m[0])
    return frozenset(ambiguous), declarations, definitions


def ambiguous_globals(texts):
    """Return non-local global names defined in more than one translation unit."""
    return _global_index(enumerate(texts))[0]


def target_layout(text):
    return re.findall(r"^target (?:datalayout|triple) = .+$", text, re.M)


def _same_types(ty, left, right):
    """Named types are module-local. Compare the entire reachable definition."""
    pending = [ty]
    seen = set()
    while pending:
        for name in re.findall(rf"%({extract.SYMBOL})", pending.pop()):
            if name in seen:
                continue
            if name not in left or left[name] == "opaque" or left[name] != right.get(name):
                return False
            seen.add(name)
            pending.append(left[name])
    return True


def table_imports(units):
    """Match explicit external constant declarations to unique strong definitions.

    Keep the defining module digest even for a unit containing only data.
    This makes the imported initializer part of the caller's summary cache key.
    """
    ambiguous, declarations, definitions = _global_index(units.items())
    schemas, sources = {}, {}
    imports = defaultdict(list)

    def schema(unit):
        if unit not in schemas:
            text = units[unit]
            schemas[unit] = target_layout(text), dict(extract.parse_types(text))
        return schemas[unit]

    for name in (declarations.keys() & definitions.keys()) - ambiguous:
        source, line = definitions[name]
        roots, slots, _ = initializers(line, set())
        layout, types = schema(source)
        if source not in sources:
            # An opaque pointer can also name data. A local data symbol must
            # never resolve to a public function in a different module.
            functions = re.findall(rf"^(?:define|declare) [^@\n]*@({extract.SYMBOL})\(",
                                   units[source], re.M)
            sources[source] = digest(units[source]), set(functions)
        module, functions = sources[source]
        qualified = {}
        for key, value in slots.items():
            if value.initial <= functions:
                refs = (ImportedTarget(source, name, module, n) for n in value.initial)
                qualified[key] = Targets(frozenset(refs))
        for unit, ty in declarations[name]:
            other_layout, other_types = schema(unit)
            if (roots.get(name) == ty and layout == other_layout and
                    _same_types(ty, types, other_types)):
                imports[unit].append((name, ty, qualified))
    return ambiguous, imports


def initializers(text, owned, ambiguous=frozenset(), imports=()):
    """Index nested aggregates by typed field path, retaining unknown leaves.

    Rejects interposable linkages (weak, linkonce, common, extern_weak,
    available_externally, appending and _odr forms) and non-local tables whose
    symbol has multiple non-local definitions across translation units.
    """
    roots, slots, mutable = {}, {}, set()
    for name, ty, entries in imports:
        roots[name] = ty
        slots.update(entries)

    def visit(item, key, protected):
        ty, pos = extract.read_ty(item, 0)
        value = item[pos:].strip()
        if value.startswith("<{") and value.endswith("}>"):
            value = value[1:-1]
        if value.startswith(("[", "{")) and value.endswith(("]", "}")):
            for i, part in enumerate(extract.split_top(value[1:-1])):
                visit(part.strip(), (*key, i), protected)
        elif ty == "ptr" and re.fullmatch(rf"@{extract.SYMBOL}", value):
            slots[key] = Targets(frozenset([value[1:]]), needs_ownership=protected)
            if protected:
                mutable.add(key)

    for line in text.splitlines():
        if not line.startswith("@") or "ptr @" not in line:
            continue
        m = _GLOBAL_DEF_RE.match(line)
        if not m or m[3] not in ("constant", "global"):
            continue
        tokens = _prefix_tokens(m[2])
        if tokens & INTERPOSABLE_LINKAGES:
            continue
        is_local = bool(tokens & LOCAL_LINKAGES)
        if not is_local and m[1] in ambiguous:
            continue
        if m[3] == "global" and m[1][1:] not in owned:
            continue
        item = extract.split_top(m[4])[0].strip()
        roots[m[1]] = extract.read_ty(item, 0)[0]
        visit(item, (m[1],), m[3] == "global")
    return roots, slots, mutable


def addresses(ins, roots, slots, base):
    """A dynamic array index selects the same field in every record.
    Missing initializers are top, including holes in just one record."""
    ty = roots[base]
    steps = [v for _, v in ins["steps"]]
    array = re.fullmatch(r"\[(\d+) x (.+)\]", ty)
    # An array decays to a pointer to its first element. Clang can index
    # that pointer directly, without the leading zero of an array GEP.
    if array and array[2] == ins["elem"] and steps:
        steps.insert(0, "0")
    elif ty != ins["elem"] or not steps or steps[0] != "0":
        return None
    if len(steps) >= 2 and steps[1].startswith("%") and all(i.isdigit() for i in steps[2:]):
        if array and int(array[1]) <= len(slots):
            path = tuple(map(int, steps[2:]))
            return [(base, i, *path) for i in range(int(array[1]))]
    if all(i.isdigit() for i in steps[1:]):
        return [(base, *(int(i) for i in steps[1:]))]
    return None


def points_to(fn, tables):
    """Forward worklist with simultaneous phi on incoming edges.

    A store to an owned slot extends the permitted replacements. Calls,
    unclassified writes and alias uncertainty kill mutable memory facts,
    but cannot retroactively change a previously loaded SSA register.
    """
    roots, slots, mutable = tables
    blocks = fn["blocks"]
    if not blocks or not any(i.get("indirect") for _, b in blocks for i in b):
        return {}
    labels = {name: n for n, (name, _) in enumerate(blocks)}
    if len(labels) != len(blocks):
        return {}
    successors = [[] for _ in blocks]
    for src, dst in flow.cfg_of_fn(fn)["edges"]:
        successors[src].append(dst)
    for _, block in blocks:
        if not block or block[-1]["op"] not in ("ret", "br", "cbr", "switch", "unreachable"):
            return {}

    # A pointer to an aggregate can be loaded directly at offset
    # zero. Only descend through field zero, never skip an unknown slot.
    first = {}
    for key in slots:
        prefix = key
        while prefix[-1] == 0:
            prefix = prefix[:-1]
            first[prefix] = key

    def value(env, operand):
        if operand in roots:
            return frozenset([(operand,)])
        if re.fullmatch(rf"@{extract.SYMBOL}", operand):
            return Targets(frozenset([operand[1:]]))
        return env.get(operand)

    def project(env, gep):
        bases = value(env, gep["base"])
        if not isinstance(bases, frozenset):
            return None
        paths = set()
        for base in bases:
            # The type index describes roots only. Do not rebase a
            # previously computed field address onto the whole table.
            if len(base) != 1:
                return None
            keys = addresses(gep, roots, slots, base[0])
            if not keys:
                return None
            paths.update(keys)
        return frozenset(paths)

    def locate(env, addr):
        paths = value(env, addr)
        if addr.startswith("getelementptr"):
            m = re.fullmatch(r"getelementptr( inbounds)? \((.*)\)", addr)
            if m:
                gep = extract.parse_one_insn("getelementptr " + m[2])
                paths = project(env, gep)
        return [first.get(k, k) for k in paths] if isinstance(paths, frozenset) else []

    incoming = {0: {k: slots[k] for k in mutable}}
    pending = deque([0])
    result = {}
    while pending:
        b = pending.popleft()
        label, block = blocks[b]
        state = incoming[b].copy()
        for index, ins in enumerate(block):
            op, dest = ins["op"], ins.get("result")
            if op == "phi":
                continue
            if ins.get("indirect"):
                target = value(state, ins["operand"])
                result[b, index] = target if isinstance(target, Targets) else None
            fact = None
            if op == "gep":
                fact = project(state, ins)
            elif op == "select" and ins["ty"] == "ptr":
                fact = join(value(state, ins[k]) for k in ("t", "f"))
            elif op == "load":
                parts = extract.split_top(ins["raw"])
                if len(parts) > 1 and parts[0] == "load ptr" and parts[1].strip().startswith("ptr "):
                    keys = locate(state, parts[1].strip()[4:])
                    fact = join(state.get(k) if k in mutable else slots.get(k) for k in keys)
            elif mutable and op in ("store", "call", "call_asm", "extram", "atomicrmw", "cmpxchg"):
                parts = extract.split_top(ins["raw"]) if op == "store" else []
                if (len(parts) > 1 and parts[0].startswith("store ptr ")
                        and parts[1].strip().startswith("ptr ")):
                    keys = locate(state, parts[1].strip()[4:])
                    new = value(state, parts[0][10:])
                    if keys and isinstance(new, Targets) and all(k in mutable for k in keys):
                        for k in keys:
                            if k in state:
                                old = state[k]
                                state[k] = Targets(old.initial, old.updates | new.initial | new.updates, True)
                        continue
                for k in mutable:
                    state.pop(k, None)
            if dest:
                if fact:
                    state[dest] = fact
                else:
                    state.pop(dest, None)
        for dst in successors[b]:
            edge = state.copy()
            for phi in blocks[dst][1]:
                if phi["op"] != "phi":
                    break
                pred = fn["entry_slot"] if b == 0 and fn["entry_slot"] else "%" + label
                operands = [v for v, src in phi["incoming"] if src == pred]
                fact = value(state, operands[0]) if len(operands) == 1 else None
                if fact:
                    edge[phi["result"]] = fact
                else:
                    edge.pop(phi["result"], None)
            if dst in incoming:
                old = incoming[dst]
                edge = {k: fact for k in old.keys() & edge.keys()
                        if (fact := join((old[k], edge[k]))) is not None}
                if edge == old:
                    continue
            incoming[dst] = edge
            pending.append(dst)
    return result
