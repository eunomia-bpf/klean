"""Propose concrete entry states for guarded paths. All hints require Lean replay."""
import re
from collections import defaultdict, deque
from functools import cache
from heapq import heappop, heappush
from itertools import count

import linked_counter as linked

ARGUMENTS = ("rdi", "rsi", "rdx", "rcx", "r8", "r9")


def solve_path(table, pcs, slot, args, memory):
    """Solve for branch outcomes at the current effective addresses."""
    import triton as t

    cpu = t.TritonContext(t.ARCH.X86_64)
    cpu.setMode(t.MODE.AST_OPTIMIZATIONS, True)
    cpu.setMode(t.MODE.CONSTANT_FOLDING, True)
    cpu.setConcreteRegisterValue(cpu.registers.rsp, 65536)
    cpu.setConcreteMemoryValue(t.MemoryAccess(slot, 8), 1)
    variables = []
    for reg, value in zip(ARGUMENTS, args, strict=True):
        r = getattr(cpu.registers, reg)
        cpu.setConcreteRegisterValue(r, value)
        variables.append(cpu.symbolizeRegister(r))

    # Only first reads introduce inputs. Later reads see earlier writes,
    # including saved return addresses, partial stores and the GS word.
    reads = {}

    def lazy(ctx, mem):
        for i in range(mem.getSize()):
            x = (mem.getAddress() + i) % (1 << 64)
            if not ctx.isConcreteMemoryValueDefined(x, 1):
                ctx.setConcreteMemoryValue(x, memory.get(x, 0))
                reads[x] = ctx.symbolizeMemory(t.MemoryAccess(x, 1))

    cpu.addCallback(t.CALLBACK.GET_CONCRETE_MEMORY_VALUE, lazy)
    goals = []
    valid = True
    for p, q in zip(pcs, pcs[1:]):
        if cpu.processing(t.Instruction(p, table[p][0])) != 0:
            return
        valid &= cpu.getConcreteRegisterValue(cpu.registers.rip) == q
        rip = cpu.getRegisterAst(cpu.registers.rip)
        if rip.isSymbolized():
            goals.append(rip == q)
        elif rip.evaluate() != q:
            return
    if valid:
        return args, memory, True
    if not goals:
        return
    goal = goals[0] if len(goals) == 1 else cpu.getAstContext().land(goals)
    answer = cpu.getModel(goal)
    if not answer:
        return

    def value(var, default):
        return answer[var.getId()].getValue() if var.getId() in answer else default

    args = [value(v, n) for v, n in zip(variables, args, strict=True)]
    data = {x: n for x, v in reads.items() if (n := value(v, memory.get(x, 0)))}
    return args, data, False


def witness(table, pcs, slot):
    """Re-execute when a solved pointer changes the addresses of later reads."""
    args = [0x100000 * (i + 1) for i in range(len(ARGUMENTS))]
    memory = {}
    for _ in range(len(ARGUMENTS)):
        result = solve_path(table, pcs, slot, args, memory)
        if result is None:
            return
        args, memory, valid = result
        if valid:
            return args, sorted(memory.items())


def walker(table, symbols, slot, *, scheduled=False):
    """Reverse distances to a return, then try short, feasible prefixes first.

    State 0 precedes acquisition, 1 holds the word, 2 follows the guarded
    release. In scheduled mode a pair may span sibling calls within
    one segment. The replay checks nesting and every return address.
    """
    @cache
    def graph(entry, depth, outer):
        if entry not in symbols:
            return {}, {}
        end = entry + symbols[entry]["size"]
        edges, previous, distance = {}, defaultdict(list), {}
        queue = deque([(entry, 0)])
        while queue:
            node = queue.popleft()
            pc, state = node
            if node in edges or not entry <= pc < end or pc not in table:
                continue
            raw, words = table[pc]
            op = words[0]
            edges[node] = []
            if not scheduled and op in ("cli", "pushf", "sti", "popf"):
                continue
            if op in ("ud2", "int3", "hlt", "rep", "repz",
                      "repnz", "out", "in", "rdmsr", "wrmsr", "pause", "rdtsc", "rdtscp",
                      "mul", "div", "shrd", "btrq", "btsq", "lfence", "mfence"):
                continue
            after = pc + len(raw)
            if op == "ret":
                if state == (2 if outer else 0):
                    distance[node] = 1
                continue
            if op == "lock" and words[1].startswith(("btr", "bts", "btc")):
                continue
            weight = 1
            tail = (scheduled and op == "jmp" and not words[1].startswith("*")
                    and not entry <= int(words[1], 16) < end)
            if op == "call" or tail:
                if not depth or words[1].startswith("*"):
                    continue
                target = int(words[1], 16)
                callee = graph(target, depth - 1, False)[1]
                if (target, 0) not in callee:
                    continue
                weight += callee[target, 0]
                if tail:
                    if state == (2 if outer else 0):
                        distance[node] = weight
                        edges[node] = None
                    continue
            event = linked.counter_op(raw, pc, slot) if outer or not scheduled else None
            if event == "inc":
                if state != 0:
                    continue
                state = 1
            elif event == "dec":
                if state != 1:
                    continue
                if outer and (after not in table or table[after][1][0] not in ("je", "jne")):
                    continue
                state = 2 if outer else 0
            if op.startswith("j") and not words[1].startswith("*"):
                edges[node].append((int(words[1], 16), state))
            if op != "jmp":
                edges[node].append((after, state))
            for nxt in edges[node]:
                previous[nxt].append((node, weight))
                queue.append(nxt)
        heap = sorted((cost, node) for node, cost in distance.items())
        while heap:
            cost, node = heappop(heap)
            for prev, weight in previous[node]:
                if prev not in distance or cost + weight < distance[prev]:
                    distance[prev] = cost + weight
                    heappush(heap, (cost + weight, prev))
        return edges, distance

    def paths(entry, depth, forks, guided):
        root = graph(entry, depth, True)
        if (entry, 0) not in root[1]:
            return
        todo = []
        serial = count()

        def push(node, prior, stack, current, check):
            remaining = current[1][node] + sum(g[1][n] for g, n in stack)
            score = remaining if guided else len(prior) + remaining
            heappush(todo, (score, next(serial), node, prior, stack, current, check))

        push((entry, 0), (), (), root, False)
        while todo:
            _, _, node, prior, stack, current, check = heappop(todo)
            pc, _ = node
            if pc in prior and (not scheduled or prior.count(pc) >= 2):
                continue
            pcs = prior + (pc,)
            if check:
                if not forks:
                    return
                forks -= 1
                if guided and not witness(table, pcs, slot):
                    continue
            edges, distance = current
            raw, words = table[pc]
            if words[0] == "ret":
                if stack:
                    parent, nxt = stack[-1]
                    push(nxt, pcs, stack[:-1], parent, False)
                elif seed := witness(table, pcs, slot):
                    yield pcs, seed
                continue
            if edges[node] is None:
                # A tail jump keeps the current continuation.
                target = int(words[1], 16)
                sub = graph(target, depth - len(stack) - 1, False)
                push((target, 0), pcs, stack, sub, False)
                continue
            children = [x for x in edges[node] if x in distance]
            if not children:
                continue
            if words[0] == "call":
                target = int(words[1], 16)
                sub = graph(target, depth - len(stack) - 1, False)
                push((target, 0), pcs, stack + ((current, children[0]),), sub, False)
                continue
            if (prior and linked.counter_op(table[prior[-1]][0], prior[-1], slot) == "dec"
                    and words[0] in ("je", "jne")):
                children = [x for x in children if (x[0] == pc + len(raw)) == (words[0] == "je")]
            for nxt in children:
                push(nxt, pcs, stack, current, len(children) > 1)

    def walk(entry, depth=5):
        # Try short complete traces cheaply before pruning at every fork.
        seen = set()
        for guided, forks in ((False, 96), (True, 96)):
            for pcs, seed in paths(entry, depth, forks, guided):
                if pcs not in seen:
                    seen.add(pcs)
                    yield pcs, seed

    return walk


def caller_events(table, pcs, fn, symbols, slot):
    """Recognize signed-minimum tests and spills through an established frame."""
    view, frame, saved, depth = {}, False, 0, 0
    zeros = set()
    previous = ()
    for pc in pcs:
        raw, words = table[pc]
        op = words[0]
        if not depth:
            if op == "movq" and (zero := re.fullmatch(r"\$0x0,(0x[0-9a-f]+)\(%\w+\)", words[1])):
                zeros.add(int(zero[1], 16))
            # NEG sets OF exactly at the signed minimum of its operand width.
            if (op in ("jo", "jno") and previous and previous[0] == "neg"
                    and re.fullmatch(r"%(?:[abcd]x|[sd]i|[bs]p|r(?:[89]|1[0-5])w)", previous[1])):
                words = ["je" if op == "jo" else "jne", *words[1:]]
            if op == "mov" and words[1] == "%rsp,%rbp":
                frame = True
            elif frame and op.startswith("mov") and re.search(r",-0x[0-9a-f]+\(%rbp\)$", words[1]):
                saved += 1
            elif words[-1].endswith(",%rbp") or op in ("leave", "pop"):
                frame = False
        depth += (op == "call") - (op == "ret")
        view[pc] = raw, words
        previous = words
    spills = []
    match = linked.match_trace(view, fn, symbols, pcs, slot, spills)
    if match:
        return (*match, len(spills) + saved, zeros)


def register_only(site):
    """Recognize register operations with optional non-executable annotations."""
    if site["callbr"] or site["flags"] or not site["constraints"].startswith("=r,"):
        return False
    text = site["text"]
    if text in ("xor ${0:k},${0:k}", r"cmp $2,$1\0A\09cmove $3,$0"):
        return True
    # An immediate move or shift with a relative data record, no extra code.
    return bool(re.fullmatch(
        r"(?:mov \$1,\$0|shrl \$\$[0-9]+,\$\{0:k\})\\0A1:\\0A"
        r"\.pushsection [\w.]+,\\22a\\22\\0A\\09\.long 1b - (?:\$\{2:c\}|1) - \.\\0A\.popsection",
        text))


def alternative(site):
    """Match both arms and the full metadata of a non-writing alternative."""
    if site["callbr"] or site["flags"] != ["sideeffect"]:
        return False
    lines = site["text"].replace(r"\09", "").split(r"\0A")
    if len(lines) != 22 or lines[-1]:
        return False
    # Only a register-immediate substitution or an optional load fence.
    pair = lines[2], lines[18]
    if pair == ("", "lfence"):
        if site["operands"] or not site["constraints"].startswith("~{memory},"):
            return False
    elif pair == ("movq $2,$0", "movq $3,$0"):
        if not site["constraints"].startswith("=r,i,i,i,"):
            return False
    else:
        return False
    metadata = lines[:2] + lines[3:18] + lines[19:]
    return all(re.fullmatch(pattern, line.strip()) for pattern, line in zip((
        r"# ALT: oldinstr", r"\d+:", r"\d+:", r"# ALT: padding",
        r"\.skip [-+()0-9bf *>]+,0x90", r"\d+:",
        r"\.pushsection \.altinstructions, \\22aM\\22, @progbits, 14",
        r"\.long \d+b - \.", r"\.long \d+f - \.", r"\.4byte \([0-9*+ ]+\)",
        r"\.byte \d+b-\d+b", r"\.byte \d+f-\d+f", r"\.popsection",
        r"\.pushsection \.altinstr_replacement, \\22ax\\22",
        r"\d+: \.pushsection \.discard\.annotate_data, \\22M\\22, @progbits, 8; "
        r"\.long \d+b - \., 1; \.popsection",
        r"# ALT: replacement", r"\d+:", r"\d+:", r"\.popsection", "",
    ), metadata, strict=True))


def fused_offset(body):
    """Two adjacent nonvolatile i32 zeros through the same byte base."""
    if len(body) != 4:
        return
    a, first, b, second = body
    if a["op"] != "gep" or b["op"] != "gep" or a["base"] != b["base"]:
        return
    if not a["base"].startswith("%"):
        return
    offsets = []
    for gep, store in ((a, first), (b, second)):
        if (gep["elem"] != "i8" or len(gep["steps"]) != 1 or store["op"] != "store"
                or not re.fullmatch(r"store i32 0, ptr " + re.escape(gep["result"]) + r", align [0-9]+",
                                    store["raw"])):
            return
        ty, n = gep["steps"][0]
        if ty != "i64" or not n.isdigit():
            return
        offsets.append(int(n))
    if offsets[1] == offsets[0] + 4:
        return offsets[0]


def branch_width(defs, term):
    """A Boolean expression may short circuit into several machine tests."""
    if term["op"] != "cbr":
        return 1
    cmp = defs.get(term["cond"], {})
    if cmp.get("op") != "icmp":
        return 1
    value = defs.get(cmp["lhs"], {})
    if value.get("op") == "select":
        return 2
    if value.get("op") not in ("and", "or") or value["ty"] != "i1":
        return 1
    return 2 + sum(defs.get(value[k], {}).get("op") in ("and", "or") for k in ("lhs", "rhs"))


def grouped(events, start, width):
    """Only collapse adjacent jumps. A call or update is a hard boundary."""
    if events[start] not in linked.INVERSE:
        return
    for n in range(2, width + 1):
        if start + n > len(events) or events[start+n-1] not in linked.INVERSE:
            break
        yield events[:start] + events[start+n-1:]


def match_route(source, row, obj, key, events, stores, spills, zeros=()):
    original = linked.route(source, row, obj, key, events, stores, spills)
    if original:
        return original
    defs = {i["result"]: i for _, body in source["blocks"] for i in body if i.get("result")}
    blocks = []
    widths = []
    for label, body in source["blocks"]:
        widths.append(branch_width(defs, body[-1]))
        # Preserve the entire release suffix, including unexpected instructions.
        view = []
        release = False
        for ins in body:
            if "site" in ins and linked.update(ins, obj) == "dec":
                release = True
            if release:
                view.append(ins)
                continue
            if ("site" in ins and not linked.unclassified_access(ins, obj)
                    and (register_only(ins["site"]) or alternative(ins["site"]))):
                continue
            if ins["op"] == "icmp":
                lhs = defs.get(ins["lhs"], {})
                if ins["ty"] == "i1" and lhs.get("op") == "load" and ins["rhs"] == "0":
                    # A loaded i1 can be compared against one.
                    ins = dict(ins, pred={"eq": "ne", "ne": "eq"}.get(ins["pred"], ins["pred"]))
                if ins["pred"] == "ugt" and ins["rhs"].isdigit():
                    bound = int(ins["rhs"])
                    if bound and (bound & (bound + 1)) == 0:
                        # Upper bits nonzero iff the value exceeds a low mask.
                        ins = dict(ins, pred="ne", rhs="0")
            view.append(ins)
        blocks.append((label, view))
    source = dict(source, blocks=blocks)
    if direct := linked.route(source, row, obj, key, events, stores, spills):
        return direct
    if zeros:
        path = linked.route(source, row, obj, key, events, stores + 1, spills)
        if path:
            for b in path[0] + path[1]:
                body = blocks[b][1]
                if any(fused_offset(body[i:i+4]) in zeros for i in range(len(body)-3)):
                    return path
    for start in range(len(events)):
        for short in grouped(events, start, max(widths)):
            path = linked.route(source, row, obj, key, short, stores, spills)
            if not path:
                continue
            # Confirm that the collapsed run belongs to this branch on the
            # selected route. Release guards never consume a search jump.
            pos = 0
            for b in path[0] + path[1]:
                body = blocks[b][1]
                if body[-1]["op"] == "switch":
                    break
                for ins in body:
                    if "site" in ins:
                        pos += bool(linked.update(ins, obj))
                    elif ins["op"] == "call" and ("call", ins["callee"]) in events:
                        pos += 1
                if body[-1]["op"] == "cbr" and b != path[0][-1]:
                    if pos == start and widths[b] > len(events) - len(short):
                        return path
                    pos += 1


def interrupt_site(site):
    """Identify exact flag-save and interrupt templates, including clobbers."""
    if site["callbr"] or site["flags"] != ["sideeffect"] or site["operands"]:
        return
    text = site["text"]
    clobbers = "~{memory},~{dirflag},~{fpsr},~{flags}"
    if text in ("cli", "sti") and site["signature"] == "void" and site["constraints"] == clobbers:
        return text
    if (site["signature"] == "i64" and site["constraints"] == "=r," + clobbers
            and re.fullmatch(r"# [\w.]+\\0A\\09pushf ; pop \$0", text)):
        return "pushf"


def interrupt_view(source):
    """Match each interrupt event in caller order, just like a direct call."""
    blocks = []
    for name, body in source["blocks"]:
        view = []
        for ins in body:
            if "site" in ins and (event := interrupt_site(ins["site"])):
                ins = dict(op="call", callee="\0" + event)
            view.append(ins)
        blocks.append((name, view))
    return dict(source, blocks=blocks)


def scheduled_events(table, pcs, fn, symbols, slot):
    """Follow named tail transfers without pushing another return address."""
    if not pcs or pcs[0] != fn["addr"] or table[pcs[-1]][1][0] != "ret":
        return
    stack, targets, calls, cuts, events, nested = [], [], [], [], [], []
    owner, caller = fn, True
    depth = stores = spills = 0
    zeros = set()
    for k, pc in enumerate(pcs):
        raw, words = table[pc]
        op = words[0]
        lo = owner["addr"]
        end = lo + owner["size"]
        if not lo <= pc < pc + len(raw) <= end:
            return
        if op == "ret":
            if stack:
                owner, caller = stack.pop()
            elif k != len(pcs) - 1:
                return
            continue
        if op in ("jmp", "call"):
            if words[1].startswith("*"):
                return
            addr = int(words[1], 16)
            if op == "jmp" and lo <= addr < end:
                continue
            if addr not in symbols or k + 1 == len(pcs) or pcs[k+1] != addr:
                return
            if op == "call":
                stack.append((owner, caller))
            owner = symbols[addr]
            targets.append(owner)
            calls.append(dict(pc=hex(pc), entry=hex(addr), callee=owner["name"],
                              tail=op == "jmp", held=len(cuts) == 1))
            if caller:
                events.append(("call", owner["name"]))
            caller = False
            continue
        if event := linked.counter_op(raw, pc, slot):
            if caller:
                if depth:
                    return
                cuts.append(k)
                events.append(event)
            else:
                depth += 1 if event == "inc" else -1
                if depth < 0:
                    return
                nested.append(hex(pc))
            continue
        if not caller:
            continue
        if len(cuts) == 2 and k == cuts[1] + 1:
            if op not in ("je", "jne") or (pcs[k+1] == pc + len(raw)) != (op == "je"):
                return
        elif op.startswith("j"):
            if op not in linked.INVERSE:
                return
            events.append(linked.INVERSE[op] if pcs[k+1] == pc + len(raw) else op)
        elif op in ("cli", "sti", "pushf"):
            if op == "pushf" and table[pcs[k+1]][1][0] != "pop":
                return
            events.append(("call", "\0" + op))
        elif op in ("lock", "xchg", "cmpxchg", "xadd"):
            stores += 1
        elif re.fullmatch(r"(mov|inc|dec|add|sub|or|and|xor|neg|not)[bwlq]?", op):
            dst = re.split(r",(?![^()]*\))", words[1])[-1]
            if not dst.startswith("%") or ":" in dst:
                stores += 1
                spills += op.startswith("mov") and dst.endswith("(%rsp)")
                if op == "movq" and (zero := re.fullmatch(r"\$0x0,(0x[0-9a-f]+)\(%\w+\)", words[1])):
                    zeros.add(int(zero[1], 16))
    if len(cuts) == 2 and not stack and not depth and cuts[1] + 2 < len(pcs):
        return cuts, targets, calls, nested, (events, stores, spills, zeros)
