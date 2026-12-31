"""SSA operands and control flow for the snapshot procfs entry."""
import kernel_flow as flow


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def branch(fn, index, value):
    """Keep true and false successors distinct even when Flow sorts edges."""
    blocks = fn["blocks"]
    labels = ["%" + label for label, _ in blocks]
    term = blocks[index][1][-1]
    require(term["op"] == "cbr" and term["cond"] == value["result"], term)
    return labels.index(term["t"]), labels.index(term["f"])


def val(ins):
    return ins["result"]


def load(ins, base, ty="ptr", align=8):
    require(ins["op"] == "load" and
            ins["raw"] == f"load {ty}, ptr {base}, align {align}", ins)


def test(ins, pred, ty, lhs, rhs):
    require(ins["op"] == "icmp" and ins["pred"] == pred and ins["ty"] == ty and
            ins["lhs"] == lhs and ins["rhs"] == rhs, ins)


def phi(fn, ins, ty, incoming):
    want = [(v, "%" + fn["blocks"][b][0]) for b, v in incoming.items()]
    require(ins["op"] == "phi" and ins["ty"] == ty and
            sorted(ins["incoming"]) == sorted(want), ins)


def call(ins, name, args):
    require(ins["op"] == "call" and ins["callee"] == name and ins["args"] == args, ins)


def blocks(fn):
    return [b for _, b in fn["blocks"]]


def gep(ins, base, offset):
    require(ins["op"] == "gep" and ins["base"] == base and ins["elem"] == "i8" and
            ins["steps"] == [("i64", str(offset))], ins)


def store(ins, value, addr, ty="ptr", align=8):
    require(ins["op"] == "store" and
            ins["raw"] == f"store {ty} {value}, ptr {val(addr)}, align {align}", ins)


def binary(ins, op, lhs, rhs, ty="i16"):
    require(ins["op"] == op and ins["ty"] == ty and ins["lhs"] == val(lhs)
            and ins["rhs"] == str(rhs), ins)


def set_flag(seq, old, addr):
    update, write = seq[:2]
    binary(update, "or", old, update["rhs"])
    store(write, val(update), addr, "i16", 2)
    return int(update["rhs"])


def returned(fn, incoming):
    body = blocks(fn)[-1]
    phi(fn, body[0], "ptr", incoming)
    require(body[-1]["op"] == "ret" and body[-1]["v"] == val(body[0]), body)


def create(functions, spec):
    """Follow the non-null return through all four wrappers and the ops store."""
    f = functions["proc_create"]
    [(invoke, ret)] = blocks(f)
    call(invoke, "proc_create_data", f["pnames"] + ["null"])
    require(ret["op"] == "ret" and ret["v"] == val(invoke), ret)

    f = functions["proc_create_data"]
    name, mode, parent, ops, data = f["pnames"]
    (addr, write, new, null, _), (slot, bind, directory, publish, jump), _ = blocks(f)
    store(write, parent, addr)
    call(new, "proc_create_reg", [name, mode, val(addr), data])
    test(null, "eq", "ptr", val(new), "null")
    require(branch(f, 0, null) == (2, 1) and jump["target"] == "%" + f["blocks"][2][0], f["name"])
    gep(slot, val(new), spec["buffer"]["ops"])
    store(bind, ops, slot)
    load(directory, val(addr))
    call(publish, "proc_register", [val(directory), val(new), "poison"])
    returned(f, {0: "null", 1: val(publish)})

    f = functions["proc_create_reg"]
    name, _, parent, _ = f["pnames"]
    entry, (new, null, _), _, _ = blocks(f)
    mode, mask, regular, _ = entry[-4:]
    binary(mask, "and", mode, -4096)
    test(regular, "eq", "i16", val(mask), "-32768")
    call(new, "__proc_create", [parent, name, val(mode), "1"])
    test(null, "eq", "ptr", val(new), "null")
    require(branch(f, 0, regular) == (1, 3) and branch(f, 1, null) == (3, 2), f["name"])
    returned(f, {0: "null", 1: "null", 2: val(new)})

    f = functions["__proc_create"]
    b = blocks(f)
    cache, alloc, null, _ = b[11]
    load(cache, "@proc_dir_entry_cache")
    call(alloc, "kmem_cache_alloc_noprof", [val(cache), "3520"])
    test(null, "eq", "ptr", val(alloc), "null")
    require(branch(f, 11, null) == (19, 12), null)
    call(b[16][0], "pde_free", [val(alloc)])
    gep(b[17][8], val(alloc), spec["entry"]["mode"])
    store(b[17][9], f["pnames"][2], b[17][8], "i16")
    gep(b[17][12], val(alloc), spec["entry"]["subdir"])
    store(b[17][13], "null", b[17][12])
    addr, old = b[18][:2]
    gep(addr, val(alloc), spec["dispatch"]["flags_offset"])
    load(old, val(addr), "i16", 2)
    returned(f, {i: val(alloc) if i in (17, 18) else "null"
                 for i in (0, 1, 3, 5, 7, 10, 11, 16, 17, 18)})
    return set_flag(b[18][2:], old, addr)


def route(fn, name, spec, guards, extra):
    graph = flow.cfg_of_fn(fn)
    events = spec["entry"]["events"]
    actions = []
    for i, body in enumerate(blocks(fn)):
        for ins in body:
            event = events.get(ins.get("callee"))
            if event in ("lock", "unlock"):
                require(ins["args"] == [spec["entry"]["lock"]], ins)
            if event:
                actions.append((i, event))
            if ins["op"] == "ret":
                actions.append((i, "ret"))
        if i in extra:
            actions.append((i, extra[i]))
    graph["actions"] = actions
    yes = [(i, branch(fn, i, cond)[0]) for i, cond in sorted(guards.items())]
    return flow.lean_cfg(name, graph) + f"\ndef {name} : Entry.Route := ⟨cfg_{name}, {yes}⟩"


def directory(body, mode):
    value, mask, cond, _ = body[-4:]
    load(value, val(mode), "i16")
    binary(mask, "and", value, -4096)
    test(cond, "eq", "i16", val(mask), "16384")
    return cond


def registration(fn, spec):
    layout = spec["entry"]
    parent, entry, _ = fn["pnames"]
    b = blocks(fn)
    ino, alloc, failed, _ = b[0]
    gep(ino, entry, layout["ino"])
    call(alloc, "ida_alloc_range", ["@proc_inum_ida", "0", "268435455", "3264"])
    test(failed, "slt", "i32", val(alloc), "0")
    require(branch(fn, 0, failed) == (58, 1), failed)
    number, write, mode = b[1][:3]
    binary(number, "add", alloc, -268435456, "i32")
    store(write, val(number), ino, "i32", 4)
    gep(mode, entry, layout["mode"])
    guards = {1: directory(b[1], mode), 53: directory(b[53], mode)}

    slot, ops, flags, initial, mask, fops, null, skip, _ = b[2]
    gep(slot, entry, spec["buffer"]["ops"])
    load(ops, val(slot))
    gep(flags, entry, spec["dispatch"]["flags_offset"])
    load(initial, val(flags), "i16", 2)
    binary(mask, "and", initial, 4)
    test(fops, "ne", "i16", val(mask), "0")
    test(null, "eq", "ptr", val(ops), "null")
    require(skip["op"] == "select" and skip["cond"] == val(fops) and
            skip["t"] == "true" and skip["f"] == val(null), skip)
    guards[2] = skip
    word, mask, zero, _ = b[3]
    load(word, val(ops), "i32")
    binary(mask, "and", word, 1, "i32")
    test(zero, "eq", "i32", val(mask), "0")
    guards[3] = zero

    # The null tests for seek and the table are hoisted into earlier blocks.
    empty_tests = [3]  # proc_flags is zero
    for index, source, start, member in (
            (5, 5, 1, "proc_seq_ops"), (7, 7, 0, "proc_show"), (13, 10, 3, "proc_lseek"),
            (15, 15, 1, "proc_poll"), (17, 17, 1, "proc_release"), (19, 19, 1, "proc_mmap"),
            (21, 21, 1, "proc_write_buf"), (24, 24, 1, "proc_read_buf"),
            (28, 28, 1, "proc_ioctl_buf"), (29, 28, 4, "proc_ioctl_args"),
            (30, 30, 0, "proc_nr_ioctl_args")):
        addr, value, empty = b[source][start:start + 3]
        slot = layout["members"].index(member)
        gep(addr, val(ops), 8 * slot)
        ty, rhs = ("i32", "0") if index == 30 else ("ptr", "null")
        load(value, val(addr), ty)
        test(empty, "eq", ty, val(value), rhs)
        guards[index] = empty
        if layout["slots"][slot] == f"{ty} {rhs}":
            empty_tests.append(index)

    # Track the exact incoming flags on the fixture's selected edges.
    old = initial
    for pred, dest in ((3, 5), (7, 10), (14, 15), (15, 17), (17, 19), (19, 21),
                       (21, 24), (24, 28), (31, 34)):
        if pred == 14:
            seek = set_flag(b[14], old, flags)
            old = b[14][0]
        if pred == 31:
            ioctl = set_flag(b[31], old, flags)
            old = b[31][0]
        merged = b[dest][0]
        require(merged["op"] == "phi" and merged["ty"] == "i16" and
                (val(old), "%" + fn["blocks"][pred][0]) in merged["incoming"], merged)
        old = merged

    for i, start, src, bits in ((10, 1, b[10][0], 48), (34, 2, old, 4), (35, 0, old, 8192),
                                (36, 0, old, 1), (39, 2, b[39][1], 48)):
        mask, cond = b[i][start:start + 2]
        binary(mask, "and", src, bits)
        test(cond, "eq", "i16", val(mask), "0")
        guards[i] = cond
    test(b[34][1], "eq", "i16", val(b[1][-3]), "-32768")
    select = b[34][-2]
    require(select["op"] == "select" and select["cond"] == val(b[34][1]) and
            select["t"] == val(guards[34]) and select["f"] == "false", select)
    guards[34] = select
    test(b[36][2], "ugt", "i16", val(old), "16383")
    binary(b[36][3], "and", b[36][2], val(guards[36]), "i1")
    guards[36] = b[36][3]
    gep(b[39][0], entry, spec["dispatch"]["flags_offset"])
    load(b[39][1], val(b[39][0]), "i16", 2)

    _, addr, write, tree = b[44][:4]
    gep(addr, entry, layout["parent"])
    store(write, parent, addr)
    gep(tree, parent, layout["subdir"])
    # Either link into the empty tree or into the last null child slot.
    first, vacant, _ = b[44][4:]
    load(first, val(tree))
    test(vacant, "eq", "ptr", val(first), "null")
    require(branch(fn, 44, vacant) == (53, 45), vacant)
    offset, child, next_node, vacant, _ = b[48]
    cursor = b[49][0]
    phi(fn, offset, "i64", {46: "8", 47: "16", 50: "8"})
    phi(fn, cursor, "ptr", {45: val(first), 48: val(next_node)})
    gep(child, val(cursor), val(offset))
    load(next_node, val(child))
    test(vacant, "eq", "ptr", val(next_node), "null")
    require(branch(fn, 48, vacant) == (52, 49), vacant)
    address, cast, _ = b[52]
    gep(address, val(cursor), val(offset))
    require(cast["op"] == "ptrtoint" and cast["v"] == val(cursor) and cast["to"] == "i64", cast)
    prev, link, node, parent_write, right, clear, write, insert = b[53][:8]
    phi(fn, prev, "i64", {44: "0", 52: val(cast)})
    phi(fn, link, "ptr", {44: val(tree), 52: val(address)})
    gep(node, entry, layout["node"])
    store(parent_write, val(prev), node, "i64")
    gep(right, entry, layout["node"] + 8)
    call(clear, "llvm.memset.p0.i64", [val(right), "0", "16", "false"])
    store(write, val(node), link)
    call(insert, "rb_insert_color", [val(node), val(tree)])
    read, original, release, _ = b[57]
    load(read, val(ino), "i32", 4)
    binary(original, "add", read, 268435456, "i32")
    call(release, "ida_free", ["@proc_inum_ida", val(original)])
    call(b[58][0], "pde_free", [entry])
    returned(fn, {56: entry, 58: "null"})
    extra = {1: "inum", 14: "seek", 31: "ioctl", 56: "entry", 58: "null"}
    return route(fn, "registration", spec, guards, extra), seek, ioctl, empty_tests


def removal(functions, spec):
    f = functions["proc_remove"]
    [entry] = f["pnames"]
    (null, _), (lock, invoke, jump), (ret,) = blocks(f)
    test(null, "eq", "ptr", entry, "null")
    require(branch(f, 0, null) == (2, 1) and jump["target"] == "%" + f["blocks"][2][0]
            and ret["op"] == "ret", f["name"])
    layout = spec["entry"]
    call(lock, "_raw_write_lock", [layout["lock"]])
    call(invoke, "__remove_proc_subtree", [entry])

    f = functions["__remove_proc_subtree"]
    [root] = f["pnames"]
    b = blocks(f)
    node, word, address, empty, _ = b[0]
    gep(node, root, layout["node"])
    load(word, val(node), "i64")
    require(address["op"] == "ptrtoint" and address["v"] == val(node)
            and address["to"] == "i64", address)
    test(empty, "eq", "i64", val(word), val(address))
    addr, flags, mask, removable, _ = b[2]
    gep(addr, root, spec["dispatch"]["flags_offset"])
    load(flags, val(addr), "i16", 2)
    binary(mask, "and", flags, spec["dispatch"]["permanent_mask"])
    test(removable, "eq", "i16", val(mask), "0")
    parent, directory_ptr, tree, erase, clear, mode = b[4][:6]
    gep(parent, root, layout["parent"])
    load(directory_ptr, val(parent))
    gep(tree, val(directory_ptr), layout["subdir"])
    call(erase, "rb_erase", [val(node), val(tree)])
    store(clear, val(address), node, "i64")
    gep(mode, root, layout["mode"])
    current, children, child, leaf, _ = b[7]
    phi(f, current, "ptr", {6: root, 14: val(b[14][0])})
    gep(children, val(current), layout["subdir"])
    load(child, val(children))
    test(leaf, "eq", "ptr", val(child), "null")
    _, _, unlock, rundown, same, _ = b[15]
    call(unlock, "_raw_write_unlock", [layout["lock"]])
    call(rundown, "proc_entry_rundown", [val(current)])
    test(same, "eq", "ptr", val(current), root)
    call(b[17][0], "pde_put", [root])
    result, ret = b[18]
    phi(f, result, "i32", {1: "-2", 3: "-22", 11: "-22", 17: "0"})
    require(ret["op"] == "ret" and ret["v"] == val(result), ret)
    guards = {0: empty, 2: removable, 4: directory(b[4], mode), 7: leaf, 15: same}
    return route(f, "subtree", spec, guards, {}), int(mask["rhs"])


def dispatch_mask(fn, spec):
    """Check the flag tested before entering the first pin loop."""
    addr, flags, mask, zero, _ = blocks(fn)[0][-5:]
    gep(addr, spec["entry_ptr"], spec["flags_offset"])
    load(flags, val(addr), "i16", 2)
    binary(mask, "and", flags, mask["rhs"])
    test(zero, "eq", "i16", val(mask), "0")
    require(branch(fn, 0, zero) == (28, 1), zero)
    return int(mask["rhs"])


def project(functions, spec, dispatch):
    inherited = create(functions, spec)
    registration_graph, seek, ioctl, empty = registration(functions["proc_register"], spec)
    removal_graph, permanent = removal(functions, spec)
    bits = ", ".join(map(str, (inherited, seek, ioctl, dispatch, permanent, empty)))
    return "\n".join([registration_graph, removal_graph, f"def masks : Entry.Layout := ⟨{bits}⟩"])
