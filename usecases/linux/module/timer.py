"""Project the timer base handoff, callback interval and synchronous shutdown."""
import kernel_extract as llvm
import kernel_flow as flow
from procfs import binary, blocks, branch, call, gep, load, phi, require, store, test, val


def fields(debug, layout, *, kernel):
    """Use debug offsets directly. The base type has an extra LLVM padding slot."""
    def member(ref, name, offset, width):
        [(pos, bits, field)] = [m for m in debug.members(ref) if m[2].get("name") == name]
        require((pos, bits) == (8 * offset, width), name)
        return debug.unwrap(field["baseType"])

    [timer] = debug.named["%struct.timer_list"]
    entry = member(timer, "entry", 0, 128)
    member(entry, "next", 0, 64)
    member(entry, "pprev", layout["pprev"], 64)
    member(timer, "function", layout["function"], 64)
    member(timer, "flags", layout["flags"], 32)
    if kernel:
        [base] = debug.named["%struct.timer_base"]
        member(base, "lock", 0, 32)
        pointer = member(base, "running_timer", layout["running"], 64)
        require(debug.node(pointer)["baseType"] == timer, "running_timer type")


def volatile_read(ins, addr, ty="ptr"):
    require(ins["op"] == "load" and
            ins["raw"] == f"load volatile {ty}, ptr {val(addr)}, align 8", ins)


def link(ins, addr, value):
    require(ins["op"] == "store" and
            ins["raw"] == f"store volatile ptr {value}, ptr {val(addr)}, align 8", ins)


def returns(ret, value):
    require(ret["op"] == "ret" and ret["v"] == val(value), ret)


def route(fn, name, actions, guards):
    graph = flow.cfg_of_fn(fn)
    graph["actions"] = actions
    yes = [(i, branch(fn, i, cond)[0]) for i, cond in guards.items()]
    return flow.lean_cfg(name, graph) + f"\ndef {name} : Entry.Route := ⟨cfg_{name}, {yes}⟩"


def setup(fn, layout):
    timer, callback = fn["pnames"][:2]
    [body] = blocks(fn)
    prev, clear, slot, write = body[:4]
    gep(prev, timer, layout["pprev"])
    store(clear, "null", prev)
    gep(slot, timer, layout["function"])
    store(write, callback, slot)


def base_lock(fn, layout):
    timer, flags = fn["pnames"]
    (addr, _), (old, mask, stable, _), acquire, (drop, _), _, (ret,) = blocks(fn)
    gep(addr, timer, layout["flags"])
    volatile_read(old, addr, "i32")
    binary(mask, "and", old, layout["migration_mask"], "i32")
    test(stable, "eq", "i32", val(mask), "0")
    base, lock, save, new, same, _ = acquire[-6:]
    call(lock, "_raw_spin_lock_irqsave", [val(base)])
    require(save["raw"] == f"store i64 {val(lock)}, ptr {flags}, align 8", save)
    load(new, val(addr), "i32")
    test(same, "eq", "i32", val(new), val(old))
    call(drop, "_raw_spin_unlock_irqrestore", [val(base), val(lock)])
    returns(ret, base)
    require(branch(fn, 1, stable) == (2, 4) and branch(fn, 2, same) == (5, 3), fn["name"])
    graph = flow.cfg_of_fn(fn)
    graph["actions"] = [(2, "acq:spinlock"), (3, "rel:spinlock"), (5, "ret")]
    return flow.lean_cfg("timerBase", graph)


def deletion(wrapper, fn):
    [timer] = wrapper["pnames"]
    [(invoke, ret)] = blocks(wrapper)
    call(invoke, fn["name"], [timer, "true"])
    returns(ret, invoke)
    first, retry, (result, ret) = blocks(fn)
    require(retry[0]["op"] == "call_asm" and retry[0]["text"] == "pause", retry)
    targets = []
    for i, (_, attempt, negative, _) in enumerate((first, retry)):
        call(attempt, "__try_to_del_timer_sync", fn["pnames"])
        test(negative, "slt", "i32", val(attempt), "0")
        targets.append(branch(fn, i, negative))
    phi(fn, result, "i32", {0: val(first[1]), 1: val(retry[1])})
    returns(ret, result)
    return targets


def attempt(fn, layout):
    timer, shutdown = fn["pnames"]
    start, (detach, _), (slot, clear, _), end = blocks(fn)
    flags, _, _, base, running, current, same, _ = start
    call(base, "lock_timer_base", [timer, val(flags)])
    gep(running, val(base), layout["running"])
    load(current, val(running))
    test(same, "eq", "ptr", val(current), timer)
    call(detach, "detach_if_pending", [timer, val(base), "true"])
    gep(slot, timer, layout["function"])
    store(clear, "null", slot)
    result, saved, unlock, _, ret = end
    phi(fn, result, "i32", {0: "-1", 1: val(detach), 2: val(detach)})
    load(saved, val(flags), "i64")
    call(unlock, "_raw_spin_unlock_irqrestore", [val(base), val(saved)])
    returns(ret, result)
    return route(fn, "timerTry", [(0, "lock"), (1, "detach"), (2, "disable"), (3, "unlock")],
                 {0: same, 1: {"result": shutdown}})


def detach(fn, layout):
    timer, _, clear = fn["pnames"]
    b = blocks(fn)
    prev, old, empty, _ = b[0][-4:]
    gep(prev, timer, layout["pprev"])
    volatile_read(old, prev)
    test(empty, "eq", "ptr", val(old), "null")
    nxt, last, _ = b[1][-3:]
    load(nxt, timer)
    test(last, "eq", "ptr", val(nxt), "null")
    link(b[2][0], old, val(nxt))
    link(b[4][0], old, "null")
    # The singleton bucket case reloads both links after updating the bitmap.
    again, dest, write, null, _ = b[5][-5:]
    load(again, timer)
    load(dest, val(prev))
    link(write, dest, val(again))
    test(null, "eq", "ptr", val(again), "null")
    before, after, slot, update, _ = b[6]
    phi(fn, before, "ptr", {2: val(old), 5: val(dest)})
    phi(fn, after, "ptr", {2: val(nxt), 5: val(again)})
    gep(slot, val(after), layout["pprev"])
    link(update, slot, val(before))
    link(b[8][0], prev, "null")
    result, ret = b[10]
    phi(fn, result, "i32", {0: "0", 9: "1"})
    returns(ret, result)
    return route(fn, "timerDetach", [(2, "unlink"), (4, "unlink"), (5, "unlink"),
                 (8, "clear"), (9, "one")], {0: empty, 7: {"result": clear}})


def expiry(fn, invoke, layout):
    b = blocks(fn)
    base = b[0][3]
    call(b[1][0], "_raw_spin_lock_irq", [val(base)])
    running, current, idle, _ = b[1][-4:]
    gep(running, val(base), layout["running"])
    load(current, val(running))
    test(idle, "eq", "ptr", val(current), "null")
    require(branch(fn, 1, idle) == (2, 31), idle)
    head, first, empty, _ = b[22][-4:]
    forget, more, done, _ = b[29]
    for i, read, cond in ((22, first, empty), (29, more, done)):
        volatile_read(read, head)
        test(cond, "eq", "ptr", val(read), "null")
        require(branch(fn, i, cond) == (30, 23), cond)
    timer, mark, nxt, prev, old, write, last, _ = b[23]
    phi(fn, timer, "ptr", {22: val(first), 29: val(more)})
    store(mark, val(timer), running)
    load(nxt, val(timer))
    gep(prev, val(timer), layout["pprev"])
    load(old, val(prev))
    link(write, old, val(nxt))
    test(last, "eq", "ptr", val(nxt), "null")
    require(branch(fn, 23, last) == (25, 24), last)
    gep(b[24][0], val(nxt), layout["pprev"])
    link(b[24][1], b[24][0], val(old))
    clear, _, slot, func, null, _ = b[25]
    link(clear, prev, "null")
    gep(slot, val(timer), layout["function"])
    load(func, val(slot))
    test(null, "eq", "ptr", val(func), "null")
    flags, word, mask, normal, _ = b[26]
    gep(flags, val(timer), layout["flags"])
    load(word, val(flags), "i32")
    binary(mask, "and", word, layout["irqsafe_mask"], "i32")
    test(normal, "eq", "i32", val(mask), "0")
    require(branch(fn, 26, normal) == (28, 27), normal)
    for i, suffix in ((27, ""), (28, "_irq")):
        unlock, callback, lock, _ = b[i]
        call(unlock, "_raw_spin_unlock" + suffix, [val(base)])
        call(callback, invoke["name"], [val(timer), val(func)])
        call(lock, "_raw_spin_lock" + suffix, [val(base)])
    timer_arg, target = invoke["pnames"]
    call(blocks(invoke)[0][2], "indirect", [timer_arg])
    require(any(llvm.strip_meta(line) == f"tail call void {target}(ptr noundef {timer_arg})"
                for line in invoke["body"]), target)
    store(forget, "null", running)
    call(b[31][1], "_raw_spin_unlock_irq", [val(base)])
    # Retain the entire softirq graph for Flow. Stop the single-expiry walk
    # at the common cleanup block before the next head is read.
    actions = [(1, "acq:spinlock"), (23, "mark"), (23, "unlink"), (25, "clear")]
    for i in (27, 28):
        actions.extend([(i, "rel:spinlock"), (i, "invoke"), (i, "acq:spinlock")])
    actions.extend([(29, "forget"), (31, "rel:spinlock"), (32, "ret")])
    return route(fn, "timerExpiry", actions, {25: null})


def project(functions, layout):
    setup(functions["timer_init_key"], layout)
    first, retry = deletion(functions["timer_shutdown_sync"], functions["__timer_delete_sync"])
    return "\n".join([base_lock(functions["lock_timer_base"], layout),
                      attempt(functions["__try_to_del_timer_sync"], layout),
                      detach(functions["detach_if_pending"], layout),
                      expiry(functions["run_timer_softirq"], functions["call_timer_fn"], layout),
                      "def timers : Timer.Protocol := "
                      f"⟨cfg_timerBase, timerTry, timerDetach, timerExpiry, {first}, {retry}⟩"])
