"""Project publication, traversal and unregistration on the reboot chain."""
import kernel_extract as llvm
from procfs import (binary, blocks, call, gep, indirect_call, load, phi, require, returns, store,
                    test, trace_route, val)
from timer import link, volatile_read


def fields(debug, spec, *, kernel):
    def check(ty, name, offset, width):
        [ref] = debug.named["%struct." + ty]
        [field] = [(pos, bits) for pos, bits, m in debug.members(ref) if m.get("name") == name]
        require(field == (8 * offset, width), name)

    check("notifier_block", "notifier_call", 0, 64)
    check("notifier_block", "next", spec["next"], 64)
    if kernel:
        check("blocking_notifier_head", "rwsem", 0, 256)
        check("blocking_notifier_head", "head", spec["head"], 64)


def wrappers(fs, chain):
    for op in ("register", "unregister"):
        fn = fs[op + "_reboot_notifier"]
        [(invoke, ret)] = blocks(fn)
        call(invoke, "blocking_notifier_chain_" + op, [chain, *fn["pnames"]])
        returns(ret, invoke)
    for name in ("kernel_restart_prepare", "kernel_shutdown_prepare"):
        [dispatch] = [ins for b in blocks(fs[name]) for ins in b
                      if ins.get("callee") == "blocking_notifier_call_chain"]
        require(dispatch["args"][0] == chain, dispatch)
    fn = fs["blocking_notifier_chain_register"]
    [(invoke, ret)] = blocks(fn)
    call(invoke, "__blocking_notifier_chain_register", [*fn["pnames"], "false"])
    returns(ret, invoke)


def writer(fn, spec, start):
    b = blocks(fn)
    chain = fn["pnames"][0]
    state, boot, _ = b[0]
    load(state, "@system_state", "i32", 4)
    test(boot, "eq", "i32", val(state), "0")
    take, head, first, empty, _ = b[start]
    call(take, "down_write", [chain])
    gep(head, chain, spec["head"])
    load(first, val(head))
    test(empty, "eq", "ptr", val(first), "null")
    call(b[-2][1], "up_write", [chain])
    returns(b[-1][1], b[-1][0])
    return b, boot, head, first, empty


def register(fn, spec):
    _, node, unique = fn["pnames"]
    b, boot, head, first, empty = writer(fn, spec, 2)
    cur, slot, same, _ = b[4]
    equal, conflict, _ = b[6]
    addr, nxt, end, _ = b[7]
    phi(fn, cur, "ptr", {3: val(first), 7: val(nxt)})
    phi(fn, slot, "ptr", {3: val(head), 7: val(addr)})
    test(same, "eq", "ptr", val(cur), node)
    binary(conflict, "and", equal, unique, "i1")
    gep(addr, val(cur), spec["next"])
    load(nxt, val(addr))
    test(end, "eq", "ptr", val(nxt), "null")
    dest, old, after, save, _, publish, _ = b[8]
    phi(fn, dest, "ptr", {2: val(head), 5: val(slot), 7: val(addr)})
    phi(fn, old, "ptr", {2: "null", 5: val(cur), 7: "null"})
    gep(after, node, spec["next"])
    store(save, val(old), after)
    link(publish, dest, node)
    phi(fn, b[9][0], "i32", {8: "0", 4: "-17", 6: "-16"})
    phi(fn, b[10][0], "i32", {1: val(b[1][1]), 9: val(b[9][0])})
    actions = [(2, "write"), (8, "saveNext"), (8, "publish"), (9, "unlock")]
    return trace_route(fn, "hookAdd", actions, {0: boot, 2: empty, 4: same, 6: conflict, 7: end})


def unregister(fn, spec):
    _, node = fn["pnames"]
    b, boot, head, first, empty = writer(fn, spec, 7)
    test(b[8][0], "eq", "ptr", val(first), node)
    cur, addr, nxt, end, _ = b[9]
    phi(fn, cur, "ptr", {8: val(first), 10: val(nxt)})
    gep(addr, val(cur), spec["next"])
    load(nxt, val(addr))
    test(end, "eq", "ptr", val(nxt), "null")
    test(b[10][0], "eq", "ptr", val(nxt), node)
    gep(b[11][0], val(cur), spec["next"])
    dest, after, successor, _, splice, _ = b[12]
    phi(fn, dest, "ptr", {8: val(head), 11: val(b[11][0])})
    gep(after, node, spec["next"])
    load(successor, val(after))
    link(splice, dest, val(successor))
    phi(fn, b[13][0], "i32", {12: "0", 7: "-2", 9: "-2"})
    phi(fn, b[14][0], "i32", {13: val(b[13][0]), 6: "0", 1: "-2", 3: "-2"})
    actions = [(7, "write"), (12, "unlink"), (13, "unlock")]
    guards = {0: boot, 7: empty, 8: b[8][0], 9: end, 10: b[10][0]}
    return trace_route(fn, "hookDrop", actions, guards)


def dispatch(fn, spec):
    chain, event, data = fn["pnames"]
    b = blocks(fn)
    head, peek, empty, _ = b[0]
    gep(head, chain, spec["head"])
    volatile_read(peek, head)
    test(empty, "eq", "ptr", val(peek), "null")
    take, first, null, _ = b[1]
    call(take, "down_read", [chain])
    volatile_read(first, head)
    test(null, "eq", "ptr", val(first), "null")
    _, node, addr, nxt, target, invoke = b[3][:6]
    phi(fn, node, "ptr", {1: val(first), 2: val(nxt)})
    gep(addr, val(node), spec["next"])
    volatile_read(nxt, addr)
    load(target, val(node))
    indirect_call(invoke, val(target), [val(node), event, data])
    require(any(f"call i32 {val(target)}(" in llvm.strip_meta(line) for line in fn["body"]), target)
    call(b[4][1], "up_read", [chain])
    actions = [(0, "peek"), (1, "acq:read"), (1, "reload"), (3, "invoke"),
               (4, "rel:read"), (5, "ret")]
    return trace_route(fn, "hookRead", actions, {0: empty, 1: null})


def project(fs, spec):
    wrappers(fs, spec["chain"])
    return "\n".join([register(fs["__blocking_notifier_chain_register"], spec),
                      unregister(fs["blocking_notifier_chain_unregister"], spec),
                      dispatch(fs["blocking_notifier_call_chain"], spec),
                      "def hooks : Hook.Protocol := ⟨hookAdd, hookDrop, hookRead⟩"])
