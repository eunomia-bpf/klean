"""Project the single-minor reservation and its matching bucket splice."""
from procfs import (binary, blocks, call, gep, load, phi, require, returns, store,
                    test, trace_route, val)


def fields(debug, spec):
    [ref] = debug.named["%struct.char_device_struct"]
    members = {m["name"]: (pos, size) for pos, size, m in debug.members(ref)}
    require(members["next"] == (0, 64), "bucket link")
    for name in ("major", "baseminor", "minorct"):
        require(members[name] == (8 * spec[name], 32), name)


def read(spec, field, node, addr, value):
    gep(addr, val(node), spec[field])
    load(value, val(addr), "i32", 4 if field == "baseminor" else 8)


def cast(ins, op, x, src, dst):
    require(ins["op"] == op and ins["v"] == val(x) and
            ins["from"] == src and ins["to"] == dst, ins)


def bucket(spec, major, rem, wide, addr):
    binary(rem, "urem", major, 255, "i32")
    cast(wide, "zext", rem, "nneg", "i64")
    table(spec, wide, addr)


def table(spec, wide, addr):
    require(addr["op"] == "gep" and addr["base"] == spec["table"] and
            addr["elem"] == "[255 x ptr]" and
            addr["steps"] == [("i64", "0"), ("i64", val(wide))], addr)


def candidates(fn, spec, b):
    """Follow both countdowns through the phi selecting the new major."""
    low, wide, addr, head, empty, _ = b[6]
    dec, again, _ = b[7]
    phi(fn, low, "i32", {5: "254", 7: val(dec)})
    cast(wide, "zext", low, "nneg", "i64")
    table(spec, wide, addr)
    load(head, val(addr))
    test(empty, "eq", "ptr", val(head), "null")
    binary(dec, "add", low, -1, "i32")
    test(again, "ugt", "i32", val(low), "234")
    high, rem, wide, addr, _ = b[8]
    sub, retry, _ = b[11]
    phi(fn, high, "i32", {7: "511", 11: val(sub)})
    bucket(spec, high, rem, wide, addr)
    link, cur, done, _ = b[9]
    phi(fn, link, "ptr", {8: val(addr), 10: val(cur)})
    load(cur, val(link))
    test(done, "eq", "ptr", val(cur), "null")
    field, major, same, _ = b[10]
    read(spec, "major", cur, field, major)
    test(same, "eq", "i32", val(major), val(high))
    binary(sub, "add", high, -1, "i32")
    test(retry, "ugt", "i32", val(high), "384")
    chosen, negative, _ = b[12]
    phi(fn, chosen, "i32", {6: val(low), 9: val(high)})
    test(negative, "slt", "i32", val(chosen), "0")
    errno, _, sign, error, _ = b[13]
    phi(fn, errno, "i32", {11: "-16", 12: val(chosen)})
    cast(sign, "sext", errno, "i32", "i64")
    cast(error, "inttoptr", sign, "i64", "ptr")
    return {6: empty, 7: again, 9: done, 10: same, 11: retry, 12: negative}


def publish(fn, spec, b, node):
    original, first, count, name = fn["pnames"]
    major, rem, wide, head, start, empty, _ = b[14]
    phi(fn, major, "i32", {5: original, 12: val(b[12][0])})
    bucket(spec, major, rem, wide, head)
    load(start, val(head))
    test(empty, "eq", "ptr", val(start), "null")
    cur, prev, field, value, below, _ = b[15]
    nxt, done, _ = b[19]
    phi(fn, cur, "ptr", {14: val(start), 19: val(nxt)})
    phi(fn, prev, "ptr", {14: "null", 19: val(cur)})
    read(spec, "major", cur, field, value)
    test(below, "ult", "i32", val(value), val(major))
    above, _ = b[16]
    test(above, "ugt", "i32", val(value), val(major))
    base, low, size, length, end, overlap, _ = b[17]
    read(spec, "baseminor", cur, base, low)
    read(spec, "minorct", cur, size, length)
    binary(end, "add", length, val(low), "i32")
    test(overlap, "ugt", "i32", val(end), first)
    stop, conflict, _ = b[18]
    binary(stop, "add", {"result": count}, first, "i32")
    test(conflict, "ult", "i32", val(low), val(stop))
    load(nxt, val(cur))
    test(done, "eq", "ptr", val(nxt), "null")
    pred, succ, a, x, c, y, d, z, field, copy, front, _ = b[20]
    phi(fn, pred, "ptr", {14: "null", 16: val(prev), 18: val(prev), 19: val(cur)})
    phi(fn, succ, "ptr", {14: "null", 16: val(cur), 18: val(cur), 19: "null"})
    for dest, write, key, value, align in [(a, x, "major", val(major), 8),
            (c, y, "baseminor", first, 4), (d, z, "minorct", count, 8)]:
        gep(dest, val(node), spec[key])
        store(write, value, dest, "i32", align)
    gep(field, val(node), 20)
    call(copy, "sized_strscpy", [val(field), name, "64"])
    test(front, "eq", "ptr", val(pred), "null")
    save, insert, _ = b[21]
    store(save, val(succ), node)
    store(insert, val(node), head)
    after, save, insert, _ = b[22]
    load(after, val(pred))
    store(save, val(after), node)
    store(insert, val(node), pred)
    return {14: empty, 15: below, 16: above, 17: overlap, 18: conflict, 19: done, 20: front}


def reserve(fn, spec):
    major, first, count, _ = fn["pnames"]
    b = blocks(fn)
    test(b[0][0], "ugt", "i32", major, "511")
    room, invalid, _ = b[2]
    binary(room, "sub", {"result": "1048576"}, first, "i32")
    test(invalid, "ult", "i32", val(room), count)
    cache, node, oom, _ = b[4]
    load(cache, "getelementptr inbounds (i8, ptr @kmalloc_caches, i64 8)")
    call(node, "__kmalloc_cache_noprof", [val(cache), "3520", "96"])
    test(oom, "eq", "ptr", val(node), "null")
    lock, dynamic, _ = b[5]
    call(lock, "mutex_lock", [spec["lock"]])
    test(dynamic, "eq", "i32", major, "0")
    guards = candidates(fn, spec, b)
    guards.update(publish(fn, spec, b, node))
    cleanup, result, unlock, null, err, skip, _ = b[23]
    phi(fn, cleanup, "ptr", {13: val(node), 18: val(node), 21: "null", 22: "null"})
    # The extractor strips the closing parenthesis of inttoptr constants.
    phi(fn, result, "ptr", {13: val(b[13][3]), 18: "inttoptr (i64 -16 to ptr",
                            21: val(node), 22: val(node)})
    call(unlock, "mutex_unlock", [spec["lock"]])
    test(null, "eq", "ptr", val(cleanup), "null")
    test(err, "ugt", "ptr", val(cleanup), "inttoptr (i64 -4096 to ptr")
    binary(skip, "or", null, val(err), "i1")
    call(b[24][0], "kfree", [val(cleanup)])
    final, ret = b[25]
    phi(fn, final, "ptr", {1: "inttoptr (i64 -22 to ptr", 3: "inttoptr (i64 -22 to ptr",
                           4: "inttoptr (i64 -12 to ptr", 23: val(result), 24: val(result)})
    returns(ret, final)
    actions = [(5, "alloc"), (5, "lock"), (20, "init"), (21, "saveNext"), (21, "publish"),
               (22, "saveNext"), (22, "publish"), (23, "unlock"), (24, "free")]
    guards.update({0: b[0][0], 2: invalid, 4: oom, 5: dynamic, 23: skip})
    return trace_route(fn, "devReserve", actions, guards)


def alloc(fn, spec):
    out, first, count, name = fn["pnames"]
    (node, err, _), (integer, errno, _), ok, (status, ret) = blocks(fn)
    call(node, "__register_chrdev_region", ["0", first, count, name])
    test(err, "ugt", "ptr", val(node), "inttoptr (i64 -4096 to ptr")
    cast(integer, "ptrtoint", node, "ptr", "i64")
    cast(errno, "trunc", integer, "i64", "i32")
    a, major, high, b, low, dev, save, _ = ok
    read(spec, "major", node, a, major)
    binary(high, "shl", major, 20, "i32")
    read(spec, "baseminor", node, b, low)
    binary(dev, "or", high, val(low), "i32")
    store(save, val(dev), {"result": out}, "i32", 4)
    phi(fn, status, "i32", {1: val(errno), 2: "0"})
    returns(ret, status)
    return trace_route(fn, "devAlloc", [(0, "register"), (1, "errno"), (2, "save")], {0: err})


def release(fn):
    start, count = fn["pnames"]
    (stop, enter, _), body, (ret,) = blocks(fn)
    binary(stop, "add", {"result": count}, start, "i32")
    test(enter, "ugt", "i32", val(stop), start)
    n, major, high, top, end, low, size, node, free, retry, _ = body
    phi(fn, n, "i32", {0: start, 1: val(end)})
    binary(major, "lshr", n, 20, "i32")
    binary(high, "and", n, -1048576, "i32")
    binary(top, "add", high, 1048576, "i32")
    call(end, "llvm.umin.i32", [val(top), val(stop)])
    binary(low, "and", n, 1048575, "i32")
    binary(size, "sub", end, val(n), "i32")
    call(node, "__unregister_chrdev_region", [val(major), val(low), val(size)])
    call(free, "kfree", [val(node)])
    test(retry, "ult", "i32", val(top), val(stop))
    require(ret["op"] == "ret" and ret["v"] is None, ret)
    return trace_route(fn, "devRelease", [(1, "unregister"), (1, "free")], {0: enter, 1: retry})


def find(fn, spec):
    major, first, count = fn["pnames"]
    b = blocks(fn)
    rem, lock, wide, head, initial, empty, _ = b[0]
    bucket(spec, {"result": major}, rem, wide, head)
    call(lock, "mutex_lock", [spec["lock"]])
    load(initial, val(head))
    test(empty, "eq", "ptr", val(initial), "null")
    node, slot, *check = b[1]
    nxt, end, _ = b[4]
    phi(fn, node, "ptr", {0: val(initial), 4: val(nxt)})
    phi(fn, slot, "ptr", {0: val(head), 4: val(node)})
    guards = {0: empty, 4: end}
    for i, (field, arg, (addr, value, equal, _)) in enumerate([
            ("major", major, check), ("baseminor", first, b[2]), ("minorct", count, b[3])], 1):
        read(spec, field, node, addr, value)
        test(equal, "eq", "i32", val(value), arg)
        guards[i] = equal
    load(nxt, val(node))
    test(end, "eq", "ptr", val(nxt), "null")
    successor, splice, _ = b[5]
    load(successor, val(node))
    store(splice, val(successor), slot)
    result, unlock, ret = b[6]
    phi(fn, result, "ptr", {0: "null", 4: "null", 5: val(node)})
    call(unlock, "mutex_unlock", [spec["lock"]])
    returns(ret, result)
    return trace_route(fn, "devFind", [(0, "lock"), (5, "splice"), (6, "unlock")], guards)


def project(fs, specs):
    spec = specs["device"]
    acquire = specs["acquire"]["alloc_chrdev_region"]
    release_rule = specs["release"]["unregister_chrdev_region"]
    require(acquire["kind"] == release_rule["kind"] == "dev" and acquire["success"] == "zero"
            and acquire["args"] == ["@number", "0", "1", "@.str"]
            and release_rule["args"] == ["*@number", "1"],
            "single minor")
    return "\n".join([reserve(fs["__register_chrdev_region"], spec),
                      alloc(fs["alloc_chrdev_region"], spec),
                      release(fs["unregister_chrdev_region"]),
                      find(fs["__unregister_chrdev_region"], spec),
                      "def devices : Device.Protocol := ⟨devReserve, devAlloc, devRelease, devFind⟩"])
