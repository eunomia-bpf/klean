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
    require(addr["op"] == "gep" and addr["base"] == spec["table"] and
            addr["elem"] == "[255 x ptr]" and
            addr["steps"] == [("i64", "0"), ("i64", val(wide))], addr)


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
    require(specs["acquire"]["alloc_chrdev_region"]["args"] == ["@number", "0", "1", "@.str"]
            and specs["release"]["unregister_chrdev_region"]["args"] == ["*@number", "1"],
            "single minor")
    return "\n".join([alloc(fs["alloc_chrdev_region"], spec),
                      release(fs["unregister_chrdev_region"]),
                      find(fs["__unregister_chrdev_region"], spec),
                      "def devices : Device.Protocol := ⟨devAlloc, devRelease, devFind⟩"])
