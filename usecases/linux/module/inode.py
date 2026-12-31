"""Trace the procfs entry through VFS inode creation, dispatch and release."""
import re

import kernel_extract as llvm
from procfs import (binary, blocks, branch, call, directory, gep, load, node_key, phi,
                    ref_update, require, returned, route, store, test, val)


def tables(text):
    """Resolve each hook by both its constant initializer and its debug member."""
    debug = llvm.DebugFields(text.splitlines())
    for table, ty, index, member, method in (
        ("proc_reg_file_ops", "file_operations", 10, "unlocked_ioctl", "proc_reg_unlocked_ioctl"),
        ("proc_sops", "super_operations", 0, "alloc_inode", "proc_alloc_inode"),
        ("proc_sops", "super_operations", 2, "free_inode", "proc_free_inode"),
    ):
        typename = "%struct." + ty
        match = re.search(rf"^@{table} = .*constant {re.escape(typename)} {{ (.*) }}", text, re.M)
        require(match and llvm.split_top(match[1])[index].strip() == "ptr @" + method, method)
        require(debug.typed_path(typename, [index]) == ([member], 64 * index), member)


def allocation(fn, layout):
    """The procfs allocator returns the embedded inode and clears its PDE slot."""
    [sb] = fn["pnames"]
    (cache, lru, alloc, null, _), init, _ = blocks(fn)
    load(cache, "@proc_inode_cachep")
    gep(lru, sb, 1136)
    call(alloc, "kmem_cache_alloc_lru_noprof", [val(cache), val(lru), "3264"])
    test(null, "eq", "ptr", val(alloc), "null")
    require(branch(fn, 0, null) == (2, 1), null)
    pid, _, _, start, inode, clear, jump = init
    store(pid, "null", alloc)
    gep(start, val(alloc), 16)
    gep(inode, val(alloc), layout["vfs"])
    call(clear, "llvm.memset.p0.i64", [val(start), "0", "56", "false"])
    slot = layout["vfs"] + layout["pde"]
    require(16 <= slot and slot + 8 <= 16 + 56 == layout["vfs"], slot)
    require(jump["target"] == "%" + fn["blocks"][2][0], jump)
    returned(fn, {0: "null", 1: val(inode)})


def dispatch(fn, spec):
    layout = spec["inode"]
    addr, inode, slot, entry = blocks(fn)[0][:4]
    gep(addr, fn["pnames"][0], layout["file_inode"])
    load(inode, val(addr))
    gep(slot, val(inode), layout["pde"])
    load(entry, val(slot))
    require(val(entry) == spec["dispatch"]["entry_ptr"], entry)


def tree_fields(debug, layout):
    for ty, expected in (
        ("proc_dir_entry", {"subdir": (layout["subdir"], 8), "subdir_node": (layout["node"], 24),
                            "name": (layout["name"], 8), "namelen": (layout["namelen"], 1)}),
        ("rb_root", {"rb_node": (0, 8)}),
        ("rb_node", {"rb_right": (8, 8), "rb_left": (16, 8)}),
    ):
        [ref] = debug.named["%struct." + ty]
        fields = {m.get("name"): (pos, size) for pos, size, m in debug.members(ref)}
        for member, (pos, size) in expected.items():
            require(fields[member] == (8 * pos, 8 * size), member)


def search(fn, spec):
    layout = spec["entry"]
    parent, query, length = fn["pnames"]
    start, prepare, loop, second, compare, equal, step, hit, _ = blocks(fn)
    root, first, empty, _ = start
    gep(root, parent, layout["subdir"])
    load(first, val(root))
    test(empty, "eq", "ptr", val(first), "null")
    count, _ = prepare
    # The extractor records nneg as the source token. Check the i32 as well.
    require(count["op"] == "zext" and count["v"] == length and count["to"] == "i64" and
            any(llvm.strip_meta(line) == f"{val(count)} = zext nneg i32 {length} to i64"
                for line in fn["body"]), count)
    cur, slot, byte, wide, longer, _ = loop
    shorter, _ = second
    addr, name, cmp, negative, _ = compare
    same, _ = equal
    offset, child, nxt, vacant, _ = step
    phi(fn, cur, "ptr", {1: val(first), 6: val(nxt)})
    node_key(layout, cur, slot, byte, addr, name, cmp, query, count)
    require(wide["op"] == "zext" and wide["v"] == val(byte) and
            wide["from"] == "i8" and wide["to"] == "i32", wide)
    test(longer, "ugt", "i32", val(wide), length)
    test(shorter, "ult", "i32", val(wide), length)
    test(negative, "slt", "i32", val(cmp), "0")
    test(same, "eq", "i32", val(cmp), "0")
    phi(fn, offset, "i64", {2: "16", 3: "8", 4: "16", 5: "8"})
    gep(child, val(cur), val(offset))
    load(nxt, val(child))
    test(vacant, "eq", "ptr", val(nxt), "null")
    entry, _ = hit
    gep(entry, val(cur), -layout["node"])
    returned(fn, {0: "null", 6: "null", 7: val(entry)})
    guards = {0: empty, 2: longer, 3: shorter, 4: negative, 5: same, 6: vacant}
    return route(fn, "subdir", spec, guards, {4: "compare", 6: "child", 7: "entry"})


def lookup(fn, spec):
    layout = spec["inode"]
    directory_ptr, dentry, parent = fn["pnames"]
    b = blocks(fn)
    lock, addr, name, size, length, found, miss, _ = b[0]
    call(lock, "_raw_read_lock", [spec["entry"]["lock"]])
    gep(addr, dentry, layout["dentry_name"])
    load(name, val(addr))
    gep(size, dentry, layout["dentry_len"])
    load(length, val(size), "i32", 4)
    call(found, "pde_subdir_find", [parent, val(name), val(length)])
    test(miss, "eq", "ptr", val(found), "null")
    ref, old, zero, _ = b[1]
    delta = ref_update(ref, old, val(found), spec["entry"])
    test(zero, "eq", "i32", val(old), "0")
    new, sign, ok, _ = b[2]
    binary(new, "add", old, delta, "i32")
    require(not any(new["flags"].values()), new)
    binary(sign, "or", new, val(old), "i32")
    test(ok, "sgt", "i32", val(sign), "-1")
    reason, warn, _ = b[3]
    phi(fn, reason, "i32", {1: "2", 2: "1"})
    call(warn, "refcount_warn_saturate", [val(ref), val(reason)])
    unlock, addr, sb, inode, failed, _ = b[4]
    for release in (unlock, b[10][0]):
        call(release, "_raw_read_unlock", [spec["entry"]["lock"]])
    gep(addr, directory_ptr, layout["sb"])
    load(sb, val(addr))
    call(inode, "proc_get_inode", [val(sb), val(found)])
    test(failed, "eq", "ptr", val(inode), "null")
    for i in (6, 8, 9):
        if i != 9:
            addr, take, _, _, _, drop = b[i][:-2]
            gep(addr, dentry, layout["dentry_lock"])
            call(take, "_raw_spin_lock", [val(addr)])
            call(drop, "_raw_spin_unlock", [val(addr)])
        ops = "@proc_net_dentry_ops" if i == 6 else "@proc_misc_dentry_ops"
        call(b[i][-2], "d_splice_alias_ops", [val(inode), dentry, ops])
    # Check the entire phi, including both inttoptr constant expressions.
    result, ret = b[11]
    require(result["op"] == "phi" and ret["op"] == "ret" and ret["v"] == val(result), ret)
    incoming = [(i, val(b[i][-2])) for i in (6, 8, 9)]
    incoming += [(10, "inttoptr (i64 -2 to ptr)"), (4, "inttoptr (i64 -12 to ptr)")]
    expected = ", ".join(f"[ {value}, %{fn['blocks'][i][0]} ]" for i, value in incoming)
    [line] = [s for s in fn["body"] if s.strip().startswith(val(result) + " = phi ptr ")]
    require(llvm.strip_meta(line) == f"{val(result)} = phi ptr {expected}", line)
    guards = {0: miss, 1: zero, 2: ok, 4: failed}
    return route(fn, "lookupEntry", spec, guards, {1: "get"}), delta


def install(fn, spec):
    layout = spec["inode"]
    sb, entry = fn["pnames"]
    b = blocks(fn)
    inode, null, _ = b[0]
    call(inode, "new_inode", [sb])
    test(null, "eq", "ptr", val(inode), "null")
    call(b[1][0], "pde_put", [entry])
    ino, word, wide, dest, write, _, slot, save, mode = b[2][4:13]
    gep(ino, entry, spec["entry"]["ino"])
    load(word, val(ino), "i32", 4)
    require(wide["op"] == "zext" and wide["v"] == val(word) and
            wide["from"] == "i32" and wide["to"] == "i64", wide)
    gep(dest, val(inode), layout["ino"])
    store(write, val(wide), dest, "i64")
    gep(slot, val(inode), layout["pde"])
    store(save, entry, slot)
    gep(mode, entry, spec["entry"]["mode"])
    is_dir = directory(b[2], mode)
    mode_word = b[2][-4]
    test(b[5][0], "eq", "i16", val(mode_word), "0")
    store(b[6][0], val(mode_word), inode, "i16")
    read, mask, switch = b[11]
    load(read, val(inode), "i16")
    binary(mask, "and", read, -4096)
    require(switch["op"] == "switch" and switch["ty"] == "i16" and
            switch["v"] == val(mask), switch)
    labels = ["%" + label for label, _ in fn["blocks"]]
    [regular] = [labels.index(dest) for value, dest in switch["cases"] if value == 0x8000]
    addr, flags, mask, standard, _ = b[12][-5:]
    gep(addr, entry, spec["dispatch"]["flags_offset"])
    load(flags, val(addr), "i16", 2)
    binary(mask, "and", flags, 4)
    test(standard, "eq", "i16", val(mask), "0")
    fop, bind, _ = b[14]
    gep(fop, val(inode), layout["fop"])
    store(bind, "@proc_reg_file_ops", fop)
    [ret] = b[18]
    require(ret["op"] == "ret" and ret["v"] == val(inode), ret)
    guards = {0: null, 2: is_dir, 5: b[5][0], 12: standard}
    return route(fn, "installInode", spec, guards, {2: "save", 6: "mode", 14: "fops"}), regular


def destroy(fn, spec):
    [inode] = fn["pnames"]
    first, _, (slot, entry, null, _), (put, _), (cache, release, ret) = blocks(fn)
    gep(first[0], inode, -spec["inode"]["vfs"])
    gep(slot, inode, spec["inode"]["pde"])
    load(entry, val(slot))
    test(null, "eq", "ptr", val(entry), "null")
    call(put, "pde_put", [val(entry)])
    load(cache, "@proc_inode_cachep")
    call(release, "kmem_cache_free", [val(cache), val(first[0])])
    require(ret["op"] == "ret", ret)
    return route(fn, "destroyInode", spec, {2: null}, {})


def project(functions, spec):
    allocation(functions["proc_alloc_inode"], spec["inode"])
    find, delta = lookup(functions["proc_lookup_de"], spec)
    bind, regular = install(functions["proc_get_inode"], spec)
    free = destroy(functions["proc_free_inode"], spec)
    subdir = search(functions["pde_subdir_find"], spec)
    return "\n".join([subdir, find, bind, free, "def vfs : Inode.Protocol := "
                      f"⟨lookupEntry, installInode, destroyInode, {delta}, {regular}⟩"])
