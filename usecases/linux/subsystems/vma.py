"""Project the procfs maps iterator onto the locking protocol in Vma.lean."""
from kernel_extract import emit_insn
from spin import asm, condition
from procfs import binary, blocks, branch, call, gep, load, phi, require, store, test, val

FUNCTIONS = ("m_start", "m_next", "proc_get_vma", "unlock_ctx_vma", "m_stop")


def callbacks(ir):
    for table, show in (("maps", "show_map"), ("smaps", "show_smap")):
        prefix = f"@proc_pid_{table}_op = "
        line, = (s for s in ir.splitlines() if s.startswith(prefix))
        require(line.split(", align")[0] == prefix + "internal constant %struct.seq_operations "
                f"{{ ptr @m_start, ptr @m_stop, ptr @m_next, ptr @{show} }}", line)


def routes(fn):
    """Keep branch polarity and switch multiplicity, including the two cases with one target."""
    labels = ["%" + label for label, _ in fn["blocks"]]
    result = []
    for i, body in enumerate(blocks(fn)):
        end = body[-1]
        if end["op"] == "br":
            targets = [end["target"]]
        elif end["op"] == "cbr":
            targets = [end["t"], end["f"]]
        elif end["op"] == "switch":
            targets = [end["default"], *(t for _, t in end["cases"])]
        else:
            require(end["op"] == "ret" and i == len(labels) - 1, end)
            targets = []
        result.append([labels.index(t) for t in targets])
    return result


def events(fn, expected):
    """Account for the order of calls, assembly and writes in each block."""
    actual = {}
    for n, body in enumerate(blocks(fn)):
        for i in body:
            if i["op"] == "call":
                event = i["callee"]
            elif i["op"] == "call_asm":
                event = i["text"]
            elif i["op"] == "store":
                event = "store"
            else:
                continue
            actual.setdefault(n, []).append(event)
    require(actual == expected, (fn["name"], actual))


def private(fn):
    slot, priv = blocks(fn)[0][:2]
    gep(slot, fn["pnames"][0], 104)
    load(priv, val(slot))
    return val(priv)


def write_position(ins, value, pos):
    require(ins["op"] == "store" and ins["raw"] == f"store i64 {value}, ptr {pos}, align 8", ins)


def flag(fn, n, slot):
    read, bit, _ = blocks(fn)[n][-3:]
    load(read, val(slot), "i8")
    require(bit["op"] == "trunc" and bit["from"] == "i8" and bit["to"] == "i1"
            and bit["v"] == val(read), bit)
    branch(fn, n, bit)


def decrement(slot, update, base, offset):
    gep(slot, base, offset)
    asm(update, XADD, [val(slot), "-1", val(slot)], "=r")
    require(update["sideeffect"] and update["site"]["signature"] == "i32", update)


def task_put(usage, update, owner, cleanup):
    decrement(usage, update, val(owner), 40)
    _, head, defer, _ = cleanup
    gep(head, val(owner), 2008)
    call(defer, "call_rcu", [val(head), "@__put_task_struct_rcu_cb"])


def preempt(ins, op):
    asm(ins, op + " %gs:$0", ["@__preempt_count"] * 2, "=*m")


def mmget(fn, mm):
    """A failed compare-exchange retries with the observed nonzero count."""
    b = blocks(fn)
    users, read, zero, _ = b[3]
    gep(users, val(mm), 112)
    require(read["raw"] == f"load volatile i32, ptr {val(users)}, align 4", read)
    test(zero, "eq", "i32", val(read), "0")
    branch(fn, 3, zero)
    prev, inc, cas, success, bound, assume, bit, _ = b[4]
    seen, lost, _ = b[5]
    phi(fn, prev, "i32", {3: val(read), 5: val(seen)})
    binary(inc, "add", prev, 1, "i32")
    require(not any(inc["flags"].values()) and cas["sideeffect"], cas)
    asm(cas, "lock cmpxchgl $3, $1", [val(users), val(inc), val(users), val(prev)], "={@ccz}")
    for i, field in enumerate((success, seen)):
        require(field["raw"] == f"extractvalue {{ i8, i32 }} {val(cas)}, {i}", field)
    condition(success, bound, assume, bit)
    branch(fn, 4, bit)
    test(lost, "eq", "i32", val(seen), "0")
    branch(fn, 5, lost)


XADD = "lock xaddl $0, $1"
SCHEDULE = ["llvm.read_register.i64", "call preempt_schedule_thunk", "llvm.write_register.i64"]


def start(fn):
    events(fn, {1: ["get_pid_task", "store"], 4: ["lock cmpxchgl $3, $1", "llvm.assume"],
                7: [XADD], 9: ["refcount_warn_saturate"], 10: ["", "call_rcu"], 11: ["store"],
                12: ["incq %gs:$0", "", "store", "store"],
                13: ["store"], 14: ["llvm.memset.p0.i64"] + ["store"] * 9,
                15: ["get_gate_vma"], 16: ["proc_get_vma"], 17: ["store", "get_gate_vma"]})
    b = blocks(fn)
    priv = private(fn)
    inode, addr, pid, task, slot, save, missing, _ = b[1]
    load(inode, priv)
    gep(addr, val(inode), -72)
    load(pid, val(addr))
    call(task, "get_pid_task", [val(pid), "0"])
    gep(slot, priv, 8)
    store(save, val(task), slot)
    test(missing, "eq", "ptr", val(task), "null")
    branch(fn, 1, missing)
    ctx, mm, absent, _ = b[2]
    gep(ctx, priv, 136)
    load(mm, val(ctx))
    test(absent, "eq", "ptr", val(mm), "null")
    branch(fn, 2, absent)
    mmget(fn, mm)
    load(b[6][0], val(slot))
    owner, usage, update = b[7][:3]
    phi(fn, owner, "ptr", {2: val(task), 3: val(task), 6: val(b[6][0])})
    task_put(usage, update, owner, b[10])
    store(b[11][0], "null", slot)
    enter, _, locked, clear, mode, reset, _ = b[12]
    preempt(enter, "incq")
    gep(locked, priv, 152)
    store(clear, "null", locked)
    gep(mode, priv, 144)
    store(reset, "0", mode, "i8")
    last, position, restore, _ = b[13]
    gep(last, priv, 128)
    load(position, val(last), "i64")
    write_position(restore, val(position), fn["pnames"][1])
    init = b[14]
    rvmi, iterator, tree, minimum = init[1:5]
    gep(rvmi, priv, 104)
    gep(iterator, priv, 16)
    gep(tree, val(mm), 64)
    gep(minimum, priv, 48)
    call(init[5], "llvm.memset.p0.i64", [val(minimum), "0", "56", "false"])
    store(init[6], val(tree), iterator)
    for i, offset, ty, value in [(7, 32, "i64", val(init[0])), (9, 24, "i64", val(init[0])),
                                 (11, 56, "i64", "-1"), (13, 88, "i32", "1"),
                                 (15, 40, "ptr", "null"), (18, 112, "ptr", val(iterator)),
                                 (20, 120, "i32", "-1")]:
        gep(init[i], priv, offset)
        store(init[i + 1], value, init[i], ty)
    store(init[17], val(mm), rvmi)
    call(b[15][0], "get_gate_vma", [val(mm)])
    call(b[16][0], "proc_get_vma", fn["pnames"])
    write_position(b[17][0], "-2", fn["pnames"][1])
    call(b[17][1], "get_gate_vma", [val(mm)])


def advance(fn):
    events(fn, {1: ["store"], 2: ["proc_get_vma"], 3: ["store", "get_gate_vma"]})
    b = blocks(fn)
    seq, _, pos = fn["pnames"]
    write_position(b[1][0], "-1", pos)
    call(b[2][0], "proc_get_vma", [seq, pos])
    write_position(b[3][0], "-2", pos)
    _, ctx, mm, gate, _ = b[3]
    gep(ctx, private(fn), 136)
    load(mm, val(ctx))
    call(gate, "get_gate_vma", [val(mm)])


def lookup(fn):
    events(fn, {1: ["mas_find"], 2: ["unlock_ctx_vma", "lock_next_vma"], 3: ["store"],
                4: ["store"], 7: ["", "decq %gs:$0", "llvm.assume"], 8: SCHEDULE,
                9: ["down_read"] + ["store"] * 5, 13: ["store"]})
    b = blocks(fn)
    priv = private(fn)
    mode, ctx, locked, iterator, last, status, node, index, end = b[0][2:-3]
    for field, offset in zip(b[0][2:-3], (144, 136, 152, 16, 128, 88, 40, 24, 32)):
        gep(field, priv, offset)
    flag(fn, 0, mode)
    call(b[1][0], "mas_find", [val(iterator), "-1"])
    rvmi, pos, unlock, take, null, err, either, _ = b[2]
    gep(rvmi, priv, 104)
    load(pos, fn["pnames"][1], "i64")
    call(unlock, "unlock_ctx_vma", [val(ctx)])
    call(take, "lock_next_vma", [val(rvmi), val(pos)])
    test(null, "eq", "ptr", val(take), "null")
    test(err, "ugt", "ptr", val(take), "inttoptr (i64 -4096 to ptr")
    binary(either, "or", null, val(err), "i1")
    branch(fn, 2, either)
    store(b[3][0], val(take), locked)
    result, read, save, _, _ = b[4]
    phi(fn, result, "ptr", {1: val(b[1][0]), 2: val(take), 3: val(take)})
    load(read, fn["pnames"][1], "i64")
    store(save, val(read), last, "i64")
    for n, pred, rhs in [(4, "ugt", "inttoptr (i64 -4096 to ptr"),
                         (5, "eq", "inttoptr (i64 -11 to ptr"), (11, "eq", "null")]:
        test(b[n][-2], pred, "ptr", val(result), rhs)
        branch(fn, n, b[n][-2])
    flag(fn, 6, mode)
    preempt(b[7][1], "decq")
    mm, sem, acquire, reset, clear, first, final, publish, _ = b[9]
    load(mm, val(ctx))
    gep(sem, val(mm), 144)
    call(acquire, "down_read", [val(sem)])
    store(reset, "1", status, "i32")
    store(clear, "null", node)
    store(first, val(read), index, "i64")
    store(final, val(read), end, "i64")
    store(publish, "1", mode, "i8")
    advance_pos, _ = b[10]
    binary(advance_pos, "add", read, 1, "i64")
    vm_end, limit, _ = b[12]
    gep(vm_end, val(result), 8)
    load(limit, val(vm_end), "i64")
    phi(fn, b[13][0], "i64", {10: val(advance_pos), 12: val(limit)})
    write_position(b[13][1], val(b[13][0]), fn["pnames"][1])
    require(b[14][0]["v"] == val(result), b[14])


def drop(fn):
    events(fn, {1: [XADD], 3: ["refcount_warn_saturate"], 4: [""],
                6: ["rcuwait_wake_up"], 7: ["store"]})
    b = blocks(fn)
    slot, vma, empty, _ = b[0]
    gep(slot, fn["pnames"][0], 16)
    load(vma, val(slot))
    test(empty, "eq", "ptr", val(vma), "null")
    branch(fn, 0, empty)
    mm_slot, mm, count, update = b[1][:4]
    gep(mm_slot, val(vma), 16)
    load(mm, val(mm_slot), align=16)
    decrement(count, update, val(vma), 128)
    wait, wake, _ = b[6]
    gep(wait, val(mm), 192)
    call(wake, "rcuwait_wake_up", [val(wait)])
    store(b[7][0], "null", slot)


def stop(fn):
    events(fn, {2: ["up_read", "store"], 3: ["unlock_ctx_vma", "", "decq %gs:$0", "llvm.assume"],
                4: SCHEDULE, 5: ["mmput", XADD], 7: ["refcount_warn_saturate"],
                8: ["", "call_rcu"], 9: ["store"]})
    b = blocks(fn)
    priv = private(fn)
    ctx, mm, slot, task, empty, _ = b[0][2:]
    gep(ctx, priv, 136)
    load(mm, val(ctx))
    gep(slot, priv, 8)
    load(task, val(slot))
    test(empty, "eq", "ptr", val(task), "null")
    branch(fn, 0, empty)
    mode = b[1][0]
    gep(mode, priv, 144)
    flag(fn, 1, mode)
    sem, release, reset, _ = b[2]
    gep(sem, val(mm), 144)
    call(release, "up_read", [val(sem)])
    store(reset, "0", mode, "i8")
    call(b[3][0], "unlock_ctx_vma", [val(ctx)])
    preempt(b[3][2], "decq")
    put, owner, usage, update = b[5][:4]
    call(put, "mmput", [val(mm)])
    load(owner, val(slot))
    task_put(usage, update, owner, b[8])
    store(b[9][0], "null", slot)


def project(functions, out):
    for name, check in zip(FUNCTIONS, (start, advance, lookup, drop, stop)):
        check(functions[name])
    inc = blocks(functions["m_start"])[4][1]
    src, dst = inc["lhs"].removeprefix("%"), val(inc).removeprefix("%")
    tables = ",\n".join(str(routes(functions[name])) for name in FUNCTIONS)
    print(f"""
namespace Linux.Vma
def extracted : Routes := ⟨{tables}⟩
theorem matches_ir : extracted = reviewed := by decide
theorem replay_checked : checked (iterator extracted) inv [] [] = true :=
  matches_ir.symm ▸ iterator_checked
def increment : Stmt := {emit_insn(inc)}
theorem increment_checked (r : Rt) (n pred : Nat)
    (read : r.get "{src}" = some n) (incoming : pred = 3 ∨ pred = 5)
    (attempt : 4 ∈ selectEdge (n == 0) (extracted.start[pred]?.getD []))
    (room : n + 1 < 2^31) :
    0 < n ∧ applyInstr r increment.result increment.body = some (r.set "{dst}" (n + 1)) :=
  mm_increment "{src}" "{dst}" r n pred read incoming attempt room
open Lean in
#eval show CoreM Unit from do
  let audit ← Klean.auditProofModules [`Core, `Vma]
  IO.println audit.summary
  let env ← getEnv
  for p in [``matches_ir, ``replay_checked, ``increment_checked] do
    unless Klean.constantOk env p do throwError "AxiomGate failed for {{p}}"
end Linux.Vma""", file=out)
