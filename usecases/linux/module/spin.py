"""Follow the x86 IRQ flags and zero flags through the two exported lock helpers."""
from procfs import blocks, call, require, returns, test, trace_route, val


def asm(ins, text, args, output):
    require(ins["op"] == "call_asm" and ins["text"] == text and ins["args"] == args and
            ins["site"]["constraints"].split(",")[0] == output, ins)


def condition(byte, bound, assume, bit):
    test(bound, "ult", "i8", val(byte), "2")
    call(assume, "llvm.assume", [val(bound)])
    require(bit["op"] == "trunc" and bit["v"] == val(byte) and
            bit["from"] == "i8" and bit["to"] == "i1", bit)


def acquire(fn, spec):
    [lock] = fn["pnames"]
    entry, (old, slow, _), (ret,) = blocks(fn)
    saved, cli, inc, _, cas, zero, bound, assume, bit, _ = entry
    asm(saved, spec["save"], [], "=r")
    asm(cli, "cli", [], "~{memory}")
    asm(inc, "incq %gs:$0", [spec["counter"]] * 2, "=*m")
    asm(cas, "lock cmpxchgl $3, $1", [lock, "1", lock, "0"], "={@ccz}")
    for i, field in enumerate((zero, old)):
        require(field["raw"] == f"extractvalue {{ i8, i32 }} {val(cas)}, {i}", field)
    condition(zero, bound, assume, bit)
    call(slow, spec["slow"], [lock, val(old)])
    returns(ret, saved)
    actions = [(0, "save"), (0, "cli"), (0, "inc"), (0, "cas"), (1, "slow"), (2, "saved")]
    return trace_route(fn, "spinSave", actions, {0: bit})


def release(fn, spec, rsp):
    lock, flags = fn["pnames"]
    entry, (sti, _), dec_block, schedule, (ret,) = blocks(fn)
    _, unlock, mask, disabled, _ = entry
    require(unlock["raw"] == f"store volatile i8 0, ptr {lock}, align 4", unlock)
    require(mask["op"] == "and" and mask["ty"] == "i64" and mask["lhs"] == flags, mask)
    test(disabled, "eq", "i64", val(mask), "0")
    asm(sti, "sti", [], "~{memory}")
    _, dec, bound, assume, bit, _ = dec_block
    asm(dec, "decq %gs:$0", [spec["counter"]] * 2, "=*m")
    require(dec["site"]["constraints"].split(",")[1] == "={@cce}", dec)
    condition(dec, bound, assume, bit)
    read, thunk, write, _ = schedule
    call(read, "llvm.read_register.i64", [rsp])
    asm(thunk, "call preempt_schedule_thunk", [val(read)], "={rsp}")
    call(write, "llvm.write_register.i64", [rsp, val(thunk)])
    require(ret["op"] == "ret", ret)
    actions = [(0, "unlock"), (1, "sti"), (2, "dec"), (3, "preempt"), (4, "ret")]
    restore = trace_route(fn, "spinRestore", actions, {0: disabled, 2: bit})
    return restore, int(mask["rhs"])


def project(functions, spec, rsp):
    save = acquire(functions["_raw_spin_lock_irqsave"], spec)
    restore, mask = release(functions["_raw_spin_unlock_irqrestore"], spec, rsp)
    return "\n".join([save, restore, f"def irq : Spin.Protocol := ⟨spinSave, spinRestore, {mask}⟩"])
