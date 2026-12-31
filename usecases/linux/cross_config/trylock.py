"""Check the two x86 trylock_irqsave layouts and follow each feasible arm."""


def paths(fn, pack, rt):
    spec = pack["trylock"]
    name = fn["name"]
    kind = spec["probes"][name]
    save = not (rt and kind == "plain")
    rule = pack["irqsave"] if save else pack["preempt_rt"]["resources"]["plain"]
    attempt = spec["acquire" if save else "acquire_rt_plain"]
    lock, = fn["pnames"]
    blocks = fn["blocks"]
    labels = ["%" + label for label, _ in blocks]

    def require(test, where):
        if not test:
            raise ValueError(f"{name}: unexpected {where}")

    def block(index, *ops):
        ins = blocks[index][1]
        require([i["op"] for i in ins] == list(ops), f"operations in block {index}")
        return ins

    def branch(cmp, term, ty, value, zero, nonzero):
        require(value and cmp["ty"] == ty and cmp["pred"] == "eq" and
                cmp["lhs"] == value and cmp["rhs"] == "0" and
                term["cond"] == cmp["result"], "zero test")
        require((term["t"], term["f"]) == (labels[zero], labels[nonzero]), "branch direction")

    hit, end = (3, 4) if save else (1, 2)
    require(len(labels) == len(set(labels)) == end + 1, "block layout")
    restore = [lock]
    if save:
        flags, cli, take, cmp, term = block(0, "call_asm", "call_asm", "call", "icmp", "cbr")
        site = flags["site"]
        require(flags["result"] and site["text"] == spec["save_flags"] and
                site["signature"] == "i64" and site["flags"] == ["sideeffect"] and
                site["constraints"].startswith("=r,") and "memory" in site["clobbers"]
                and not flags["args"], "flags save")
        restore.append(flags["result"])
        require(cli["site"]["kind"] == pack["resources"]["irq"]["acquire"], "IRQ disable")
        mask, test, jump = block(1, "and", "icmp", "cbr")
        require(mask["ty"] == "i64" and mask["lhs"] == flags["result"] and
                mask["rhs"] == str(spec["interrupt_flag"]), "saved IF test")
        branch(test, jump, "i64", mask["result"], end, 2)
        sti, done = block(2, "call_asm", "br")
        require(sti["site"]["kind"] == pack["resources"]["irq"]["release"] and
                done["target"] == labels[end], "failure restore")
    else:
        take, cmp, term = block(0, "call", "icmp", "cbr")
    require(take["callee"] == attempt and take["args"] == [lock], "trylock")
    branch(cmp, term, "i32", take["result"], 1 if save else end, hit)
    guard, drop, done = block(hit, "call", "call", "br")
    require(pack["requires"].get(guard["callee"]) == "irq" and not guard["args"], "IRQ guard")
    require(drop["callee"] == rule["release"] and drop["args"] == restore and
            done["target"] == labels[end], "success restore")
    block(end, "ret")

    # Only a successful try acquires the lock. On failure the saved IF bit
    # selects whether to execute sti. The RT ordinary pair has no IRQ effect.
    held = ["acq:" + kind, "requires:irq", "rel:" + kind]
    for masked in (False, True):
        yield masked, True, [0, hit, end], ["acq:irq", *held, "rel:irq"] if save else held
        if not save:
            yield masked, False, [0, end], []
        elif masked:
            yield masked, False, [0, 1, end], ["mask:irq"]
        else:
            yield masked, False, [0, 1, 2, end], ["mask:irq", "enable:irq"]
