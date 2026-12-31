"""Follow a single this_cpu_ptr result through the pinned x86 lock probes."""


def capture(ops, spec, name):
    read, add, cast = ops
    site = read["site"]
    if (site["text"] != spec["read_offset"] or site["signature"] != "i64" or
            site["flags"] or site["constraints"].split(",")[:2] != ["=r", "*m"] or
            read["args"] != [spec["offset"]] or not read["result"]):
        raise ValueError(f"{name}: wrong CPU offset")
    # read_val stops before the closing parenthesis of a constant expression.
    base = f"ptrtoint (ptr {spec['slot']} to i64"
    if (add["ty"] != "i64" or add["lhs"] != read["result"] or add["rhs"] != base or
            not add["result"] or cast["from"] != "i64" or cast["to"] != "ptr" or
            cast["v"] != add["result"] or not cast["result"]):
        raise ValueError(f"{name}: wrong slot address")
    return cast["result"]


def extract(fn, spec, resources, smp):
    name = fn["name"]
    probe = spec["probes"][name]
    params = dict(zip(fn["pnames"], probe["params"], strict=True))
    if len(fn["blocks"]) != 1 or fn["blocks"][0][1][-1]["op"] != "ret":
        raise ValueError(f"{name}: expected a single returning block")
    ops = iter(fn["blocks"][0][1][:-1])
    trace = []
    slot = None if smp else spec["slot"]
    pins = set()
    live = lost = False
    for event in probe["trace"]:
        if event == "capture":
            if smp:
                address = [next(ops, {}) for _ in range(3)]
                if [i.get("op") for i in address] != ["call_asm", "add", "inttoptr"]:
                    raise ValueError(f"{name}: expected CPU offset and slot address")
                slot = capture(address, spec, name)
                live = True
                lost = not pins
                trace.append(event)
            continue
        call = next(ops, {})
        if call.get("op") != "call":
            raise ValueError(f"{name}: expected call for {event}")
        if event == "use":
            if not slot or call["callee"] != spec["use"] or call["args"] != [slot]:
                raise ValueError(f"{name}: wrong slot operand")
            live = False
        else:
            action, kind = event.split(":")
            rule = resources[kind]
            acquire = action == "acq"
            args = call["args"]
            # Task-local migration control has no lock operand.
            matches = not args if rule.get("no_args") else (
                len(args) == 1 and params.get(args[0]) == kind)
            if (action not in ("acq", "rel") or acquire == (kind in pins) or
                    kind not in spec["pins"] or not matches or
                    call["callee"] != rule["acquire" if acquire else "release"]):
                raise ValueError(f"{name}: wrong pinning lock for {event}")
            if acquire:
                if rule.get("may_sleep"):
                    trace.append("sleep")
                pins.add(kind)
            else:
                pins.remove(kind)
                if live and not pins:
                    lost = True
        trace.append(event)
    if pins or live or next(ops, None) is not None:
        raise ValueError(f"{name}: incomplete slot trace")
    return dict(trace=trace, pin_lost=lost)
