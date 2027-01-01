"""Render a projected machine prefix as a kernel-checked region certificate."""

import hashlib
import json
import tomllib


def natural(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer")
    return n


def physical(n):
    if natural(n) >= 2**64:
        raise ValueError("physical address exceeds 64 bits")
    return n


def ordering(order, choices):
    if order not in choices:
        raise ValueError(f"unsupported ordering {order!r}")


def label(row, single):
    """Keep the exact fields of the byte semantics. Never truncate a wider store."""
    if not isinstance(row, list) or len(row) < 2:
        raise ValueError("expected an event and CPU")
    kind, cpu, *fields = row
    natural(cpu)
    if single is not None and single != cpu:
        raise ValueError("event on another CPU under sequential ordering")
    if kind in ("irqDeliver", "irqReturn"):
        vector, = fields
        return f".vis (.{kind} {cpu} {natural(vector)})"
    if kind == "fence":
        order, = fields
        ordering(order, ("compilerBarrier", "acquire", "release", "acqRel",
                         "seqCst", "smpMb", "hwFence", "mfence", "dmaWmb"))
        return f".vis (.fence {cpu} .{order})"
    if kind == "memWrite":
        domain, addr, width, value, order = fields
        if domain not in ("normal", "atomic"):
            raise ValueError("expected a normal or atomic write")
        ordering(order, ("none",) if domain == "normal" else ("relaxed", "release", "seqCst"))
        head, values = f".memWrite {cpu} .{domain}", [value]
    elif kind == "atomicRMW":
        addr, width, old, new, order = fields
        ordering(order, ("locked", "relaxed", "acquire", "release", "acqRel", "seqCst"))
        head, values = f".atomicRMW {cpu}", [old, new]
    else:
        raise ValueError(f"unknown projected event {kind!r}")
    if natural(width) != 1 or any(natural(v) > 255 for v in values):
        raise ValueError("expected a byte transaction")
    return f".vis ({head} {physical(addr)} 1 {' '.join(map(str, values))} .{order})"


def certificate(pack, simulation, index):
    spec = tomllib.loads(pack.read_text())
    profile = spec["profile"]
    fields = {"profile", "base", "size", "trace"}
    single = None
    if profile == "sequential":
        fields.add("cpu")
        single = natural(spec["cpu"])
        memory = f"(.sequential {single})"
    elif profile in ("sc", "x86Tso", "device"):
        memory = f".{profile}"
    else:
        raise ValueError("unknown memory profile")
    if set(spec) != fields or not isinstance(spec["trace"], str) or not spec["trace"]:
        raise ValueError("expected profile, physical base, size and trace path")
    base, size = physical(spec["base"]), natural(spec["size"])
    if not size or base + size > 2**64:
        raise ValueError("empty or wrapping physical region")
    data = (pack.parent / spec["trace"]).read_bytes()
    rows = json.loads(data)
    if not isinstance(rows, list):
        raise ValueError("expected a JSON array of projected events")
    events = ",\n  ".join(label(row, single) for row in rows)
    code = (f"def retirementPrefix : Solver.Core.Trace := [\n  {events}]\n"
            f"theorem cert_{index} : RegionRefinement pairedBodies {memory} "
            f"⟨{base}, {size}⟩ retirementPrefix :=\n"
            f"  region_refinement cert_{simulation} (by decide +kernel)\n")
    return code, dict(spec, events=len(rows), trace_sha256=hashlib.sha256(data).hexdigest(),
                      property="empty-service-stacks-and-drained-region", coverage="LocallyCertified")
