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


def label(row, single, extended=False, io=False):
    """Keep the exact fields of the byte semantics. Never truncate a wider store."""
    if not isinstance(row, list) or len(row) < 2:
        raise ValueError("expected an event and CPU or device")
    kind, actor, *fields = row
    natural(actor)
    if extended and kind in ("irqRaise", "dmaCompletion"):
        identifier, = fields
        return f".vis (.{kind} {actor} {natural(identifier)})"
    if extended and kind in ("dmaRead", "dmaWrite"):
        iova, pa, width = fields
        if natural(width) != 1:
            raise ValueError("expected a byte transaction")
        return f".vis (.{kind} {actor} {physical(iova)} {physical(pa)} 1)"
    cpu = actor
    if single is not None and single != cpu:
        raise ValueError("event on another CPU under sequential ordering")
    if io and kind in ("mmioWrite", "mmioRead", "portOut"):
        if kind == "portOut":
            port, width, value = fields
            if natural(port) >= 2**16:
                raise ValueError("port exceeds 16 bits")
            address = str(port)
        else:
            device, register, width, value = fields
            address = f"{natural(device)} {physical(register)}"
        if not 1 <= natural(width) <= 8 or natural(value) >= 1 << (8 * width):
            raise ValueError("invalid I/O width or value")
        return f".vis (.{kind} {cpu} {address} {width} {value})"
    if kind in ("irqDeliver", "irqReturn"):
        vector, = fields
        return f".vis (.{kind} {cpu} {natural(vector)})"
    if kind == "fence":
        order, = fields
        ordering(order, ("compilerBarrier", "acquire", "release", "acqRel",
                         "seqCst", "smpMb", "hwFence", "mfence", "dmaWmb", "dmaRmb"))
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
    vectors = spec.get("vectors")
    if "vectors" in spec:
        fields.add("vectors")
        if not isinstance(vectors, list) or not vectors:
            raise ValueError("expected a nonempty list of interrupt vectors")
        vectors = [natural(v) for v in vectors]
        if len(set(vectors)) != len(vectors):
            raise ValueError("duplicate interrupt vector")
    readbacks = spec.get("readbacks")
    if "readbacks" in spec:
        fields.add("readbacks")
        if vectors is None or not isinstance(readbacks, list) or not readbacks:
            raise ValueError("readbacks requires vectors and nonempty device/register pairs")
        targets = {}
        for pair in readbacks:
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError("expected a device and readback address")
            device, register = pair
            if natural(device) in targets:
                raise ValueError("duplicate readback device")
            targets[device] = physical(register)
    if set(spec) != fields or not isinstance(spec["trace"], str) or not spec["trace"]:
        raise ValueError("expected profile, physical base, size and trace path")
    base, size = physical(spec["base"]), natural(spec["size"])
    if not size or base + size > 2**64:
        raise ValueError("empty or wrapping physical region")
    data = (pack.parent / spec["trace"]).read_bytes()
    rows = json.loads(data)
    if not isinstance(rows, list):
        raise ValueError("expected a JSON array of projected events")
    events = ",\n  ".join(label(row, single, vectors is not None, readbacks is not None)
                           for row in rows)
    target = f"pairedBodies {memory} ⟨{base}, {size}⟩"
    if vectors is None:
        claim = f"RegionRefinement (view := stmtView) {target}"
        proof = "region_refinement"
        scope = "empty-service-stacks-and-drained-region"
    else:
        claim = f"ReclamationRefinement (view := stmtView) {target} {vectors}"
        proof = "reclamation_refinement"
        scope = "quiet-vectors-and-drained-unpinned-region"
    if readbacks is None:
        code = f"def retirementPrefix : Solver.Core.Trace := [\n  {events}]\n"
    else:
        code = (f"def ioPrefix : Solver.Core.Trace := [\n  {events}]\n"
                "def retirementPrefix := ioPrefix.filter Solver.Machine.Memory.Region.observed\n")
    code += (f"theorem cert_{index} : {claim} retirementPrefix :=\n"
             f"  {proof} cert_{simulation} (by decide +kernel)\n")
    if readbacks is not None:
        code += (f"theorem cert_{index+1} : ReadbackRefinement (view := stmtView) {target} {vectors} "
                 f"{list(targets.items())} ioPrefix :=\n"
                 f"  readback_refinement cert_{simulation} cert_{index} (by decide +kernel)\n")
    report = dict(spec, events=len(rows), trace_sha256=hashlib.sha256(data).hexdigest(),
                  property=scope, coverage="LocallyCertified")
    return code, report, index + 1 + int(readbacks is not None)
