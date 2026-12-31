"""Lower fixed-width accesses to byte ranges on distinct declared live objects."""

import re

import extract


def accesses(fn, objects):
    """Track direct and constant byte-offset uses in the entry block only."""
    limits = dict(objects)
    for name, lengths in limits.items():
        if (not isinstance(lengths, list) or len(lengths) != 3
                or any(type(n) is not int or n < 0 for n in lengths)
                or max(lengths[1:]) > lengths[0] or not lengths[0]):
            raise ValueError(f"{name}: expected [size, initialized, exported] byte counts")
    aliases = {arg: (f"arg:{i}", 0) for i, arg in enumerate(fn["pnames"])
               if fn["ptypes"][i] == "ptr"}
    uses = {}
    for index, (_, block) in enumerate(fn["blocks"]):
        for ins in block:
            op = ins["op"]
            if op in ("atomicrmw", "cmpxchg", "inttoptr", "ptrtoint", "addrspacecast"):
                raise ValueError(f"unsupported buffer operation {op}")
            if op not in ("load", "store", "gep", "alloca"):
                if op in ("call", "call_asm") and any(a in aliases for a in ins["args"]):
                    raise ValueError("buffer passed to a call")
                continue
            if index:
                raise ValueError("conditional buffer access")
            if op == "alloca":
                match = re.fullmatch(r"alloca i([1-9]\d*)(?:, align \d+)?", ins["raw"])
                if not match:
                    raise ValueError("expected a fixed scalar allocation")
                slot = ins["result"]
                aliases[slot] = (slot, 0)
                limits[slot] = [(int(match[1]) + 7) // 8, 0, 0]
                continue
            if op == "gep":
                if (ins["elem"] != "i8" or len(ins["steps"]) != 1 or
                        not re.fullmatch(r"\d+", ins["steps"][0][1])):
                    raise ValueError("expected a constant nonnegative byte offset")
                base = ins["base"]
                name, offset = aliases.get(base, (base, 0))
                aliases[ins["result"]] = (name, offset + int(ins["steps"][0][1]))
                continue
            raw = ins["raw"]
            pointer = re.fullmatch(rf"load ptr, ptr (@{extract.SYMBOL})(?:, align \d+)?", raw)
            if pointer:
                aliases[ins["result"]] = ("*" + pointer[1], 0)
                continue
            match = re.fullmatch(rf"(load|store) i([1-9]\d*)( [^,]+)?, ptr "
                                 rf"([%@]{extract.SYMBOL})(?:, align \d+)?", raw)
            if not match or bool(match[3]) != (op == "store"):
                raise ValueError(f"unsupported buffer access {raw}")
            name, offset = aliases.get(match[4], (match[4], 0))
            if name not in limits:
                raise ValueError(f"no buffer contract for {name}")
            width = (int(match[2]) + 7) // 8
            uses.setdefault(name, []).append((op == "store", offset, width))
    if not uses or set(uses) != set(limits):
        raise ValueError("missing accesses for declared objects")
    return limits, uses


def certificates(fn, objects, start):
    limits, uses = accesses(fn, objects)
    parts = []
    for i, (name, ops) in enumerate(uses.items(), start):
        size, initial, output = limits[name]
        events = ", ".join(f"{{ write := {str(w).lower()}, offset := {ofs}, width := {width} }}"
                           for w, ofs, width in ops)
        parts.append(f"theorem cert_{i} : Klean.Llvm.Buffer.Safe {size} {output} "
                     f"(fun i => decide (i < {initial})) [{events}] :=\n"
                     f"  Klean.Llvm.Buffer.check_sound (by decide +kernel)\n")
    return parts, uses
