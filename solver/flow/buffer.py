"""Lower fixed-width accesses to byte ranges on distinct declared live objects."""

import extract


def _digits(text):
    return bool(text) and all("0" <= c <= "9" for c in text)


def _symbol(text, pos):
    """Parse one LLVM symbol at pos: a quoted name or a bare name."""
    if pos >= len(text):
        return None
    if text[pos] == '"':
        out, i = [], pos + 1
        while i < len(text):
            if text[i] == "\\" and i + 1 < len(text):
                out.append(text[i:i + 2])
                i += 2
            elif text[i] == '"':
                return "".join(out), i + 1
            else:
                out.append(text[i])
                i += 1
        return None
    i = pos
    while i < len(text) and (text[i].isalnum() or text[i] in "_.$-"):
        i += 1
    return (text[pos:i], i) if i > pos else None


def _align_suffix(text):
    """Consume an optional trailing `, align N`; return True if valid."""
    if not text:
        return True
    if not text.startswith(", align "):
        return False
    return _digits(text[len(", align "):])


def _int_type(text):
    if len(text) > 1 and text[0] == "i" and text[1] != "0" and _digits(text[1:]):
        return int(text[1:])
    return None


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
                head, _, tail = ins["raw"].partition(", ")
                width = _int_type(head[len("alloca "):]) if head.startswith("alloca ") else None
                if width is None or (tail and not (tail.startswith("align ") and _digits(tail[6:]))):
                    raise ValueError("expected a fixed scalar allocation")
                slot = ins["result"]
                aliases[slot] = (slot, 0)
                limits[slot] = [(width + 7) // 8, 0, 0]
                continue
            if op == "gep":
                if (ins["elem"] != "i8" or len(ins["steps"]) != 1 or
                        not _digits(ins["steps"][0][1])):
                    raise ValueError("expected a constant nonnegative byte offset")
                base = ins["base"]
                name, offset = aliases.get(base, (base, 0))
                aliases[ins["result"]] = (name, offset + int(ins["steps"][0][1]))
                continue
            raw = ins["raw"]
            pointer = None
            if raw.startswith("load ptr, ptr "):
                rest = raw[len("load ptr, ptr "):]
                parsed = _symbol(rest, 0)
                if parsed and _align_suffix(rest[parsed[1]:]):
                    pointer = rest[:parsed[1]]
            if pointer is not None:
                aliases[ins["result"]] = ("*" + pointer, 0)
                continue
            head, sep, tail = raw.partition(", ptr ")
            fields = head.split(" ", 2)
            width = _int_type(fields[1]) if len(fields) >= 2 and fields[0] in ("load", "store") else None
            value = fields[2] if len(fields) == 3 else None
            name = None
            if sep and width is not None and tail[:1] in ("%", "@"):
                parsed = _symbol(tail, 1)
                if parsed and _align_suffix(tail[parsed[1]:]):
                    name = tail[:parsed[1]]
            if name is None or bool(value) != (op == "store"):
                raise ValueError(f"unsupported buffer access {raw}")
            name, offset = aliases.get(name, (name, 0))
            if name not in limits:
                raise ValueError(f"no buffer contract for {name}")
            width = (width + 7) // 8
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
