"""Conservative AT&T control-flow projection. Keep symbol and label case."""
import re


def inputs(site):
    """Number arguments by constraint, excluding direct results and clobbers."""
    slots = [i for i, c in enumerate(site["constraints"].split(","))
             if c and not c.startswith(("!", "~")) and (not c.startswith("=") or "*" in c)]
    return dict(zip(slots, site["operands"], strict=True))


def tag_word(text):
    """One unsigned 32-bit tag word in canonical ASCII decimal.

    The assembler reads a leading zero as octal, so only `0` or a
    nonzero digit followed by digits can be trusted to name the
    little-endian word the receipt records. Overflow is residual.
    """
    if not re.fullmatch(r"(?:0|[1-9]\d*)", text):
        return None
    value = int(text)
    return value if value < 2**32 else None


def immediate(site, index):
    if site["constraints"].split(",")[index] != "i":
        raise ValueError("nonconstant operand")
    arg = inputs(site)[index]
    match = re.fullmatch(r"i(8|16|32|64) (\d+)", arg)
    if not match or int(match[2]) >= 1 << int(match[1]):
        raise ValueError("invalid immediate")
    return int(match[2])


def direct_call(site, text):
    """Resolve a literal symbol with optional unsigned constant suffix."""
    m = re.fullmatch(r"(?i:callq?)\s+([A-Za-z_.][A-Za-z0-9_.]*)(?:\$\{(\d+):c\})?", text)
    if m and m[1] != ".":
        return m[1] + (str(immediate(site, int(m[2]))) if m[2] else "")


def branch_targets(site):
    labels = [i for i, c in enumerate(site["constraints"].split(",")) if c.startswith("!")]
    successors = site["successors"]
    if (not site["callbr"] or not labels or len(labels) + 1 != len(successors)
            or not all(s.startswith("%") and len(s) > 1 for s in successors)):
        raise ValueError("missing label")
    return {f"${{{i}:l}}": s for i, s in zip(labels, successors[1:])}


def split_sections(text):
    """Collect all executable alternatives, including out-of-line blocks.

    Only numeric local labels, NOP padding and non-executable integer tables
    may accompany the code. No arbitrary macros, section switches or bytes.
    Relocation and patch selection are external. Every body is mandatory.
    """
    sections = [[]]
    stack = [sections[0]]
    for line in text.splitlines():
        for item in line.split("#", 1)[0].split(";"):
            item = item.strip()
            if not item:
                continue
            if m := re.match(r"(\d+):\s*", item):
                if stack[-1] is not None:
                    stack[-1].append(m[1] + ":")
                item = item[m.end():]
                if not item:
                    continue
            if m := re.fullmatch(r'\.pushsection\s+[\w.]+,\s*"(ax|aM|M|a)"(?:,\s*@progbits,\s*\d+)?', item):
                if m[1] == "ax":
                    sections.append([])
                    stack.append(sections[-1])
                else:
                    stack.append(None)
            elif item == ".popsection" and len(stack) > 1:
                stack.pop()
            elif stack[-1] is None:
                if not re.fullmatch(r"\.(?:byte|4byte|long|balign)\s+[-+ *().,\d$:{}fbcl]+", item):
                    raise ValueError("unknown data")
            elif re.fullmatch(r"\.skip\s+[-+ *()\d>fb]+,\s*0x90", item):
                continue
            elif item.startswith("."):
                raise ValueError("unknown directive")
            else:
                stack[-1].append(item)
    if len(stack) != 1:
        raise ValueError("unbalanced section")
    return sections


def operations(section):
    return [x for x in section if not re.fullmatch(r"\d+:", x)]


def branch_paths(site, text):
    """Each path ends at a declared successor. Never infer a return edge."""
    labels = branch_targets(site)
    fall = site["successors"][0]
    sections = split_sections(text)
    paths = []
    for section in sections:
        ops = operations(section)
        if not ops:
            paths.append(([], [fall]))
        elif len(ops) == 1 and (m := re.fullmatch(r"(jmp|jne|jnz|je|jz)\s+(\S+)", ops[0])):
            op = {"jnz": "jne", "jz": "je"}.get(m[1], m[1])
            if m[2] in labels:
                paths.append(([op], [labels[m[2]]] + ([] if op == "jmp" else [fall])))
            elif (op == "jmp" and re.fullmatch(r"\d+f", m[2]) and section is sections[0]
                  and sum(s.count(m[2][:-1] + ":") for s in sections) == 1
                  and any(s and s[0] == m[2][:-1] + ":" for s in sections[1:])):
                target = next(i for i, s in enumerate(sections) if s and s[0] == m[2][:-1] + ":")
                paths.append(([op], [target]))
            else:
                raise ValueError("unknown jump")
        elif len(ops) == 3:
            test = re.fullmatch(r"testb\s+\$(\d+),\s*\$\{(\d+):a\}", ops[0])
            taken = re.fullmatch(r"(?:jne|jnz)\s+(\S+)", ops[1])
            other = re.fullmatch(r"jmp\s+(\S+)", ops[2])
            if not (test and taken and other and site["constraints"].split(",")[int(test[2])] == "i"
                    and inputs(site)[int(test[2])].startswith("ptr ")):
                raise ValueError("unknown test")
            value = immediate(site, int(test[1]))
            if value > 255:
                raise ValueError("byte range")
            paths.append(([f"testb ${value}, 256", "jne", "jmp"], [labels[taken[1]], labels[other[1]]]))
        else:
            raise ValueError("unknown block")
    if not any(ops for ops, _ in paths):
        raise ValueError("no control transfer")
    return paths


def integer_table(text):
    """Recognize a trailing non-executable table with a local data macro.

    Check containment only. Register numbering, relocation and interpretation
    of the table belong to the external handler and assembler.
    """
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if (len(lines) < 3 or lines[-1] != ".popsection" or not re.fullmatch(
            r'\.pushsection\s+[\w.]+,\s*"(?:aM|a)"(?:,\s*@progbits,\s*\d+)?', lines[0])):
        return False
    stack, macro = [], None
    for line in lines[1:-1]:
        if re.fullmatch(r"\.(?:long|balign)\s+[-+ *().,\dfb]+", line):
            continue
        if not stack:
            if macro is None and (m := re.fullmatch(r"\.macro\s+(\w+)\s+(?:\w+:req[ ,]*)+", line)):
                macro = m[1]
                stack.append(".endm")
            elif macro and line == ".purgem " + macro:
                macro = None
            elif not (macro and re.fullmatch(macro + r"\s+\w+=\$0,\s*\w+=\d+", line)):
                return False
        elif line == stack[-1]:
            stack.pop()
        elif re.fullmatch(r"\.irp\s+\w+(?:,\w+)+", line):
            stack.append(".endr")
        elif re.fullmatch(r"\.ifc\s+\\\w+,\s*%\\\w+|\.if\s+\(\.\w+\s*!=\s*\d+\)", line):
            stack.append(".endif")
        elif not re.fullmatch(r'\.(?:set|long)\s+[-+ (),.\\<\w]+|\.error\s+"[\w :]+"', line):
            return False
    return not stack and macro is None


def local_fixup(text):
    """One labelled instruction whose recovery entry is the next instruction.

    The single record names the instruction and the label right after it.
    Return the instruction, table section and either the numeric tag or the
    error register with its tag expression. The handler is not interpreted.
    """
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if len(lines) < 8:
        return None
    code, after, section, align, origin, dest, *body, end = lines
    insn = re.fullmatch(r"(\d+):\s*(\S.*)", code)
    label = re.fullmatch(r"(\d+):", after)
    table = re.fullmatch(r'\.pushsection\s+([\w.]+),\s*"aM",\s*@progbits,\s*12', section)
    if not insn or not label or label[1] == insn[1] or not table or end != ".popsection":
        return None
    if (not re.fullmatch(r"\.balign\s+4", align)
            or not re.fullmatch(rf"\.long\s+\({insn[1]}b\)\s*-\s*\.", origin)
            or not re.fullmatch(rf"\.long\s+\({label[1]}b\)\s*-\s*\.", dest)):
        return None
    if len(body) == 1 and (value := re.fullmatch(r"\.long\s+(\S+)", body[0])):
        if (tag := tag_word(value[1])) is not None:
            return insn[2], table[1], tag, None
    calls = [i for i, line in enumerate(body) if re.match(r"\w+\s+reg=", line)]
    if len(calls) != 1:
        return None
    call = re.fullmatch(
        r"(\w+)\s+reg=\$(\d+),\s*type=\((\d+\s*\$\|\s*\(\(-?\d+\)\s*<<\s*16\))\)", body[calls[0]])
    if not call:
        return None
    # Validate the surrounding macro with its register and tag abstracted.
    body[calls[0]] = f"{call[1]} reg=$0, type=0"
    if not integer_table("\n".join([section, *body, end])):
        return None
    return insn[2], table[1], " ".join(call[3].replace("$|", "|").split()), int(call[2])


def relative_fixup(text):
    """Match one labelled instruction and a pair of relative references.

    Keep the data section and tag for the consumer. Their meaning and
    the handler's use of the record are separate platform obligations.
    """
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if len(lines) != 7:
        return None
    code, section, align, origin, dest, tag, end = lines
    insn = re.fullmatch(r"(\d+):\s*(mov[bwlq]\s+.+)", code)
    table = re.fullmatch(r'\.pushsection\s+([\w.]+),\s*"aM",\s*@progbits,\s*12', section)
    if not insn or not table or end != ".popsection":
        return None
    here = re.fullmatch(r"\.long\s+\((\d+)b\)\s*-\s*\.", origin)
    target = re.fullmatch(r"\.long\s+\((\$\{\d+:l\})\)\s*-\s*\.", dest)
    value = re.fullmatch(r"\.long\s+(\S+)", tag)
    if (not re.fullmatch(r"\.balign\s+4", align) or not here or here[1] != insn[1]
            or not target or not value or (tag_word(value[1]) is None)):
        return None
    return insn[2], table[1], target[1], tag_word(value[1])
