"""Conservative AT&T control-flow projection. Keep symbol and label case."""


def decimal(text):
    return text.isascii() and text.isdecimal()


def word(text):
    return bool(text) and all(c.isalnum() or c == "_" for c in text)


def split_op(text):
    """Split one mnemonic/directive from its argument string."""
    parts = text.split(None, 1)
    return (parts[0] if parts else "", parts[1] if len(parts) == 2 else "")


def binary(text, *, space_before=False):
    op, args = split_op(text)
    left, comma, right = args.partition(",")
    if not comma or "," in right or (not space_before and left != left.rstrip()):
        return "", "", ""
    return op, left.rstrip(), right.lstrip()


def placeholder(token, prefixes="$%"):
    """LLVM positional operand or braced operand with a single view."""
    if not token or token[0] not in prefixes:
        return None
    if decimal(token[1:]):
        return int(token[1:]), None
    if token[1:2] == "{" and token.endswith("}"):
        index, _, view = token[2:-1].partition(":")
        if decimal(index) and len(view) == 1 and view.isascii() and view.isalpha():
            return int(index), view


def position(token, view=None):
    parsed = placeholder(token, "$")
    if parsed and parsed[1] == view:
        return parsed[0]


def symbol(text, extra=""):
    return (bool(text) and text.isascii() and (text[0].isalpha() or text[0] in "_." + extra)
            and all(c.isalnum() or c in "_." + extra for c in text))


def inputs(site):
    """Number arguments by constraint, excluding direct results and clobbers."""
    slots = [i for i, c in enumerate(site["constraints"].split(","))
             if c and not c.startswith(("!", "~")) and (not c.startswith("=") or "*" in c)]
    return dict(zip(slots, site["operands"], strict=True))


def tag_word(text):
    """A canonical ASCII decimal word. Leading zeroes imply octal in assembly."""
    if not decimal(text) or len(text) > 10 or (len(text) > 1 and text.startswith("0")):
        return None
    value = int(text)
    return value if value < 2**32 else None


def immediate(site, index):
    if site["constraints"].split(",")[index] != "i":
        raise ValueError("nonconstant operand")
    ty, _, value = inputs(site)[index].partition(" ")
    if ty not in ("i8", "i16", "i32", "i64") or not decimal(value) or int(value) >= 1 << int(ty[1:]):
        raise ValueError("invalid immediate")
    return int(value)


def direct_call(site, text):
    """Resolve a literal symbol with optional unsigned constant suffix."""
    op, args = split_op(text)
    name, dollar, suffix = args.partition("$")
    if op.lower() in ("call", "callq") and name != "." and symbol(name):
        if not dollar:
            return name
        if (index := position(dollar + suffix, "c")) is not None:
            return name + str(immediate(site, index))


def branch_targets(site):
    labels = [i for i, c in enumerate(site["constraints"].split(",")) if c.startswith("!")]
    successors = site["successors"]
    if (not site["callbr"] or not labels or len(labels) + 1 != len(successors)
            or not all(s.startswith("%") and len(s) > 1 for s in successors)):
        raise ValueError("missing label")
    return {f"${{{i}:l}}": s for i, s in zip(labels, successors[1:])}


def labelled(text):
    label, colon, rest = text.partition(":")
    if colon and decimal(label):
        return label, rest.lstrip()
    return None, text


def section_header(line):
    directive, args = split_op(line)
    fields = [x.lstrip() for x in args.split(",")]
    if (directive == ".pushsection" and len(fields) in (2, 4)
            and word(fields[0].replace(".", "_")) and fields[1] in ('"ax"', '"aM"', '"M"', '"a"')
            and (len(fields) == 2 or fields[2] == "@progbits" and decimal(fields[3]))):
        return tuple(fields)
    return ()


def split_sections(text):
    """Collect executable alternatives. Every body is mandatory."""
    sections = [[]]
    stack = [sections[0]]
    for line in text.splitlines():
        for item in line.split("#", 1)[0].split(";"):
            label, item = labelled(item.strip())
            if label and stack[-1] is not None:
                stack[-1].append(label + ":")
            if not item:
                continue
            op, args = split_op(item)
            if header := section_header(item):
                if header[1] == '"ax"':
                    sections.append([])
                    stack.append(sections[-1])
                else:
                    stack.append(None)
            elif item == ".popsection" and len(stack) > 1:
                stack.pop()
            elif stack[-1] is None:
                if (op not in (".byte", ".4byte", ".long", ".balign") or not args
                        or not all(c in "-+ *().,0123456789$:{}fbcl" for c in args)):
                    raise ValueError("unknown data")
            elif op == ".skip":
                count, _, pad = args.partition(",")
                if not count or not all(c in "-+ *()0123456789>fb" for c in count) or pad.lstrip() != "0x90":
                    raise ValueError("unknown padding")
            elif item.startswith("."):
                raise ValueError("unknown directive")
            else:
                stack[-1].append(item)
    if len(stack) != 1:
        raise ValueError("unbalanced section")
    return sections


def operations(section):
    return [x for x in section if not (x.endswith(":") and decimal(x[:-1]))]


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
        elif len(ops) == 1:
            mnemonic, dest = split_op(ops[0])
            op = {"jnz": "jne", "jz": "je"}.get(mnemonic, mnemonic)
            if op in ("jmp", "jne", "je") and dest in labels:
                paths.append(([op], [labels[dest]] + ([] if op == "jmp" else [fall])))
            elif op == "jmp" and dest.endswith("f") and decimal(dest[:-1]) and section is sections[0]:
                label = dest[:-1] + ":"
                targets = [i for i, s in enumerate(sections) if s and s[0] == label]
                if not targets or not targets[0] or sum(s.count(label) for s in sections) != 1:
                    raise ValueError("unknown jump")
                paths.append(([op], targets))
            else:
                raise ValueError("unknown jump")
        elif len(ops) == 3:
            op, mask, address = binary(ops[0])
            taken, yes = split_op(ops[1])
            other, no = split_op(ops[2])
            index = position(address, "a")
            if not (op == "testb" and taken in ("jne", "jnz") and other == "jmp"
                    and position(mask) is not None and index is not None
                    and site["constraints"].split(",")[index] == "i" and inputs(site)[index].startswith("ptr ")):
                raise ValueError("unknown test")
            value = immediate(site, position(mask))
            if value > 255:
                raise ValueError("byte range")
            paths.append(([f"testb ${value}, 256", "jne", "jmp"], [labels[yes], labels[no]]))
        else:
            raise ValueError("unknown block")
    if not any(ops for ops, _ in paths):
        raise ValueError("no control transfer")
    return paths


def integer_table(text):
    """Check containment of a non-executable table and its local data macro."""
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if (len(lines) < 3 or lines[-1] != ".popsection" or not (header := section_header(lines[0]))
            or header[1] not in ('"aM"', '"a"')):
        return False
    stack, macro = [], None
    for line in lines[1:-1]:
        op, args = split_op(line)
        if op in (".long", ".balign") and args and all(c in "-+ *().,0123456789fb" for c in args):
            continue
        if not stack:
            if macro is None and op == ".macro":
                name, params = split_op(args)
                fields = params.replace(",", " ").split()
                if not word(name) or not fields or not all(
                        p.endswith(":req") and word(p[:-4]) for p in fields):
                    return False
                macro = name
                stack.append(".endm")
            elif macro and line == ".purgem " + macro:
                macro = None
            elif macro and op == macro:
                first, _, last = args.partition(",")
                key, _, value = last.lstrip().partition("=")
                if not (first.endswith("=$0") and word(first[:-3]) and word(key) and decimal(value)):
                    return False
            else:
                return False
        elif line == stack[-1]:
            stack.pop()
        elif op == ".irp" and "," in args and all(map(word, args.split(","))):
            stack.append(".endr")
        elif op == ".ifc":
            left, _, right = args.partition(",")
            right = right.lstrip()
            if not (left.startswith("\\") and word(left[1:]) and right.startswith("%\\") and word(right[2:])):
                return False
            stack.append(".endif")
        elif op == ".if":
            left, _, right = args.partition("!=")
            if not (left.startswith("(.") and word(left[2:].rstrip())
                    and right.endswith(")") and decimal(right[:-1].lstrip())):
                return False
            stack.append(".endif")
        elif op in (".set", ".long") and args and all(c.isalnum() or c in "_-+ (),.\\<" for c in args):
            continue
        elif not (op == ".error" and len(args) > 2 and args[0] == args[-1] == '"'
                  and all(c.isalnum() or c in "_ :" for c in args[1:-1])):
            return False
    return not stack and macro is None


def relative_reference(line):
    op, args = split_op(line)
    ref, close, diff = args.partition(")")
    if op == ".long" and ref.startswith("(") and close and diff.lstrip().startswith("-"):
        if diff.lstrip()[1:].lstrip() == ".":
            return ref[1:]


def fixup_table(section, align, origin, label, end):
    header = section_header(section)
    if (label and header[1:] == ('"aM"', "@progbits", "12") and end == ".popsection"
            and split_op(align) == (".balign", "4") and relative_reference(origin) == label + "b"):
        return header[0]


def local_fixup(text):
    """One labelled instruction with recovery at the following label."""
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if len(lines) < 8:
        return None
    code, after, section, align, origin, dest, *body, end = lines
    label, insn = labelled(code)
    resume, tail = labelled(after)
    table = fixup_table(section, align, origin, label, end)
    if (not insn or not resume or tail or resume == label or not table
            or relative_reference(dest) != resume + "b"):
        return None
    if len(body) == 1:
        directive, value = split_op(body[0])
        if directive == ".long" and (tag := tag_word(value)) is not None:
            return insn, table, tag, None
    calls = [i for i, line in enumerate(body) if split_op(line)[1].startswith("reg=")]
    if len(calls) != 1:
        return None
    macro, reg, arg = binary(body[calls[0]])
    if not (word(macro) and reg.startswith("reg=$") and decimal(reg[5:])
            and arg.startswith("type=(") and arg.endswith(")")):
        return None
    expr = arg[6:-1]
    kind, _, shift = expr.partition("$|")
    literal, _, bits = shift.lstrip().partition("<<")
    literal = literal.rstrip()
    if not (decimal(kind.rstrip()) and literal.startswith("((") and literal.endswith(")")
            and decimal(literal[2:-1].removeprefix("-")) and bits.lstrip() == "16)"):
        return None
    body[calls[0]] = f"{macro} reg=$0, type=0"
    if not integer_table("\n".join([section, *body, end])):
        return None
    return insn, table, " ".join(expr.replace("$|", "|").split()), int(reg[5:])


def relative_fixup(text):
    """One labelled MOV and a pair of relative references into a fixup table."""
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if len(lines) != 7:
        return None
    code, section, align, origin, dest, tag, end = lines
    label, insn = labelled(code)
    op, args = split_op(insn)
    table = fixup_table(section, align, origin, label, end)
    target = relative_reference(dest)
    directive, value = split_op(tag)
    if (op in ("movb", "movw", "movl", "movq") and args and table and target
            and position(target, "l") is not None and directive == ".long"
            and (number := tag_word(value)) is not None):
        return insn, table, target, number
