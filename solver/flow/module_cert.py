"""Extract a finite effect projection and replay ModuleCert in the kernel.

Inputs are x86-64 ET_REL, Clang IR and an interface contract. The reusable
LLVM frontend supplies CFGs and operands. We reject unsupported effects,
back edges, indirect calls and missing contracts. Digests are provenance.

The proof covers every branch of the extracted invocation graph, with real
text bytes at abstract addresses and arbitrary byte changes inside labeled
stores. Extraction, ABI/alias guarantees, helper and inline assembly effects,
relocation, loader/MMU fidelity, interference and refinement to instructions
are assumptions. Termination assumes weak fairness and returning primitives.
A concrete counterexample is a run of this same effect machine.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor/llvm"))
import extract

LEDGER = ROOT / "docs/lkm-module-cert-ledger.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rules(contract):
    pack = tomllib.loads((ROOT / contract["pack"]).read_text())
    buffers = tomllib.loads((ROOT / contract["buffers"]).read_text())
    return dict(contract, **{k: pack[k] for k in ("calls", "asm", "init_exit_pair")},
                buffer_specs=buffers["buffers"],
                acquire=pack["acquire"] | contract["acquire"],
                release=pack["release"] | contract["release"],
                base=json.loads((ROOT / contract["fields"]).read_text()))


def elf(data):
    """Resolve section-relative RELA addends, including local function pointers."""
    require(data[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", data, 16) == (1, 62),
            "expected little endian x86-64 ET_REL")
    start, = struct.unpack_from("<Q", data, 40)
    stride, count, _ = struct.unpack_from("<HHH", data, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, start + stride*i) for i in range(count)]

    def contents(i):
        off, n = sections[i][4:6]
        require(off + n <= len(data), "truncated section")
        return data[off:off+n]

    def name(i, off):
        return contents(i)[off:].split(b"\0", 1)[0].decode()

    code, symbols, tables, reloc = {}, {}, {}, []
    for i, (_, ty, flags, _, off, size, link, _, _, step) in enumerate(sections):
        if flags & 4 and size:
            require(ty == 1 and flags & 2 and not flags & 1, "unexpected text flags")
            code[str(i)] = [off, contents(i).hex()]
        if ty != 2:
            continue
        tables[i] = []
        for j in range(off, off + size, step):
            k, info, _, sec, addr, n = struct.unpack_from("<IBBHQQ", data, j)
            symbol = name(link, k)
            tables[i].append((symbol, sec, addr))
            if info & 15 in (1, 2) and n:
                require(symbol not in symbols and addr + n <= sections[sec][5], "ambiguous ELF symbol")
                symbols[symbol] = [sec, addr, n, info & 15, bool(sections[sec][2] & 1)]
    for i, (_, ty, _, _, off, size, link, src, _, step) in enumerate(sections):
        if ty != 4 or not sections[src][2] & 2:
            continue
        for index, j in enumerate(range(off, off + size, step)):
            pos, info, add = struct.unpack_from("<QQq", data, j)
            kind = info & 0xffffffff
            sym, sec, addr = tables[link][info >> 32]
            if not sym and sec:
                hits = [s for s, (a, b, *_) in symbols.items() if (a, b) == (sec, addr + add)]
                if len(hits) == 1:
                    sym = hits[0]
            if sym and (not sec or sym in symbols and symbols[sym][3] == 2):
                reloc.append([src, pos, kind, sym, i, index])
    return dict(text=code, symbols=symbols, relocations=reloc)


def interface(text, obj, cfg, names):
    """Match DWARF slots and IR initializers to exact R_X86_64_64 sites."""
    debug = extract.DebugFields(text.splitlines())
    slots = []
    for table, record, init in re.findall(
            r"^@([\w.$]+) = .*?(?:constant|global) %struct\.([\w.$]+) (.*)$", text, re.M):
        targets = set(re.findall(r"ptr @([\w.$]+)", init)) & names
        if not targets:
            continue
        require(record in cfg["records"], f"unknown callback interface {record}")
        sec, base, size, *_ = obj["symbols"][table]
        refs = debug.named["%struct." + record]
        require(len(refs) == 1, "ambiguous receiver")
        for src, pos, kind, sym, section, index in obj["relocations"]:
            if src != sec or not base <= pos < base + size or sym not in names:
                continue
            offset = pos - base
            require(kind == 1 and sym in targets and offset+8 <= size, "bad callback relocation")
            fields = []
            for bit, width, item in debug.members(refs[0]):
                if (bit, width) != (8*offset, 64):
                    continue
                if "name" in item:
                    fields.append(item["name"])
                else:
                    union = debug.node(item["baseType"])
                    fields.extend(debug.node(x.strip()).get("name") for x in
                                  debug.elements[union["elements"]].split(","))
            field, = set(fields) & cfg["records"][record].keys()
            slots.append(dict(table=table, record=record, field=field, byte_offset=offset,
                              callback=sym, section=section, relocation=index))
        require(targets == {s["callback"] for s in slots if s["table"] == table},
                "incomplete relocation coverage")
    return slots


def extract_pair(ll, obj, cfg):
    raw, binary = ll.read_bytes(), obj.read_bytes()
    text = raw.decode()
    facts = elf(binary)
    require('target triple = "x86_64-' in text, "expected x86-64 IR")
    names = set(re.findall(r"^(?:define|declare) .*?@([\w.$]+)\(", text, re.M))
    slots = interface(text, facts, cfg, names)
    # Keep the executable input to the frontend small enough for offline replay.
    lines = re.findall(r"^target .*|^define [^\n]*\n(?:^(?!\}).*\n)*^\}", text, re.M)
    ir = [re.sub(r", !(?:dbg|tbaa|prof|srcloc|range) .*|;.*", "", line).rstrip()
          for line in "\n".join(lines).splitlines() if "#dbg_" not in line]
    aliases = dict(re.findall(r'^!(\d+) = distinct !DISubprogram\(name: "([^"]+)"', text, re.M))
    source = re.search(r'^source_filename = "([^"]+)"', text, re.M)[1]
    source = re.split(r"/(?:repository|linux)/", source, maxsplit=1)[-1]
    if source.startswith("/"):
        source = Path(source).name
    return dict(source=source,
                sha256={"ll": hashlib.sha256(raw).hexdigest(), "o": hashlib.sha256(binary).hexdigest()},
                compiler=re.search(r'producer: "([^"]+)"', text)[1],
                functions={f["name"]: aliases[re.search(r"!dbg !(\d+)", f["header"])[1]]
                           for f in extract.iter_functions(text)},
                literals=dict(re.findall(r'^(@[\w.$]+) = .*?constant \[\d+ x i8\] c"([^"]*)"', text, re.M)),
                externals={k: width(t) for k, t in re.findall(
                    r"^@([\w.$]+) = external .*?global (ptr|i8|i16|i32|i64),", text, re.M)},
                slots=slots, ir=[s for s in ir if s], elf=facts)


def paths(fn):
    """Unroll an acyclic CFG, keeping predecessor-sensitive phi operands."""
    blocks = dict(fn["blocks"])

    def visit(block, pred, seen):
        require(block not in seen, "loop requires a ranking proof")
        body = blocks[block]
        here = [(block, pred, ins) for ins in body]
        term = body[-1]
        if term["op"] == "ret":
            yield here
            return
        require(term["op"] in ("cbr", "br"), "unsupported terminator")
        for arm in (("t", "f") if term["op"] == "cbr" else ("target",)):
            label = fn["entry_slot"] if block == "entry" else "%" + block
            for tail in visit(term[arm][1:], label, seen | {block}):
                yield here + tail

    yield from visit(fn["blocks"][0][0], None, set())


def width(ty):
    return {"ptr": 8, "i64": 8, "i32": 4, "i16": 2, "i8": 1}[ty]


def bind(fn, obj, functions, cfg):
    """Cross-check imported edges and local rel32 calls inside the ELF symbol.

    This consistency check is deliberately weaker than instruction refinement.
    In particular a byte candidate is not proof of an instruction boundary.
    """
    sec, offset, size, typ, _ = obj["symbols"][fn["name"]]
    code = bytes.fromhex(obj["text"][str(sec)][1])
    require(typ == 2 and offset + size <= len(code), "unbound function")
    rels = [(p, k, s) for src, p, k, s, *_ in obj["relocations"]
            if src == sec and offset <= p < offset + size]
    calls = [a for _, _, a in extract.instructions(fn) if a["op"] == "call"]
    # One PLT32 site per imported call. Inline assembly accounts only for its
    # own direct call and jump operands.
    imports = Counter(a["callee"] for a in calls if a["callee"] not in functions
                      and not a["callee"].startswith("llvm."))
    asm = Counter()
    for _, _, a in extract.instructions(fn):
        if a["op"] == "call_asm":
            words = a["text"].replace(";", " ").split()
            asm.update(s for op, s in zip(words, words[1:])
                       if op in ("call", "callq", "jmp", "jmpq"))
    plt = [(p, s) for p, k, s in rels if k == 4]
    require(len({p for p, _ in plt}) == len(plt), "duplicate relocation site")
    sites = Counter(s for _, s in plt)
    for name, count in imports.items():
        require(sites[name] >= count + asm[name], "unbound import " + name)
    for name, count in sites.items():
        require(count == imports[name] + asm[name], "unaccounted PLT call " + name)
    for a in calls:
        name = a["callee"]
        if name in cfg["registrations"]:
            index, _ = cfg["registrations"][name]
            require(any("@" + s == a["args"][index] for _, _, s in rels), "unbound callback")
        if name not in functions:
            continue
        dst, target, *_ = obj["symbols"][name]
        hits = [i for i in range(offset, offset+size-4) if code[i] == 0xe8
                and sec == dst and i+5+struct.unpack_from("<i", code, i+1)[0] == target]
        call, = hits
        # For straight-line lock wrappers also check the order in the object.
        for other in calls:
            ops = cfg["calls"].get(other["callee"], [])
            if any(op.startswith(("acq:", "rel:")) for op in ops):
                pos, = [p for p, k, s in rels if k == 4 and s == other["callee"]]
                require((pos < call) == (calls.index(other) < calls.index(a)),
                        "IR/ELF call order mismatch")


def outcome(path, result, policy):
    if policy == "always":
        return True
    zero = {"nonnull": "null", "zero": "0"}[policy]
    for i, (_, _, ins) in enumerate(path):
        if (ins["op"] == "icmp" and ins["pred"] in ("eq", "ne")
                and ins["lhs"] == result and ins["rhs"] == zero):
            for j in range(i+1, len(path)):
                branch = path[j][2]
                if branch["op"] == "cbr" and branch["cond"] == ins["result"]:
                    taken = branch["t"][1:] == path[j+1][0]
                    return (taken == (ins["pred"] == "eq")) == (policy == "zero")
    raise ValueError("unresolved acquisition result")


class Projection:
    def __init__(self, artifact, cfg):
        self.cfg, self.artifact = cfg, artifact
        self.functions = {f["name"]: f for f in extract.iter_functions("\n".join(artifact["ir"]))}
        require(self.functions.keys() == artifact["functions"].keys(), "missing function")
        self.callbacks, self.records, self.cells, self.sleep = {}, {}, {}, set()
        self.visited, self.calls, self.atomic = set(), {}, set()
        self.sleep.update(k for k, effects in cfg["calls"].items() if "sleep" in effects)
        self.sleep.update(cfg["blocking"])
        self.init, self.exit = (cfg["init_exit_pair"][k] for k in ("init", "exit"))
        for slot in artifact["slots"]:
            sym, record = slot["callback"], slot["record"]
            if sym in self.functions:
                self.register(sym, cfg["records"][record][slot["field"]])
                self.records[sym] = (record, slot["field"])
            else:
                known = cfg["base"]["extension"]
                require(all(slot[k] == known[k] for k in ("record", "table", "byte_offset",
                                                          "callback", "section", "relocation")),
                        "unknown imported field")
        for name, fn in self.functions.items():
            bind(fn, artifact["elf"], self.functions, cfg)
            self.calls[name] = []
            for _, _, ins in extract.instructions(fn):
                if ins["op"] == "call":
                    require(not ins["indirect"], "unresolved indirect call")
                    sym = ins["callee"]
                    self.calls[name].append(sym)
                    if sym in cfg["registrations"]:
                        index, ctx = cfg["registrations"][sym]
                        self.register(ins["args"][index].removeprefix("@"), ctx)
                elif ins["op"] == "call_asm":
                    self.calls[name].append("asm " + ins["text"])
        self.runs = {}
        for name in [self.init, *self.callbacks]:
            runs = []
            for trace, success in self.expand(name):
                if name == self.init and success:
                    runs.extend(trace + tail for tail, _ in self.expand(self.exit))
                else:
                    runs.append(trace)
            self.runs[name] = runs
        require(self.visited == self.functions.keys(), "unclassified function entry")

    def register(self, name, kind):
        require(name in self.functions and self.callbacks.setdefault(name, kind) == kind,
                "ambiguous callback")

    def cell(self, name, size, writable):
        require(size > 0 and self.cells.setdefault(name, (size, writable)) == (size, writable),
                "conflicting region")

    def access(self, fn, base):
        if base in self.cells:
            return
        specs = self.cfg["buffer_specs"].get(fn, {})
        param = base.removeprefix(fn + "/")
        if base.startswith("@"):
            sym = base[1:]
            if sym in self.artifact["externals"]:
                self.cell(base, self.artifact["externals"][sym], False)
            else:
                _, _, size, typ, write = self.artifact["elf"]["symbols"][sym]
                require(typ == 1, "not an object")
                self.cell(base, size, write and not any(
                    s["table"] == sym for s in self.artifact["slots"]))
        elif param in specs:
            size, _, out = specs[param]
            self.cell(base, size, bool(out))
        else:
            record, field = self.records[fn]
            out = self.cfg["outputs"].get(record, {}).get(field, {})
            if param in out:
                self.cell(base, out[param], True)
            else:
                self.cell(base, self.cfg["inputs"][record][param], False)

    def expand(self, name, parents=()):
        """Inline direct calls at their actual context. Return status selects
        teardown independently of the proposed held-token invariant.
        """
        require(name not in parents, "recursive call requires a ranking proof")
        self.visited.add(name)
        fn = self.functions[name]
        for path in paths(fn):
            ptr = {v: (f"{name}/arg:{i}", 0) for i, v in enumerate(fn["pnames"])}
            values, success, acquired, saved = {}, {}, {}, {}
            traces = [[]]

            def emit(op, key, offset=0, n=0):
                for trace in traces:
                    trace.append((name, op, key, offset, n))

            for _, pred, ins in path:
                op, res = ins["op"], ins.get("result")
                if op in ("load", "store"):
                    ty, val, addr = extract.memory_operands(ins["raw"])
                    base, off = ptr.get(addr, (addr, 0))
                    self.access(name, base)
                    emit(op, base, off, width(ty))
                    if op == "load":
                        ptr[res] = ("*" + base, 0)
                        values[res] = "*" + base
                    elif val in acquired:
                        require(acquired[val] == base, "wrong acquisition destination")
                elif op == "alloca":
                    key = name + "/" + res
                    self.cell(key, width(ins["ty"]), True)
                    ptr[res] = (key, 0)
                elif op == "gep":
                    (_, index), = ins["steps"]
                    base, off = ptr.get(ins["base"], (ins["base"], 0))
                    ptr[res] = (base, off + width(ins["elem"])*int(index))
                elif op == "phi":
                    v = dict((src, v) for v, src in ins["incoming"])[pred]
                    values[res] = values.get(v, v)
                elif op in ("call", "call_asm"):
                    asm = op == "call_asm"
                    sym = ins["text"] if asm else ins["callee"]
                    args = [values.get(a, a) for a in ins["args"]]
                    if not asm and sym in self.functions:
                        require(not args, "local parameters require substitution")
                        traces = [prefix + tail for tail, _ in self.expand(sym, parents + (name,))
                                  for prefix in traces]
                        continue
                    cfg = self.cfg
                    if asm:
                        effects = cfg["asm"][sym]
                        sym = "asm " + sym
                    elif sym in cfg["calls"]:
                        effects = cfg["calls"][sym]
                    elif sym in cfg["blocking"]:
                        effects = ["sleep"]
                    elif sym in cfg["nonblocking"] or sym.startswith("llvm.lifetime."):
                        effects = []
                    else:
                        raise ValueError("no helper contract: " + sym)
                    if "sleep" in effects:
                        self.sleep.add(sym)
                    emit("call", sym, tuple(ins["args"]))
                    if write := cfg["writes"].get(sym):
                        if "literal" in write:
                            fmt = args[write["literal_arg"]]
                            require(self.artifact["literals"].get(fmt) == write["literal"]
                                    and ins["arg_tys"][-1] == write["type"], "format contract mismatch")
                        dest = ins["args"][write["arg"]]
                        base, off = ptr.get(dest, (dest, 0))
                        self.access(name, base)
                        for size in write["widths"]:
                            emit("store", base, off, size)
                            off += size
                    for effect in effects:
                        if effect == "sleep":
                            continue
                        action, kind = effect.split(":")
                        require(action in ("acq", "rel"), "unsupported action")
                        token = kind + ":" + args[0]
                        if asm:
                            require(args == [args[0], args[0]], "mismatched assembly operands")
                        elif action == "acq":
                            saved[token] = res
                        else:
                            require(saved.get(token) == args[1], "wrong restore identity")
                        self.atomic.add(token)
                        emit(action, token)
                    take = sym in cfg["acquire"]
                    rule = (cfg["acquire"] if take else cfg["release"]).get(sym)
                    if not rule:
                        continue
                    if "args" in rule:
                        require(all(a == b or b.startswith("%") and a.startswith("%")
                                    for a, b in zip(args, rule["args"], strict=True)),
                                "argument identity mismatch: " + sym)
                    kind = rule["kind"]
                    key = [args[i] for i in rule.get("key", [])]
                    if take:
                        ok = outcome(path, res, rule["success"])
                        success[res] = ok
                        if rule.get("capture") or "store" in rule:
                            dest, = [extract.memory_operands(i["raw"])[2] for _, _, i in path
                                     if i["op"] == "store" and extract.memory_operands(i["raw"])[1] == res]
                            require(dest.startswith("@") and dest == rule.get("store", dest),
                                    "unbound acquisition")
                            acquired[res] = dest
                            values[res] = "*" + dest
                            if rule.get("capture"):
                                key = [values[res]]
                        if not ok:
                            continue
                    token = "/".join([kind, *key])
                    if not take:
                        for child in rule.get("children", []):
                            child_key = "/".join([child, *key])
                            if any(e[1:3] == ("acq", child_key) for e in traces[0]):
                                emit("rel", child_key)
                            elif name == self.exit:
                                emit("rel", child_key)
                    emit("acq" if take else "rel", token)
                elif op == "ret":
                    v = values.get(ins["v"], ins["v"])
                    ok = False
                    if name == self.init:
                        ok = success[v] if v in success else int(v) == 0
                    for trace in traces:
                        yield trace, ok
                else:
                    require(op in ("br", "cbr", "icmp", "select", "trunc", "sext", "zext", "add"),
                            "unsupported effect: " + op)


class Graph:
    """Share identical prefixes only. Keep shorter paths as real terminal edges."""
    def __init__(self, p):
        self.p = p
        self.edges, self.held, self.context = [[]], [[]], ["task"]
        self.entry, self.tokens = {}, {}
        self.witness = None
        for root, paths_ in p.runs.items():
            ctx = p.callbacks.get(root, "task")
            for trace in paths_:
                route, point = [], 0
                for event in [(root, "enter", root, 0, 0), *trace, (root, "exit", root, 0, 0)]:
                    fn, op, key, _, _ = event
                    held = self.held[point].copy()
                    if op in ("acq", "rel"):
                        self.tokens.setdefault(key, len(self.tokens))
                        if op == "acq":
                            held.insert(0, key)
                        elif key in held:
                            held.remove(key)
                    outgoing = self.edges[point]
                    if event not in [e for e, _ in outgoing]:
                        outgoing.append((event, len(self.edges)))
                        self.edges.append([])
                        self.held.append(held)
                        self.context.append(ctx)
                    choice = [e for e, _ in outgoing].index(event)
                    if op == "call" and key in p.sleep and (
                            ctx != "task" or any(k in p.atomic for k in held)) and not self.witness:
                        self.witness = dict(entry=root, function=fn, call=key, held=held,
                                            arguments=list(event[3]), route=route.copy(),
                                            finalChoice=choice, point=point)
                    route.append(choice)
                    point = outgoing[choice][1]
                    if op == "enter":
                        self.entry[root] = point
        self.dependencies = {}
        for rule in p.cfg["acquire"].values():
            if "parent" in rule:
                for key in self.tokens:
                    if key.startswith(rule["kind"] + "/"):
                        self.dependencies[key] = rule["parent"] + "/" + key.split("/", 1)[1]
        self.address = {}
        cursor = 0
        for cell, (size, _) in p.cells.items():
            self.address[cell] = cursor
            cursor += (size+7)//8*8
        for key in self.tokens:
            self.address[key] = cursor
            cursor += 8
        require(cursor < 2**32, "oversized data image")
        self.rank = [len(self.edges)-i for i in range(len(self.edges))]
        self.denied = set()

    def label(self, event):
        _, op, name, off, n = event
        if op in ("enter", "exit"):
            return ".tau"
        if op == "call":
            return f".vis (.externalCall 0 {quote(name)})"
        a = self.address[name] + off
        require(0 <= a < 2**64, "address wrap")
        if op == "acq":
            return f".vis (.atomicRMW 0 {a} 1 0 1 .acquire)"
        if op == "rel":
            return f".vis (.memWrite 0 .atomic {a} 1 0 .release)"
        kind = {"load": "memRead", "store": "memWrite"}[op]
        return f".vis (.{kind} 0 .normal {a} {n} 0 .none)"

    def row(self, i):
        dests = self.edges[i]
        cells = {e[2] for e, _ in dests if e[1] in ("load", "store", "acq", "rel")}
        regions, owners = [], []
        for key in sorted(cells):
            size, write = self.p.cells.get(key, (1, True))
            base = self.address[key]
            regions.append(f"⟨{base}, ⟨#[]⟩, {size}, {boolean(write)}, false⟩")
            if write and key not in self.denied:
                owners.append(f"({base}, {size})")
        held = sequence(f"(0, {self.address[k]})" for k in self.held[i])
        edges = sequence(f"({self.label(e)}, {q})" for e, q in dests)
        return (f"⟨{edges}, {held}, .{self.context[i]}, {self.rank[i]}, "
                f"{sequence(regions)}, {sequence(owners)}⟩")


def sequence(items):
    return "[" + ", ".join(items) + "]"


def boolean(value):
    return str(value).lower()


def quote(name):
    require(re.fullmatch(r"[\w. $:@%/-]+", name, re.ASCII), "unsupported identifier")
    return json.dumps(name)


def declarations(g):
    obj = g.p.artifact["elf"]
    code = []
    for offset, data in obj["text"].values():
        raw = bytes.fromhex(data)
        code.append(f"⟨{2**32+offset}, ⟨#{list(raw)}⟩, {len(raw)}, false, true⟩")
    sec, addr, *_ = obj["symbols"][g.p.init]
    pc = 2**32 + obj["text"][str(sec)][0] + addr
    atomic = [g.address[k] for k in g.tokens if k in g.p.atomic]
    dependencies = sequence(f"({g.address[child]}, {g.address[parent]})"
                            for child, parent in g.dependencies.items())
    return HEADER + f"""
abbrev points := {len(g.edges)}
abbrev PC := Fin points
def code : Solver.Machine.Image.Image := ⟨{pc}, {sequence(code)}⟩
def moduleName : String := {quote(g.p.artifact["source"])}
def blocking : List String := {sequence(map(quote, sorted(g.p.sleep)))}
def restricted : List PhysAddr := {atomic}
def dependencies : List (PhysAddr × PhysAddr) := {dependencies}
structure PointData where
  outgoing : List (Label × PC)
  held : Held
  kind : Solver.Resource.ContextTyping.Kind
  rank : Nat
  regions : List Solver.Machine.Image.Segment
  grants : List (Nat × Nat)
def rows : Array PointData := #{sequence(g.row(i) for i in range(len(g.edges)))}
def row (p : PC) := rows[p.val]'(by exact p.isLt)
""" + MACHINE


HEADER = """import Solver.Certificate.ModuleCert
import Solver.Resource.Capabilities
import Solver.AxiomGate
open Solver.Core Solver.Certificate Solver.Resource.DerivedResources
open Solver.Resource.ConcurrentPublication Solver.CallGraph
set_option maxRecDepth 10000
set_option maxHeartbeats 0
"""

MACHINE = """
def platform : Platform :=
  ⟨.custom moduleName, .sc, Unit, Unit, Unit, Unit, PC, Unit, Unit, Unit, Unit⟩
abbrev S := MachineState platform

def start : S :=
  ⟨fun _ => ⟨(), (), (), ()⟩, Solver.Machine.Image.load code (fun _ => 0),
   (0 : PC), fun _ => (), (), (), ()⟩

def action : Action
  | .vis (.atomicRMW c p _ _ _ .acquire) => some ((c,p), true)
  | .vis (.memWrite c .atomic p _ _ .release) => some ((c,p), false)
  | _ => none

-- A completed primitive has no outstanding import. Its explicit effects
-- still appear as separate transitions. Check the open trace first.
def complete : Label → Label
  | .vis (.externalCall c sym) => .vis (.externalReturn c sym)
  | l => l

def edges (closed : Bool) (p : PC) : List (Label × PC) :=
  if closed then (row p).outgoing.map (fun e => (complete e.1, e.2))
  else (row p).outgoing

def machine (closed : Bool) : MachineSemantics platform where
  step s l t := (l, t.memorySys) ∈ edges closed s.memorySys ∧ Footprint s l t

-- Unchanged bytes are one valid choice among all writes within the span.
def movePC (s : S) (p : PC) : S := { s with memorySys := p }

def depth (p : PC) := ((row p).held.filter fun k => restricted.contains k.2).length

def image (closed : Bool) : ModuleImage (machine closed) where
  name := moduleName
  binary := code
  init := start
  loaded := Solver.Machine.Image.load_loaded (img := code) (by decide +kernel) _
  effects _ _ _ _ step := step.2
  size := points
  point s := s.memorySys
  edges := edges closed
  covers _ _ _ _ step := step.1
  live := by
    intro s _ ne
    obtain ⟨⟨l,p⟩, mem⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨l, movePC s p, mem, fun _ changed => (changed rfl).elim⟩
  choose s k := ((edges closed s.memorySys)[k]?).map fun (l,p) => (l, movePC s p)
  faithful := by
    intro s k l t ok
    obtain ⟨⟨e,p⟩, found, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact ⟨List.mem_of_getElem? found, fun _ changed => (changed rfl).elim⟩
  regions p := (row p).regions
  required p := !(row p).outgoing.isEmpty
  maySleep sym := blocking.contains sym
  context p := ⟨(row p).kind, false, depth p != 0⟩
  preemption p := ⟨depth p, false, []⟩
  resource := action
  owner p a := if (row p).grants.any (fun g => decide (g.1 ≤ a.toNat ∧ a.toNat < g.1+g.2))
               then .exclusiveCpu 0 else .sharedRead

def cert (closed : Bool) : ModuleCert (image closed) where
  included _ := true
  before p := (row p).held
  rank p := (row p).rank
"""

PROOF = """
theorem checked : (cert false).check = true := by decide +kernel
theorem verified : ModuleSafe (image false) := ModuleCert.check_sound checked

theorem decreasing : ∀ p, ∀ e ∈ (image false).edges p,
    (cert false).rank e.2 < (cert false).rank p := by decide +kernel

def needs (l : Label) : Held :=
  match action l with
  | some (key, false) => [key]
  | some ((cpu, addr), true) =>
    (dependencies.filter (fun d => d.1 == addr)).map fun d => (cpu, d.2)
  | none => []

theorem capabilities : ∀ p : PC, ∀ e ∈ (row p).outgoing,
    Solver.Resource.Capabilities.Permitted ⟨needs e.1, (image false).MaySleep e.1⟩
      ((image false).context p) ((image false).preemption p) (row p).held := by
  decide +kernel

theorem summaryStep {s l t} (step : (machine false).step s l t) :
    (machine true).step s (complete l) t := by
  refine ⟨List.mem_map.mpr ⟨(l, t.memorySys), step.1, rfl⟩, ?_⟩
  have same : written (complete l) = written l := by
    cases l with
    | tau => rfl
    | vis e => cases e <;> rfl
  intro a h
  rw [same]
  exact step.2 a h

-- The checker inspects only the finite projection. An implementation can
-- supply the simulation obligations without adopting the graph as its ISA.
variable {P : Platform} {M : MachineSemantics P} {closed : Bool}

structure Binding (M : MachineSemantics P) (closed : Bool) where
  init : MachineState P
  point : MachineState P → PC
  entry : point init = 0
  loaded : Solver.Machine.Image.Loaded code init.memory
  effects : ∀ s l t, Reachable M init s → M.step s l t → Footprint s l t
  covers : ∀ s l t, Reachable M init s → M.step s l t → (l, point t) ∈ edges closed (point s)
  live : ∀ s, Reachable M init s → edges closed (point s) ≠ [] → ∃ l t, M.step s l t

def attach (b : Binding M closed) : ModuleImage M where
  name := moduleName
  binary := code
  init := b.init
  loaded := b.loaded
  effects := b.effects
  size := points
  point := b.point
  edges := edges closed
  covers := b.covers
  live := b.live
  choose _ _ := none
  faithful := by simp
  regions := (image closed).regions
  required := (image closed).required
  maySleep := (image closed).maySleep
  context := (image closed).context
  preemption := (image closed).preemption
  resource := action
  owner := (image closed).owner

def proposal (b : Binding M closed) : ModuleCert (attach b) :=
  ⟨(cert closed).included, (cert closed).before, (cert closed).rank⟩

theorem transferProof (b : Binding M closed) : (proposal b).check = true := by
  have ok : (cert closed).check = true := by
    cases closed
    · exact checked
    · decide +kernel
  obtain ⟨entry, valid⟩ := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, decide_eq_true (show (proposal b).Closed from of_decide_eq_true valid)⟩
  change (Solver.Machine.Image.check code && (cert closed).included (b.point b.init) &&
    ((cert closed).before (b.point b.init)).isEmpty) = true
  rw [b.entry]
  exact entry

theorem implementation (b : Binding M false) : ModuleSafe (attach b) :=
  ModuleCert.check_sound (transferProof b)

theorem linked (b : Binding M true) {base : List (ModuleImage M)} (old : SafeWorld base)
    (fresh : moduleName ∉ base.map ModuleImage.name) : SafeWorld (attach b :: base) := by
  refine module_link_safe old ⟨attach b, rfl, fresh, proposal b, transferProof b, ?_⟩
  intro s cpu sym t reach step
  have mem := b.covers _ _ _ reach step
  obtain ⟨⟨l,p⟩, _, eq⟩ := List.mem_map.mp mem
  have impossible : complete l ≠ .vis (.externalCall cpu sym) := by
    cases l with
    | tau => simp [complete]
    | vis e => cases e <;> simp [complete]
  exact (impossible (congrArg Prod.fst eq)).elim

def concrete : Binding (machine true) true :=
  ⟨start, fun s => s.memorySys, rfl, (image true).loaded,
    (image true).effects, (image true).covers, (image true).live⟩

theorem projectedLink {base : List (ModuleImage (machine true))} (old : SafeWorld base)
    (fresh : moduleName ∉ base.map ModuleImage.name) : SafeWorld (attach concrete :: base) :=
  linked concrete old fresh

open Solver.CallGraph.Field

def convert {T : Type} (decode : String → T) (e : Write String) : Write T :=
  ⟨e.origin, e.site, e.location, e.width, e.value.map decode⟩
"""


def field_proofs(g):
    """Check the complete delta against every old field. Prove local callback
    contracts from this graph. Imported targets still require the base proof.
    """
    cfg, slots = g.p.cfg, g.p.artifact["slots"]
    base = [f'⟨{quote(f["record"])}, {f["byte_offset"]}⟩' for f in cfg["base"]["fields"]]
    lines = ["def dispatch : String → Option PC"]
    lines += [f"  | {quote(name)} => some {g.entry[name]}" for name in g.p.callbacks]
    lines += ["  | _ => none", f"def protectedFields : List FieldId := {sequence(base)}"]
    delta, groups = [], {}
    for i, slot in enumerate(slots):
        record, offset, sym = (slot[k] for k in ("record", "byte_offset", "callback"))
        groups.setdefault((record, offset), []).append(i)
        site = (slot["section"] << 32) + slot["relocation"]
        lines.append(f"def installation{i} : Write String := ⟨.relocation, {site}, "
                     f"some ⟨{quote(record)}, {offset}⟩, 8, some {quote(sym)}⟩")
        delta.append(f"installation{i}")
    for point, edges_ in enumerate(g.edges):
        for (_, op, key, off, size), _ in edges_:
            if op == "store":
                record = next((s["record"] for s in slots if "@" + s["table"] == key),
                              "cell/" + key.removeprefix("@"))
                delta.append(f"⟨.store, {point}, some ⟨{quote(record)}, {off}⟩, {size}, none⟩")
    lines.append(f"def changes : List (Write String) := {sequence(delta)}")
    lines.append("""
theorem oldFields {T U : Type} (decode : String → T)
    (f : FieldId) (known : f ∈ protectedFields)
    (k : FieldContract f T U) (width : k.width = 8)
    (w : World T) (base : WorldInv k w) :
    WorldInv k (w.link ⟨changes.map (convert decode), []⟩) := by
  have frame : ∀ f ∈ protectedFields, ∀ e ∈ changes, e.touches f 8 = false := by
    decide +kernel
  apply Field.WorldExtension.preserve _ base
  constructor
  · rw [width]
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact Bool.eq_false_iff.mp (frame f known x h)
  · simp
""")
    for i, ((record, offset), group) in enumerate(groups.items()):
        local = all(slots[j]["callback"] in g.entry for j in group)
        field = f"⟨{quote(record)}, {offset}⟩"
        writers = sequence(f"installation{j}" for j in group)
        if local:
            lines.append(f"def spec{i} := (cert false).callback {field} dispatch")
            lines.append(f"def delta{i} : World String := ⟨changes, {writers}⟩")
            lines.append(f"theorem preserve{i} (w : World String) (base : WorldInv spec{i} w) :"
                         f" WorldInv spec{i} (w.link delta{i}) := by")
        else:
            require(len(group) == 1, "ambiguous import")
            sym = quote(slots[group[0]]["callback"])
            lines.append(f"""def delta{i} {{T : Type}} (d : String → T) : World T :=
  ⟨changes.map (convert d), {writers}.map (convert d)⟩
theorem preserve{i} {{T U : Type}} (d : String → T) (k : FieldContract {field} T U)
    (width : k.width = 8) (w : World T) (base : WorldInv k w)
    (provider : Satisfies k (w.link (delta{i} d)) (d {sym})) :
    WorldInv k (w.link (delta{i} d)) := by""")
        lines += ["  apply Field.WorldExtension.preserve _ base", "  constructor",
                  "  · rfl" if local else "  · rw [width]; rfl", "  · intro e mem"]
        if local:
            lines.append(f"    simp only [delta{i}, List.mem_cons, List.not_mem_nil, or_false] at mem")
            lines.append("    rcases mem with " + " | ".join("rfl" for _ in group))
            for j in group:
                name = slots[j]["callback"]
                lines += [f"    · exact ⟨rfl, rfl, {quote(name)}, rfl,",
                          f"        ModuleCert.callback_safe checked decreasing ⟨({g.entry[name]} : PC), rfl, by decide +kernel⟩⟩"]
        else:
            lines += [f"    simp only [delta{i}, List.map_cons, List.map_nil, List.mem_singleton] at mem",
                      "    subst e", f"    exact ⟨rfl, width.symm, d {sym}, rfl, provider⟩"]
    return "\n".join(lines)


def emit(g):
    if g.witness:
        w = g.witness
        tokens = sequence(f"(0, {g.address[k]})" for k in w["held"])
        proof = f"""
def witness : Counterexample := ⟨{w["route"]}, some {w["finalChoice"]}⟩
def sleepSite : Bool := Id.run do
  let some (trace, s) := replay (image false) start witness.route | return false
  let some held := trace.foldlM (transfer action) [] | return false
  let some (l, _) := (image false).choose s {w["finalChoice"]} | return false
  let point : PC := s.memorySys
  return decide (point = ({w["point"]} : PC) ∧ held = {tokens} ∧
    held = (row s.memorySys).held ∧ l = .vis (.externalCall 0 {quote(w["call"])}) ∧
    (image false).MaySleep l = true ∧ ¬ Solver.Resource.ContextTyping.sleepAllowed
      ((image false).context s.memorySys) ((image false).preemption s.memorySys))
theorem exactSleep : sleepSite = true := by decide +kernel
theorem rejected : (cert false).check = false := by decide +kernel
theorem replayed : checkCounterexample (image false) witness = true := by decide +kernel
theorem violation : GenuineViolation (image false) witness := counterexample_sound replayed
theorem excluded : ¬ ModuleSafe (image false) := fun safe => safe.excludes violation
"""
    else:
        proof = PROOF + field_proofs(g)
    names = re.findall(r"^theorem (\w+)", proof, re.M)
    return declarations(g) + proof + "\nopen Lean in\nrun_cmd do\n" + (
        "  for n in " + sequence("Name.mkSimple " + quote(n) for n in names) + " do\n"
        '    unless Klean.constantOk (← getEnv) n do throwError "untrusted proof {n}"\n')


def lean(source):
    return subprocess.run(["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true", "--stdin"],
                          cwd=ROOT, input=source, capture_output=True, text=True,
                          env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"))


def verify(artifact, cfg):
    """Emit a receipt only after kernel replay and declaration audit."""
    p = Projection(artifact, cfg)
    g = Graph(p)
    result = lean(emit(g))
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    details = dict(callbacks=p.callbacks, calls=p.calls, points=len(g.edges),
                   paths={name: len(traces) for name, traces in p.runs.items()},
                   cells=p.cells, resources=list(g.tokens), counterexample=g.witness,
                   base_fields=len(cfg["base"]["fields"]))
    if g.witness:
        return dict(details, verdict="VIOLATION", proofs=["rejected", "exactSleep", "counterexample_sound"])
    return dict(details, verdict="LocallyCertified", properties={
        "memory": "ModuleSafe.memory and unmodified",
        "termination": "ModuleSafe.termination and decreasing",
        "context": "ModuleSafe.sleep and capabilities",
        "balance": "ModuleSafe.balance on all exits",
        "authority": "ModuleSafe.fields, oldFields and Field.WorldExtension.preserve",
    }, binding="implementation", link="linked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ir", type=Path, nargs="+", help="IR file with a sibling .o")
    parser.add_argument("--contract", type=Path, default=LEDGER)
    parser.add_argument("--emit", action="store_true", help="print one Lean unit instead of verifying")
    options = parser.parse_args()
    ledger = json.loads(options.contract.read_text())
    cfg = rules(ledger["contract"])
    results = {}
    for path in options.ir:
        article = extract_pair(path, path.with_suffix(".o"), cfg)
        if options.emit:
            require(len(options.ir) == 1, "emit one translation unit at a time")
            print(emit(Graph(Projection(article, cfg))))
            return
        require(path.stem not in results, "duplicate module")
        results[path.stem] = dict(replay=verify(article, cfg), artifact=article)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
