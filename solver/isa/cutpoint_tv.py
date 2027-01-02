"""Untrusted cutpoint proposals for a sequential, read-only SysV loop."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

import tv


def cycle(fn):
    """Find a single natural loop with one acyclic route to its latch."""
    blocks = dict(fn["blocks"])
    paths = []

    def walk(label, path):
        if label in path:
            paths.append((path.index(label), path))
            return
        term = blocks[label][-1]
        keys = {"br": ["target"], "cbr": ["t", "f"]}.get(term["op"], [])
        for key in keys:
            walk(term[key].lstrip("%"), path + [label])

    walk("entry", [])
    if len(paths) != 1:
        raise ValueError("expected a unique cycle")
    return paths[0]


def linked_definition(elf, pc, size, name, definitions):
    source = elf.source_for_symbol(pc, size, name)
    verified = source and Path(source).is_absolute()
    if len(definitions) > 1:
        definitions = [(unit, fn) for unit, fn in definitions if verified and unit == source]
    if len(definitions) != 1:
        raise ValueError(f"expected one source definition for {name}")
    unit, fn = definitions[0]
    verified = verified and unit and Path(unit).is_absolute()
    if source and unit and (Path(source).name != Path(unit).name or (verified and source != unit)):
        raise ValueError(f"conflicting source for {name}")
    if not tv.positional_abi(fn):
        raise ValueError(f"unsupported argument placement for {name}")
    scalars = {"ptr", "i1", "i8", "i16", "i32", "i64"}
    if fn["ret"] not in scalars or not set(fn["ptypes"]) <= scalars:
        raise ValueError(f"unsupported scalar signature for {name}")
    return fn, "matched" if verified else "unverified"


def check_pointer_comparisons(fn, body):
    """In external mode both compared pointers must carry the same tag.
    Follow phi and select inputs, including cycles. Returning null through
    an exit phi remains valid because the ABI observes only the low bits.
    """
    args = {n for n, ty in zip(fn["pnames"], fn["ptypes"]) if ty == "ptr"}
    defs = {i["result"]: i for i in body if i["result"]}
    for cmp in body:
        if cmp["op"] != "icmp" or cmp["ty"] != "ptr":
            continue
        pending = [cmp["lhs"], cmp["rhs"]]
        seen = set()
        while pending:
            v = pending.pop()
            if v in seen or v in args:
                continue
            seen.add(v)
            ins = defs.get(v, {})
            if ins.get("op") == "gep":
                pending.append(ins["base"])
            elif ins.get("op") == "phi":
                pending.extend(x for x, _ in ins["incoming"])
            elif ins.get("op") == "select":
                pending.extend([ins["t"], ins["f"]])
            else:
                raise ValueError("incompatible pointer representations")


def read_profile(fn):
    """Keep volatile pointer observations separate from ordinary loads."""
    if tv.plain_reads(fn, branches=True) is not None:
        return "plain"
    # The sequential projection can erase only the volatile qualifier
    # on pointer loads. Recheck every load, including any atomic ones.
    blocks = [(label, [dict(ins, raw=ins["raw"].replace("load volatile ptr,", "load ptr,", 1))
                       if ins["op"] == "load" and ins["raw"].startswith("load volatile ptr,")
                       else ins for ins in body]) for label, body in fn["blocks"]]
    if tv.plain_reads(dict(fn, blocks=blocks), branches=True) is None:
        raise ValueError(f"unsupported memory access in {fn['name']}")
    return "volatileAsPlain"


def extract_rows(path, ir, names, *, elf=None):
    if elf is None:
        elf = tv.Elf(path)
    _, loads, _ = tv.translated.layout(elf.data)
    found = {name: {} for name in names}
    for (pc, size), syms in elf.functions.items():
        for name, table, slot in sorted(syms):
            if name.decode() in found:
                found[name.decode()][pc, size] = table, slot
    sources = {name: [] for name in names}
    for _, file in tv.cache.inputs(ir, None):
        for unit, fn in tv.extract.named_definitions(file.read_text(), sources):
            sources[fn["name"]].append((unit, fn))
    rows = []
    for name in names:
        ((pc, size), (table, slot)), = found[name].items()
        fn, attribution = linked_definition(elf, pc, size, name, sources[name])
        reads = read_profile(fn)
        seg = tv.translated.executable(loads, pc, size)
        if seg is None:
            raise ValueError("missing executable segment")
        body = tv.linked_value.emit_definition(fn, tv.extract)
        if tv.extract.UNSUPPORTED in body or tv.extract.open_operand(body):
            raise ValueError(f"unsupported SSA in {name}")
        listing = subprocess.check_output(
            ["objdump", "-dw", f"--start-address={pc}", f"--stop-address={pc+size}", path],
            text=True)
        chunks, ops, targets = [], [], set()
        pos = pc
        for line in listing.splitlines():
            parts = line.split("\t")
            if len(parts) < 3 or not parts[0].endswith(":"):
                continue
            if int(parts[0][:-1], 16) != pos:
                raise ValueError("noncontiguous disassembly")
            chunk = list(elf.text[pos-elf.base:pos-elf.base+len(parts[1].split())])
            chunks.append(chunk)
            op = parts[2].strip().split()
            ops.append(op)
            if op[0].startswith("j") and pc <= int(op[1], 16) <= pos:
                targets.add(int(op[1], 16))
            pos += len(chunk)
        header, = targets
        if pos != pc + size:
            raise ValueError("incomplete symbol")
        rows.append(dict(pc=pc, slot=slot, table=table, segment=seg, chunks=chunks,
                         ops=ops, fn=fn, body=body, reads=reads, attribution=attribution,
                         name=name, header=header, cycle=cycle(fn)))
    discover = [tv.PRELUDE]
    for i, row in enumerate(rows):
        discover.append(f"""
run_cmd do
  if let some g := Solver.Binary.lift (Solver.Binary.layout {row['pc']} {row['chunks']}) then
    IO.println ("graph {i} " ++ (reprStr g).replace "\\n" " ")
""")
    for line in tv.lean("".join(discover), Path.cwd()).splitlines():
        if line.startswith("graph "):
            _, i, graph = line.split(" ", 2)
            rows[int(i)]["graph"] = graph.replace("ripWf := _", "ripWf := by decide")
    return rows


def expr(name, hint):
    if hint is None:
        return f'.word (((r.get {json.dumps(name)}).bind Scalar.concrete).getD 0)'
    match = re.fullmatch(r"(@?)(r\w+)([+-]\d+)?(?::(\d+))?", hint)
    tag, reg, delta, width = match.groups()
    value = f"(a.regs.get .{reg})"
    if delta:
        value = f"({value} {delta[0]} {delta[1:]})"
    if tag:
        return f".word (Load.external {value})"
    return f".word (maskU {width or 64} {value}.toNat)"


PRELUDE = """import Solver.Certificate.CutpointTV
open Klean.Llvm Solver.Certificate.LinkedValue Solver.Certificate.Translation
open Solver.Certificate.Translation.Symbolic Solver.Certificate.CutpointTV
set_option maxRecDepth 32768
set_option maxHeartbeats 0
"""


# Leaf convention. The checker requires an unchanged stack and memory
# throughout each segment, including on paths that return immediately.
LEAF_FRAME = dict(cfa="rsp+8", spills=[], saved=["rbx", "rbp", "r12", "r13", "r14", "r15"])


def source(row, hints, flat, frame):
    reg, delta = frame["cfa"].split("+")
    saved = ", ".join("." + g for g in frame["saved"])
    fn = row["fn"]
    idx, path = row["cycle"]
    blocks = dict(fn["blocks"])
    header = list(blocks).index(path[idx])
    names = [p.lstrip("%") for p in fn["pnames"]]
    for block in path:
        for ins in blocks[block]:
            if ins["result"]:
                names.insert(0, ins["result"].lstrip("%"))
    regs = ",\n    ".join(f'({json.dumps(n)}, {expr(n, hints.get(n))})' for n in names)
    sym = tv.extract.lean_symbol(fn["name"])
    seg = row["segment"]
    view = row["view"] + " " if row["view"] else ""
    guard = ""
    entry = back = "  all_goals cutpoint_arith"
    if row.get("mirror"):
        src, dst, zero = row["mirror"]
        guard = f"  guard a _ := a.regs.get .{src} == a.regs.get .{dst} && a.regs.get .{zero} == 0\n"
        entry = """  all_goals simp (config := { failIfUnchanged := false }) only
    [wordAddress, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
     BitVec.mul_one, BitVec.add_assoc, BitVec.add_comm]
  all_goals first | cutpoint_arith | (simp only [X86.Value.trunc_q]; simp [X86.Value.trunc, X86.Size.mask])"""
        back = """  all_goals intro guard
  all_goals simp only [Bool.and_eq_true, beq_iff_eq] at guard
""" + entry.replace("[wordAddress", "[guard.1, guard.2, wordAddress")
    elif row["view"] == "scaledView":
        entry = back = """  all_goals first
    | cutpoint_arith
    | (simp only [X86.Value.trunc_trunc, scaledDiff]; cutpoint_arith)"""
    return "import ElfData\n" + PRELUDE + f"""
{row['body']}
abbrev fn := {view}fn_{sym}
def code : Chunks := {row['chunks']}
def graph : Solver.Binary.Graph := {row['graph']}
def plan : Plan where
  pc := {row['header']}
  header := fn.blocks[{header}]!
  latch := {json.dumps(path[-1])}
  flat := {str(flat).lower()}
{guard}  regs a r := [{regs}]

theorem establish : Entry fn {row['pc']} graph plan := by
  intro a
  tv_reduce
{entry}

theorem preserve : Back fn graph plan := by
  intro a r
  tv_reduce
{back}

theorem loop_refinement : Universal binary fn {row['pc']} code plan.flat plan.countdown :=
  validate (g := graph) (p := plan)
    (install (tab := {row['table']}) (slot := {row['slot']}) virtParsed virt{seg}Valid virt{seg}Mem
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) establish preserve
#print axioms loop_refinement

def proposedFrame (a : X86.Cpu) : FrameMap :=
  {{ cfa := a.regs.get .{reg} + {delta}, saved := [{saved}], spills := {frame['spills']} }}

theorem return_frame {{a b y}} (h : Post a fn.ret.bits b y) (r : Rt) :
    ∃ c, b = retCpu c ∧ RelAtom.holds a c r (.frame (proposedFrame a)) := by
  obtain ⟨c, _, ret, fr, _⟩ := h
  exact ⟨c, ret, frame_map fr r⟩
#print axioms return_frame
"""


def register(name):
    """Canonicalize low subregister writes used by the recurrence."""
    name = name.lstrip("%")
    if name in ("al", "cl", "dl", "bl"):
        return "r" + name[0] + "x"
    return "r" + name[1:] if name.startswith("e") else name


def propose(row):
    """Recover live words from the preheader and the latch's incoming phis."""
    fn = row["fn"]
    index, path = row["cycle"]
    blocks = dict(fn["blocks"])
    body = [i for _, block in fn["blocks"] for i in block]
    abi = dict(zip(fn["pnames"], ("rdi", "rsi", "rdx", "rcx", "r8", "r9")))
    regs = abi.copy()
    bias, ends, loads, zeros = {}, [], [], []
    ops = row["ops"]
    pcs = []
    pc = row["pc"]
    for chunk in row["chunks"]:
        pcs.append(pc)
        pc += len(chunk)
    head = pcs.index(row["header"])
    loop_ops = ops[head:]
    # When the latch jumps to the test, the SSA phi may instead follow
    # that test. Use the fallthrough cut on the continuing path.
    load_test = (head + 2 < len(ops) and ops[head][0] == "mov" and ops[head+1][0] == "cmp"
                 and ops[head+2][0] in ("ja", "jbe", "jb", "jae"))
    if (load_test or ops[head][0] in ("test", "cmp")) and any(
            op[0] == "jmp" and int(op[1], 16) == row["header"] for op in ops):
        for j in range(head, len(ops)):
            if ops[j][0].startswith("j"):
                if j > head and ops[j-1][0] in ("cmp", "test") and ops[j][0] != "jmp":
                    head = j + 1
                    row["header"] = pcs[head]
                break
    for op in ops[:head]:
        if op[0] == "mov":
            src, dst = op[1].rsplit(",", 1)
            if "(" in src:
                loads.append(register(dst))
            elif src.startswith("%r") and dst.startswith("%r"):
                regs = {k: register(dst) if v == register(src) else v for k, v in regs.items()}
        if op[0] in ("dec", "inc"):
            bias[register(op[1])] = "+1" if op[0] == "dec" else "-1"
        if op[0] == "lea":
            ends.append(op[1].rsplit("%", 1)[1])
        if op[0] == "xor":
            src, dst = op[1].split(",")
            if src == dst:
                zeros.append(register(dst))
    hints = {}
    gep = any(i["op"] == "gep" for i in body)
    address = gep and any(i["op"] == "ptrtoint" or
                          i.get("raw", "").startswith(("load ptr,", "load volatile ptr,")) or
                          any(v == "null" for v, _ in i.get("incoming", [])) and
                          i.get("ty") == "ptr" and i in blocks[path[index]] for i in body)
    flat = not gep or address
    if not flat:
        check_pointer_comparisons(fn, body)
    row["view"] = "addressView" if address else ""
    if address and any(i["op"] == "gep" and i["elem"] != "i8" for i in body):
        if any(n.endswith(".stride") for n in fn["pnames"] + [i["result"] for i in body if i["result"]]):
            raise ValueError("occupied stride register")
        row["view"] = "scaledView"
    for name, ty in zip(fn["pnames"], fn["ptypes"]):
        if ty == "i32":
            hints[name.lstrip("%")] = regs[name] + ":32"
    for label in path[:index]:
        for ins in blocks[label]:
            if ins["op"] == "trunc":
                hints[ins["result"][1:]] = regs[ins["v"]] + ":" + ins["to"][1:]
            if ins["op"] == "load" and loads:
                regs[ins["result"]] = loads.pop(0)
            if ins["op"] == "gep":
                if ends:
                    hints[ins["result"][1:]] = ("" if flat else "@") + ends.pop(0)
                elif ins["base"] in regs:
                    reg = regs[ins["base"]]
                    regs[ins["result"]] = reg
                    # A field address can be copied to a separate cursor.
                    for op in ops[:head]:
                        if op[:1] == ["mov"] and op[1].startswith("%" + reg + ",%"):
                            hints[ins["result"][1:]] = reg
                            regs[ins["result"]] = register(op[1].split(",")[1])
    for ins in blocks[path[index]]:
        if ins["op"] != "phi":
            continue
        incoming = {src.lstrip("%"): v for v, src in ins["incoming"]}
        update = incoming.pop(path[-1])
        initial, = incoming.values()
        reg = zeros.pop(0) if initial in ("null", "0") else regs[initial]
        tag = "@" if ins["ty"] == "ptr" and not flat else ""
        width = ":" + ins["ty"][1:] if ins["ty"] in ("i8", "i16", "i32") else ""
        hints[update.lstrip("%")] = tag + reg + bias.get(reg, "") + width
    # Keep original arguments that are read across the backedge, e.g.
    # the ring sentinel or the base subtracted on the exit path.
    for name, reg in abi.items():
        if any(i["op"] in ("icmp", "ptrtoint") and name in i.values()
               for label, block in fn["blocks"] if label not in path[:index] for i in block):
            # Prefer a preserved preheader copy when the latch compares
            # against it. A moving cursor still needs the original base.
            copy = regs[name]
            compared = any(op[0] == "cmp" and "%" + copy in op[1].split(",")
                           and "%" + reg not in op[1].split(",") for op in loop_ops)
            hints.setdefault(name[1:], copy if compared else reg)
    if load_test and head >= 3:
        # The comparison's operand survives into the exit phi.
        for ins in blocks[path[index]]:
            if ins["op"] == "load" and ins["raw"].startswith("load i32,"):
                hints[ins["result"][1:]] = register(ops[head-3][1].rsplit(",", 1)[1]) + ":32"
    # Reverse indexed loads can keep a copy of the current count for the
    # addressing mode, and a separate predecremented register for the test.
    for op in ops[:head]:
        if op[0] != "mov" or not re.fullmatch(r"%r\w+,%r\w+", op[1]):
            continue
        src, dst = op[1].replace("%", "").split(",")
        if (zeros and ops[head][:2] == ["sub", "$0x1,%" + dst] and
                any(o[:2] == ["mov", f"%{dst},%{src}"] for o in ops[head:])):
            row["mirror"] = (src, dst, zeros[0])
            for i in body:
                if i["op"] == "gep" and i["base"] in abi:
                    hints[i["base"][1:]] = "@" + abi[i["base"]]
    return hints, flat, LEAF_FRAME


def check_axioms(output, theorem):
    match = re.search(rf"^'{re.escape(theorem)}' depends on axioms: \[(.*?)\]", output, re.M | re.S)
    if not match or set(re.split(r",\s*", match[1])) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(output)


def replay(path, ir, names, *, build_id=None):
    elf = tv.Elf(path)
    if build_id is not None and elf.elf.build_id != build_id:
        raise ValueError("linked build ID mismatch")
    rows = extract_rows(path, ir, names, elf=elf)
    header, loads, _ = tv.translated.layout(elf.data)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        tv.prepare(path, work, header, loads)
        if path.read_bytes() != elf.data:
            raise ValueError("linked file changed during replay")
        for row in rows:
            hints, flat, frame = propose(row)
            output = tv.lean(source(row, hints, flat, frame), work)
            check_axioms(output, "return_frame")
            check_axioms(output, "loop_refinement")
            index, labels = row["cycle"]
            yield dict(symbol=row["name"], entry=hex(row["pc"]), header=hex(row["header"]),
                       block=labels[index], latch=labels[-1], registers=hints, reads=row["reads"],
                       attribution=row["attribution"],
                       pointers=row["view"] or ("flat" if flat else "external"),
                       **({"mirror": list(row["mirror"])} if "mirror" in row else {}),
                       table=row["table"], slot=row["slot"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("ir", type=Path)
    parser.add_argument("symbols", nargs="+")
    args = parser.parse_args()
    for receipt in replay(args.elf.resolve(), args.ir.resolve(), args.symbols):
        print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    main()
