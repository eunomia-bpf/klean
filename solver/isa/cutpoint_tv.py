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


def extract_rows(path, ir, names):
    elf = tv.Elf(path)
    _, loads, _ = tv.translated.layout(elf.data)
    found = {name: {} for name in names}
    for (pc, size), syms in elf.functions.items():
        for name, table, slot in sorted(syms):
            if name.decode() in found:
                found[name.decode()][pc, size] = table, slot
    sources = {name: [] for name in names}
    pat = re.compile(r"^define .*?@(" + "|".join(map(re.escape, names)) + r")\(", re.M)
    for _, file in tv.cache.inputs(ir, None):
        text = file.read_text()
        if pat.search(text):
            for fn in tv.extract.iter_functions(text):
                if fn["name"] in sources:
                    sources[fn["name"]].append(fn)
    rows = []
    for name in names:
        ((pc, size), (table, slot)), = found[name].items()
        fn, = sources[name]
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
                         ops=ops, fn=fn, body=body, name=name, header=header, cycle=cycle(fn)))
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
    return "import ElfData\n" + PRELUDE + f"""
{row['body']}
abbrev fn := fn_{sym}
def code : Chunks := {row['chunks']}
def graph : Solver.Binary.Graph := {row['graph']}
def plan : Plan where
  pc := {row['header']}
  header := fn.blocks[{header}]!
  latch := {json.dumps(path[-1])}
  flat := {str(flat).lower()}
  regs a r := [{regs}]

theorem establish : Entry fn {row['pc']} graph plan := by
  intro a
  tv_reduce
  all_goals cutpoint_arith

theorem preserve : Back fn graph plan := by
  intro a r
  tv_reduce
  all_goals cutpoint_arith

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


def propose(row):
    """Follow register moves and biased IVs up to the proposed loop header."""
    fn = row["fn"]
    index, path = row["cycle"]
    blocks = dict(fn["blocks"])
    regs = dict(zip(fn["pnames"], ("rdi", "rsi", "rdx", "rcx", "r8", "r9")))
    bias, ends = {}, []
    pc = row["pc"]
    for op, chunk in zip(row["ops"], row["chunks"]):
        if pc == row["header"]:
            break
        pc += len(chunk)
        if op[0] == "mov" and re.fullmatch(r"%r\w+,%r\w+", op[1]):
            src, dst = op[1].replace("%", "").split(",")
            regs = {key: dst if v == src else v for key, v in regs.items()}
        if op[0] == "dec":
            bias[op[1].lstrip("%")] = "+1"
        if op[0] == "lea":
            ends.append(op[1].rsplit("%", 1)[1])
    hints = {}
    flat = not any(ins["op"] == "gep" for _, block in fn["blocks"] for ins in block)
    for name, ty in zip(fn["pnames"], fn["ptypes"]):
        if ty == "i32":
            hints[name.lstrip("%")] = regs[name] + ":32"
    for label in path[:index]:
        for ins in blocks[label]:
            if ins["op"] == "trunc":
                hints[ins["result"][1:]] = regs[ins["v"]] + ":" + ins["to"][1:]
            if ins["op"] == "gep":
                hints[ins["result"][1:]] = "@" + ends.pop(0)
    for ins in blocks[path[index]]:
        if ins["op"] != "phi":
            continue
        incoming = {src.lstrip("%"): v for v, src in ins["incoming"]}
        update = incoming.pop(path[-1])
        initial, = incoming.values()
        reg = regs[initial]
        tag = "@" if ins["ty"] == "ptr" and not flat else ""
        hints[update.lstrip("%")] = tag + reg + bias.get(reg, "")
    return hints, flat, LEAF_FRAME


def check_axioms(output, theorem):
    match = re.search(rf"^'{re.escape(theorem)}' depends on axioms: \[(.*?)\]", output, re.M | re.S)
    if not match or set(re.split(r",\s*", match[1])) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(output)


def replay(path, ir, names):
    rows = extract_rows(path, ir, names)
    header, loads, _ = tv.translated.layout(path.read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        tv.prepare(path, work, header, loads)
        for row in rows:
            hints, flat, frame = propose(row)
            output = tv.lean(source(row, hints, flat, frame), work)
            check_axioms(output, "return_frame")
            check_axioms(output, "loop_refinement")
            index, labels = row["cycle"]
            yield dict(symbol=row["name"], entry=hex(row["pc"]), header=hex(row["header"]),
                       block=labels[index], latch=labels[-1], registers=hints,
                       pointers="flat" if flat else "external", table=row["table"], slot=row["slot"])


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
