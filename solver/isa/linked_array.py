"""Replay ordered LLVM pointer initializers against a fixed-address ELF64 load."""
from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess
import sys

import pointers

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
sys.path.insert(0, str(ROOT / "extractor/elf"))
import indirect_targets
from extract_asm_regions import Elf


def initializer(ir, name):
    """Reject partial arrays, mutable definitions and ambiguous names."""
    key = "@" + name
    candidates = []
    for path in sorted(ir.rglob("*.ll")):
        raw = path.read_bytes()
        if (key + " =").encode() in raw:
            candidates.append(raw)
    texts = [raw.decode() for raw in candidates]
    ambiguous = indirect_targets.ambiguous_globals(texts)
    definitions = []
    for raw, text in zip(candidates, texts):
        roots, slots, _ = indirect_targets.initializers(text, set(), ambiguous)
        if key in roots:
            definitions.append((sha256(raw).hexdigest(), roots[key], slots))
    if len(definitions) != 1:
        raise ValueError(f"expected one immutable definition of {name}")
    digest, ty, slots = definitions[0]
    array = re.fullmatch(r"\[(\d+) x ptr\]", ty)
    if not array or not 0 < int(array[1]) <= len(slots):
        raise ValueError(f"incomplete pointer array: {name}")
    names = []
    for i in range(int(array[1])):
        slot = slots.get((key, i))
        if slot is None or len(slot.initial) != 1:
            raise ValueError(f"unresolved pointer at {name}[{i}]")
        names.append(next(iter(slot.initial)))
    return digest, names


def symbols(elf, wanted):
    result = {}
    for table, section in enumerate(elf.sections):
        if section[1] != 2:  # SHT_SYMTAB
            continue
        strings = elf.section(section[6])
        for index, (pos, info, _, idx, addr, size) in enumerate(
                struct.iter_unpack("<IBBHQQ", elf.section(table))):
            if not idx or not size:
                continue
            name = strings[pos:strings.index(0, pos)].decode(errors="replace")
            if name not in wanted:
                continue
            if name in result or info & 15 != wanted[name]:
                raise ValueError(f"ambiguous or unexpected symbol: {name}")
            result[name] = dict(name=name, table=table, index=index, addr=addr, size=size)
    if missing := wanted.keys() - result.keys():
        raise ValueError(f"missing ELF symbols: {sorted(missing)}")
    return result


def literal(symbol):
    return (f"⟨{list(symbol['name'].encode())}, {symbol['table']}, {symbol['index']}, "
            f"{symbol['addr']}, {symbol['size']}⟩")


def proposal(elf, name, names):
    if elf.kind != 2:
        raise ValueError("expected a fixed-address ELF executable")
    syms = symbols(elf, {name: 1, **dict.fromkeys(names, 2)})
    obj, targets = syms[name], [syms[n] for n in names]
    loads, lines = pointers.header(elf.data, elf.path)

    def segment(sym):
        info = pointers.locate(loads, sym["addr"], sym["size"])
        if info is None:
            raise ValueError(f"unbacked ELF symbol: {sym['name']}")
        return info[0]

    data = segment(obj)
    segments = {segment(t) for t in targets}
    if len(segments) != 1:
        raise ValueError("expected all destinations in one executable segment")
    text = segments.pop()
    lines.insert(0, "import Solver.Certificate.LinkedArray")
    lines.extend(["open Solver.Certificate.LinkedArray",
                  f"def arrayObject : Symbol := {literal(obj)}",
                  f"def destinations : List Symbol := [{', '.join(map(literal, targets))}]",
                  "theorem indexedLoad : Verified binary image arrayObject destinations :=",
                  f"  verified parsed ok{data} mem{data} ok{text} mem{text} (by decide +kernel)",
                  "run_cmd unless Klean.constantOk (← Lean.getEnv) ``indexedLoad do "
                  'throwError "indexed load audit failed"'])
    return obj, targets, "\n".join(lines) + "\n"


def replay(image, ir, name):
    elf = Elf(image.resolve())
    digest, names = initializer(ir, name)
    obj, targets, proof = proposal(elf, name, names)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, cwd=ROOT, check=True)
    if image.read_bytes() != elf.data:
        raise ValueError("ELF changed during array replay")
    n = len(names)
    return dict(property="ordered absolute function pointers in the initial ELF load",
                theorem="Solver.Certificate.LinkedArray.verified",
                unit="array slot", sha256=sha256(elf.data).hexdigest(),
                ir_sha256=digest,
                array=obj, destinations=targets, distinct_addresses=len({t["addr"] for t in targets}),
                tiers=dict(Extracted=n, LocallyCertified=n, ConditionallyMachineVerified=n,
                           ClosedForProperty=n))
