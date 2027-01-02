"""Run the linked counter sweep, then try i1 guards on the remaining entries."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import linked_counter as linked
from resource_tx import boolean_branches


def entry_examples(table, pcs, original=linked.samples):
    """Also try populated fields, one-bit arguments and self-linked pointers."""
    values = {2**64 - 1, *(1 << bit for bit in range(13))}
    locations = {0, 8, 16}
    for value, words in original(table, pcs):
        yield value, words
        if value:
            values.add(value)
        locations.update(addr for addr, _ in words)
    for value in sorted(values):
        yield value, [(addr, value) for addr in sorted(locations)]
    for addr in sorted(locations):
        yield 0, [(addr, addr)]


def replay(elf, ir, pack, work):
    work = work.resolve()
    (work / "guarded.json").unlink(missing_ok=True)
    image = linked.linked_array.Elf(elf)
    rules = pack.read_bytes()
    base = linked.replay(elf, ir, pack, work)
    return extend(elf, ir, pack, work, image, rules, base)


def extend(elf, ir, pack, work, image, rules, base):
    output = work / "guarded.json"
    closed = {r["symbol"]: r for r in base["receipts"]}
    _, rows = linked.candidates(ir, linked.summary.load_pack(pack))
    remaining = [(r, (obj, key, boolean_branches(fn))) for r, (obj, key, fn) in rows
                 if r["name"] not in closed]
    _, loads, _ = linked.translated.layout(image.data)
    extra = work / "boolean"
    extra.mkdir(exist_ok=True)
    proof = extra / "Counter.lean"
    # Only the input examples change. The same ISA interpreter, domain
    # selection and kernel receipt checks apply to every proposed walk.
    with patch.object(linked, "samples", entry_examples), proof.open("w") as out:
        out.write(linked.HEADER + linked.WITNESS)
        for attempt in linked.proposals(elf, image, loads, remaining, extra, {}):
            row, key, fn, slot, j, literal, path, pcs, _, seed, calls, _ = attempt
            index = len(closed)
            out.write(linked.fast_certificate(index, row, key, fn, slot, j, literal, path, seed))
            closed[row["name"]] = dict(symbol=row["name"], ir_hash=row["ir_hash"],
                                       pc=hex(fn["addr"]), pcs=list(map(hex, pcs)), calls=calls,
                                       blocks=path, theorem=f"counter{index}", residual=[])
    if not closed:
        raise ValueError("no linked counter receipts")
    search = os.pathsep.join(filter(None, (str(work), os.getenv("LEAN_PATH"))))
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", proof],
                   cwd=ROOT, env=dict(os.environ, LEAN_PATH=search), check=True)
    if elf.read_bytes() != image.data or pack.read_bytes() != rules:
        raise ValueError("inputs changed during replay")
    if len({r["pc"] for r in closed.values()}) != len(closed):
        raise ValueError("duplicate entry address")
    stats = dict(guarded=base["profile"]["active"], original=len(base["receipts"]),
                 ClosedForProperty=len(closed), direct_calls=sum(bool(r.get("calls")) for r in closed.values()))
    output.write_text(json.dumps(dict(stats=stats, receipts=list(closed.values())), indent=2) + "\n")
    return stats


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for arg in ("ir", "pack", "work"):
        parser.add_argument("--" + arg, type=Path, required=True)
    print(json.dumps(replay(**vars(parser.parse_args()))))
