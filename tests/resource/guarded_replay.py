"""Replay guarded counter returns with populated memory and single-bit examples."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import linked_counter as linked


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
    output = work / "guarded.json"
    output.unlink(missing_ok=True)
    report = linked.replay(elf, ir, pack, work, examples=entry_examples)
    receipts = report["receipts"]
    if not receipts:
        raise ValueError("no linked counter receipts")
    profile = report["profile"]
    stats = dict(guarded=profile["active"], ClosedForProperty=len(receipts),
                 direct_calls=profile["executed_calls"], profile=profile)
    output.write_text(json.dumps(dict(stats=stats, receipts=receipts), indent=2) + "\n")
    return stats


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for arg in ("ir", "pack", "work"):
        parser.add_argument("--" + arg, type=Path, required=True)
    print(json.dumps(replay(**vars(parser.parse_args()))))
