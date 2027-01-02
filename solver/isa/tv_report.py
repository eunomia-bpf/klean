"""Replay both translation scopes and reconcile disjoint identity sets.

A prefix names the candidate snapshots and receipt streams for one image.
Use the same image label across revisions. No counts are inferred from
source names alone, and a sampled execution never supplies a proof.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import sys
from pathlib import Path
import tempfile

import tv


def attempts(rows):
    """One bit per body, then one extra bit per applicable range proof."""
    for row in sorted(rows, key=lambda r: (r["pc"], r["name"])):
        yield row
        if row["body_only"] and row["result_range"]:
            yield dict(row, body_only=False, bounds=row["result_range"])


def key(row):
    return row["pc"], row["name"], "bounds" in row


def proofs(prefix):
    for scope in ("strict", "body"):
        with open(prefix + "." + scope + ".jsonl") as stream:
            for row in map(json.loads, stream):
                if row["kind"] != "specific_input":
                    yield key(row)


def encode(rows, hints):
    """Portable proof proposals in ascending entry order, with a leading sentinel."""
    return hex(int("1" + "".join("1" if key(r) in hints else "0" for r in attempts(rows)), 2))


def replay(image, ir, prefix, guide=None, jobs=1, proposals=None):
    """Re-extract every candidate. A proposal supplies no SSA, bytes or theorem."""
    hints = set(proofs(guide)) if guide else set()
    elf = tv.Elf(image)
    header, loads, _ = tv.translated.layout(elf.data)
    pop = {}
    rows = list(tv.body_candidates(elf, ir, loads, pop))
    Path(prefix + ".projection").write_text(json.dumps(rows))
    Path(prefix + ".pop").write_text(json.dumps(pop))
    with (tempfile.TemporaryDirectory(dir=tv.ROOT / ".lake") as tmp,
          open(prefix + ".strict.jsonl", "w") as strict,
          open(prefix + ".body.jsonl", "w") as body):
        work = Path(tmp)
        tv.prepare(image, work, header, loads)
        inputs = list(attempts(rows))
        if proposals:
            bits = bin(int(proposals, 16))[3:]
            if len(bits) != len(inputs):
                raise ValueError("proposal length differs from the extracted candidate population")
            hints = {key(r) for r, bit in zip(inputs, bits) if bit == "1"}

        def check(batch):
            selected = tv.propose(batch, work, hints=hints, discover=not proposals)
            return [r for group in tv.cache.shards(selected, 16) for r in tv.replay(group, work)]

        # Independent single-threaded proof runs share the immutable ELF.
        batches = tv.cache.shards(sorted(inputs, key=lambda r: (r["fuel"], r["size"]), reverse=True), 30)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = {pool.submit(check, b): b for b in batches}
            failures = []
            for future in as_completed(futures):
                try:
                    receipts = future.result()
                except RuntimeError as err:
                    names = ", ".join(r["name"] for r in futures[future])
                    print(f"Replay failed for {names}: {err}", file=sys.stderr, flush=True)
                    failures.append(names)
                    continue
                for receipt in receipts:
                    if "bounds" not in receipt:
                        print(json.dumps(receipt), file=body)
                    if not receipt["body_only"]:
                        print(json.dumps(receipt), file=strict)
                strict.flush()
                body.flush()
            if failures:
                raise RuntimeError("Failed replay batches:\n" + "\n".join(failures))
    accepted = set(proofs(prefix))
    if hints - accepted:
        raise ValueError(f"missing proposed proofs: {sorted(hints - accepted)}")
    print(encode(rows, accepted))


def reconcile(image, prefixes):
    """Compare archived strict/body streams, including the early triple format."""
    sets, totals, names = {}, {}, {}
    pop = None

    def identity(row):
        pc, name = row["pc"], row["name"]
        if names.setdefault(pc, name) != name:
            raise ValueError(f"{image} conflicting symbols at {pc}")
        return image, pc, name

    for index, prefix in enumerate(prefixes):
        label = str(index)
        here = json.loads(Path(prefix + ".pop").read_text())
        here.pop("eligible_candidates", None)
        if pop is not None and pop != here:
            raise ValueError(f"{image} population changed")
        pop = here
        before = Path(prefix + ".before")
        if before.exists():
            for name, pc, status in json.loads(before.read_text()):
                key = identity(dict(name=name, pc=pc))
                sets.setdefault(label + ".prior.eligible", set()).add(key)
                if status == "universal":
                    sets.setdefault(label + ".prior.proved", set()).add(key)
        projection = Path(prefix + ".projection")
        if not projection.exists():
            projection = Path(prefix + ".final")
        rows = json.loads(projection.read_text())
        for scope in ("strict", "body"):
            tag = label + "." + scope
            candidates = rows
            if scope == "strict":
                snapshot = Path(prefix + ".last")
                candidates = (json.loads(snapshot.read_text()) if snapshot.exists() else
                              [r for r in rows if not r["body_only"] or r.get("result_range")])
            eligible = {identity(r) for r in candidates}
            if len(eligible) != len(candidates):
                raise ValueError(f"{image} {tag} duplicate candidate")
            with open(prefix + "." + scope + ".jsonl") as source:
                receipts = list(map(json.loads, source))
            if any(identity(r) not in eligible or (scope == "strict" and r.get("body_only"))
                   or (scope == "body" and "bounds" in r)
                   for r in receipts):
                raise ValueError(f"{image} out-of-scope receipt in {tag}")
            proved = {identity(r) for r in receipts if r["kind"] != "specific_input"}
            totals[tag] = tv._scoped_report(receipts, dict(pop, eligible_candidates=len(eligible)))
            if totals[tag]["universal_total"] != len(proved):
                raise ValueError(f"{image} unknown proof kind in {tag}")
            sets[tag + ".eligible"] = eligible
            sets[tag + ".proved"] = proved
    return sets, totals


def verify_ledger(path, prefixes, sets, results, overall, changes):
    """Check the latest replay alone, or every bit with the archived streams."""
    ledger = json.loads(path.read_text())
    labels = ledger["membership"]
    if list(sets) == labels:
        start = 0
        if changes != ledger["changes"]:
            raise ValueError("ledger retention differs")
    elif list(sets) == ["0." + label.split(".", 1)[1] for label in labels[-4:]]:
        start = len(labels) - 4
    else:
        raise ValueError("compare either the current or the full sequence of receipts")
    if results.keys() != ledger["images"].keys():
        raise ValueError("ledger image set differs")
    revision = next(reversed(overall)).split(".")[0]
    for scope in ("strict", "body"):
        if dict(overall[revision + "." + scope]) != ledger[scope]:
            raise ValueError(f"{scope} totals differ")
    expected = [set() for _ in labels]
    for image, last in prefixes.items():
        rows = json.loads(Path(last + ".projection").read_text())
        entries = {(r["pc"], r["table"], r["slot"]): r["name"] for r in rows}
        evidence = ledger["images"][image]
        if encode(rows, set(proofs(last))) != evidence["proposals"]:
            raise ValueError(f"{image} proposal mismatch")
        for scope in ("strict", "body"):
            if results[image][revision + "." + scope] != evidence[scope]:
                raise ValueError(f"{image} {scope} totals differ")
        seen = set()
        counts = [0] * len(labels)
        for address, table, slot, bits in evidence["identities"]:
            pc = int(address, 16)
            if pc in seen or len(bits) != len(labels) or set(bits) - {"0", "1"}:
                raise ValueError(f"{image} invalid identity at {address}")
            seen.add(pc)
            name = entries[pc, table, slot]
            for index, bit in enumerate(bits):
                if bit == "1":
                    expected[index].add((image, pc, name))
                    counts[index] += 1
        if counts != evidence["counts"]:
            raise ValueError(f"{image} membership totals differ")
        if len(seen) != len(rows):
            raise ValueError(f"{image} incomplete projection")
    if [len(group) for group in expected] != ledger["counts"]:
        raise ValueError("ledger membership totals differ")
    for eligible, proved in zip(expected[::2], expected[1::2]):
        if not proved <= eligible:
            raise ValueError("proof outside candidate population")
    for (label, actual), recorded in zip(sets.items(), expected[start:], strict=True):
        if actual != recorded:
            raise ValueError(f"{label} identity difference: {sorted(actual ^ recorded)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--replay", nargs=3, metavar=("ELF", "IR", "PREFIX"))
    modes.add_argument("--compare", nargs="+", action="append",
                       help="image label followed by chronological prefixes, repeat per image")
    parser.add_argument("--jobs", type=int, default=1, help="independent single-threaded proof batches")
    hints = parser.add_mutually_exclusive_group()
    hints.add_argument("--proposals", help="recheck a printed hex proposal without repeating speculative search")
    hints.add_argument("--guide", help="prior receipt prefix for replay hints, all proofs are rechecked")
    parser.add_argument("--identities", type=Path, help="write every identity and its membership mask")
    parser.add_argument("--verify-ledger", type=Path, help="compare current or full history to a saved ledger")
    args = parser.parse_args()
    if args.verify_ledger and not args.compare:
        parser.error("--verify-ledger requires --compare")
    if args.replay:
        image, ir, prefix = args.replay
        replay(Path(image).resolve(), Path(ir).resolve(), prefix, args.guide, args.jobs, args.proposals)
        return
    sets, results, overall = {}, {}, {}
    for image, *prefixes in args.compare:
        if not prefixes or image in results:
            parser.error("each image needs a unique label and at least one prefix")
        groups, results[image] = reconcile(image, prefixes)
        if sets and groups.keys() != sets.keys():
            parser.error("snapshots must cover the same revisions")
        for label, group in groups.items():
            sets.setdefault(label, set()).update(group)
        for label, counts in results[image].items():
            overall.setdefault(label, Counter()).update(counts)
    masks = Counter()
    identities = []
    for key in sorted(set().union(*sets.values())):
        mask = "".join("1" if key in group else "0" for group in sets.values())
        masks[mask] += 1
        identities.append([*key, mask])
    if args.identities:
        args.identities.write_text(json.dumps(identities, indent=2))
    changes = {}
    for scope in ("strict", "body"):
        history = [s for s in sets if s.endswith("." + scope + ".proved")]
        for left, right in zip(history, history[1:]):
            a, b = sets[left], sets[right]
            changes[left + " -> " + right] = dict(kept=len(a & b), gained=len(b - a), lost=sorted(a - b))
    if args.verify_ledger:
        prefixes = {image: seq[-1] for image, *seq in args.compare}
        verify_ledger(args.verify_ledger, prefixes, sets, results, overall, changes)
    print(json.dumps(dict(images=results, total=overall, membership=list(sets), disjoint=masks,
                          changes=changes), indent=2))


if __name__ == "__main__":
    main()
